#!/usr/bin/env python3
"""Assemble an authenticated hosted review candidate; never grant acceptance.

This recipe starts no compiler and reads no local compiled artifact inventory.
It is restricted to the independently reviewed helper and proof commits below.
Run only after the actual hosted thirteen-root validation and upload succeed.
All original ZIP/receipt/log/provenance bytes are retained or hash-referenced.
"""

import argparse
import ast
import collections
import datetime
import fcntl
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import zipfile
from zoneinfo import ZoneInfo


BUILD = Path('/workspace/scratch/8cfeab54e326/build')
DEFAULT_REPO = BUILD.parent / 'unit-vector-flows-lean'
HELPER = '92c6f57ff72e9e412c42a6cfaafd4f860cc817ab'
PROOF = '11248a73024068183c228d8436dbe1ff88c0328b'
BASELINE = '1cabafaff1e8a0c9833e419511dd08a774218a27'
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
TOOLCHAIN_ARCHIVE = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
LOGICAL_BASE = '/workspace/scratch/33b22a72589c'
LOGICAL_REPO = LOGICAL_BASE + '/unit-vector-flows-lean'
LOGICAL_BUILD = LOGICAL_BASE + '/build'
LOGICAL_LEAN = '/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
HEAD_BRANCH = 'codex/cylindrical-native-zero-verification-20261206-8cfe'
RECEIPT_FORMAT = 'cylindrical-native-zero-hosted/v1'
AUDIT = 'JainFirst.Pairwise.NativeCylindricalIsolatedIndexAudit'
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
CONFIGS = ('lean-toolchain', 'lake-manifest.json', 'lakefile.toml')
PACKAGE_CONFIGS = ('lakefile.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json')
STD3 = {'propext', 'Classical.choice', 'Quot.sound'}
SCRIPTS = '.github/scripts/cylindrical-native-zero/'
HELPER_HASHES = {
    SCRIPTS + 'bootstrap_external.py': '2d09dfbe8529ca4cc19478c7bc8496e4a1bb97d43f8cf7d1aaaea27d452a6aa3',
    SCRIPTS + 'ci_common.py': '155f9d61f0c18c0a5e6508afeecf081aaf6eb195a36c63119c072ee7da17592c',
    SCRIPTS + 'expected-sources.json': 'fc0f9576fbe05ce76a4d91c27a7e0bc7d6001daa255f0f6c7971c3126d3872b2',
    SCRIPTS + 'lean_build.py': '97de124dc92c90a4f49d5610e2989159252c3be02d861e5febee502fc9046669',
    SCRIPTS + 'package_evidence.py': '5faab17f7544354fa2d8966404d03e8da6f911ae95e5d8b639da67e5e2b87617',
    SCRIPTS + 'prepare_ci.py': '0d860c15c355620bc8ea2d94cd6b18a0a950fd7402cec4410124e796e868fed3',
    SCRIPTS + 'run_validation.py': '450a31e4d950754bbe79ecaad7deeb89871565df9b0258804999ba06a9383bc7',
    SCRIPTS + 'source_policy.py': 'f26a300e75a16f7a9141268428e7ba72451467003d34744c83bc8bf11a383cef',
    SCRIPTS + 'stamp_cache.py': '7d44da9bc154bbe6a91bf4e6efefb72bddee1cbdebaf6da53efd7aa126bbf66f',
    SCRIPTS + 'targets.txt': '9b3c01651c00a6f8319c053caedcb898daf19a5ebf8771510cd941b97e1e1d62',
    '.github/workflows/cylindrical-native-zero-validation.yml': '34bb1e762e28c821b546629037aa57c210bfc7bc13b770ed0b960633a7e2c8f5',
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def is_hash(value, length=64):
    return isinstance(value, str) and re.fullmatch('[0-9a-f]{' + str(length) + '}', value) is not None


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'Duplicate JSON key: ' + key)
        result[key] = value
    return result


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_object,
                      parse_constant=lambda value: require(False, 'Nonfinite JSON constant: ' + value))


def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()


def canonical(value):
    # Exact canonicalization used by the reviewed hosted source-replay recipe.
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def payload(value):
    require(not value.get('isError', False), 'Provider response records an error')
    return value.get('structuredContent', value)


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])


def tree_blobs(repo, commit):
    result = {}
    for row in git(repo, 'ls-tree', '-rz', '--full-tree', commit).split(b'\0'):
        if not row:
            continue
        header, name = row.split(b'\t', 1)
        mode, kind, oid = header.split()
        if kind == b'blob':
            result[name.decode()] = (mode.decode(), oid.decode())
    return result


def committed_files(repo, commit, names):
    names = list(names)
    raw = subprocess.run(['git', '-C', str(repo), 'cat-file', '--batch'],
        input=('\n'.join(commit + ':' + name for name in names) + '\n').encode(),
        stdout=subprocess.PIPE, check=True).stdout
    result, offset = {}, 0
    for name in names:
        end = raw.index(b'\n', offset)
        header = raw[offset:end].split()
        require(len(header) == 3 and header[1] == b'blob', 'Missing immutable Git blob: ' + name)
        size = int(header[2])
        start = end + 1
        value = raw[start:start + size]
        require(len(value) == size and raw[start + size:start + size + 1] == b'\n', 'Invalid Git batch framing')
        result[name] = value
        offset = start + size + 1
    require(offset == len(raw), 'Unexpected Git batch output')
    return result


def strip_comments(text):
    # Same pure header parser as the reviewed hosted helper; no helper is imported.
    out, i, nesting = [], 0, 0
    while i < len(text):
        if text[i:i + 2] == '/-':
            nesting += 1
            i += 2
        elif nesting and text[i:i + 2] == '-/':
            nesting -= 1
            i += 2
        elif nesting:
            out.append('\n' if text[i] == '\n' else ' ')
            i += 1
        elif text[i:i + 2] == '--':
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def header_imports(raw):
    body = raw.decode()
    cut = re.search(r'(?m)^\s*(?:public section|namespace |open |noncomputable |section |variable |def |theorem |abbrev |instance |structure |class |set_option )', body)
    text = strip_comments(body[:cut.start()] if cut else body)
    result = []
    for line in text.splitlines():
        if not line.strip() or line.strip() in {'module', 'prelude'}:
            continue
        match = re.match(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$', line)
        if not match:
            break
        result.extend(name for name in match[1].split() if re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*', name))
    return result


def package_options(module, root):
    if PurePosixPath(root).name == 'mathlib' and module.split('.')[0] in {'Mathlib', 'Archive', 'Counterexamples'}:
        return ['-Dpp.unicode.fun=true', '-DautoImplicit=false', '-DmaxSynthPendingDepth=3',
                '-Dweak.linter.unreachableTactic=false', '-Dweak.linter.unnecessarySeqFocus=false',
                '-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.style.header=true',
                '-Dweak.linter.checkInitImports=true', '-Dweak.linter.allScriptsDocumented=true',
                '-Dweak.linter.style.longFile=1500']
    if PurePosixPath(root).name == 'TauCeti' and module.split('.')[0] == 'TauCeti':
        return ['-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.unusedVariables.analyzeTactics=true',
                '-Dweak.linter.style.longFile=1500', '-Dweak.linter.style.longFileDefValue=1500',
                '-Dweak.linter.style.header=true', '-DwarningAsError=true']
    return []


def audit_inventory(log, targets):
    rows, origins, totals = [], [], []
    for line in log.decode().splitlines():
        match = re.search(r'CYLINDRICAL_ISOLATED_INDEX_(AXIOMS|ORIGIN|TOTAL) (\{.*\})', line)
        if match:
            {'AXIOMS': rows, 'ORIGIN': origins, 'TOTAL': totals}[match[1]].append(decode(match[2]))
    require(len(totals) == 1, 'Expected one actual hosted audit total')
    total = totals[0]
    require(type(total['modules']) is int and total['modules'] == 12 and len(origins) == 12, 'Incomplete actual owner audit')
    require((total['required_public'], total['required_theorems'], total['required_definitions']) == (51, 46, 5), 'Required public API audit differs')
    require(len(rows) == total['declarations'] and len({row['name'] for row in rows}) == len(rows), 'Actual declaration rows/counts differ')
    require(all(type(row['private']) is bool and type(row['required_public']) is bool for row in rows), 'Invalid actual audit flags')
    require(sum(row['private'] for row in rows) == total['private'], 'Actual private count differs')
    owners = set(targets) - {AUDIT}
    require({origin['module'] for origin in origins} == owners and all(row['module'] in owners for row in rows), 'Actual owner membership differs')
    require(sum(row['required_public'] for row in rows) == 51, 'Required row count differs')
    require(sum(row['required_public'] and row['kind'] == 'theorem' for row in rows) == 46, 'Required theorem rows differ')
    require(sum(row['required_public'] and row['kind'] == 'definition' for row in rows) == 5, 'Required definition rows differ')
    axioms = sorted({axiom for row in rows for axiom in row['axioms']})
    require(axioms == sorted(total['distinct_axioms']) and set(axioms) <= STD3, 'Unexpected actual recursive axiom union')
    for origin in origins:
        selected = [row for row in rows if row['module'] == origin['module']]
        require(len(selected) == origin['declarations'] and sum(row['private'] for row in selected) == origin['private'], 'Origin declaration/private totals differ')
        require(sum(row['required_public'] for row in selected) == origin['required_public'], 'Origin required-public total differs')
        for kind, field in [('theorem', 'required_theorems'), ('definition', 'required_definitions')]:
            require(sum(row['required_public'] and row['kind'] == kind for row in selected) == origin[field], 'Origin required-kind total differs')
        require(sorted({axiom for row in selected for axiom in row['axioms']}) == sorted(origin['distinct_axioms']), 'Origin axiom union differs')
    return rows, origins, total, axioms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=DEFAULT_REPO)
    parser.add_argument('--zip', required=True, type=Path)
    parser.add_argument('--provider-metadata', required=True, type=Path)
    parser.add_argument('--jobs-metadata', required=True, type=Path)
    parser.add_argument('--job-log', required=True, type=Path)
    parser.add_argument('--run-id', required=True, type=int)
    parser.add_argument('--run-attempt', type=int, default=1)
    parser.add_argument('--artifact-id', required=True, type=int)
    parser.add_argument('--output-dir', required=True, type=Path)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.output_dir.resolve()
    require(not output.exists() and not output.is_relative_to(repo), 'Use a new candidate directory outside the repository')
    # Independent evidence assembly must not wait for the local Lean pipeline.
    lock = (BUILD / 'hosted-candidate-assembly.lock').open('a+')
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    fingerprints = {}

    def stamp(path):
        s = path.stat()
        return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)

    def read(path, expected=None):
        path = Path(path).resolve()
        before = stamp(path)
        if str(path) in fingerprints:
            require(fingerprints[str(path)] == before, 'Previously read input changed: ' + str(path))
        raw = path.read_bytes()
        require(stamp(path) == before, 'Input changed while reading: ' + str(path))
        require(expected is None or sha(raw) == expected, 'Input digest mismatch: ' + str(path))
        fingerprints[str(path)] = before
        return raw

    helper_files = committed_files(repo, HELPER, HELPER_HASHES)
    require({name: sha(raw) for name, raw in helper_files.items()} == HELPER_HASHES, 'Reviewed immutable helper bytes differ')
    spec = decode(helper_files[SCRIPTS + 'expected-sources.json'])
    targets = spec['targets']
    require(spec['source_commit'] == PROOF and len(targets) == len(set(targets)) == 13 and AUDIT in targets, 'Unexpected exact proof/target inventory')
    owned_paths = {module.replace('.', '/') + '.lean' for module in targets}
    require(set(spec['files']) == owned_paths, 'Owned source manifest differs from targets')
    helper_ast = ast.parse(helper_files[SCRIPTS + 'lean_build.py'])
    assignments = {node.targets[0].id: node.value for node in helper_ast.body if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)}
    owned_profile = set(ast.literal_eval(assignments['OWNED_ROOT_RESOURCE_MODULES'].args[0]))
    pending_profile = set(ast.literal_eval(assignments['PENDING_INHERITED_RESOURCE_MODULES'].args[0]))
    require(owned_profile == set(targets) and len(pending_profile) == 643 and not pending_profile & owned_profile, 'Reviewed resource sets differ')
    legacy_high = {'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision', 'JainFirst.Floer.Cards.TorusAlgebraBaseChange',
                   'JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives', 'JainFirst.Floer.V4.PairExistence.StationaryStripTrace',
                   'JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase', 'JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice',
                   'JainFirst.Pairwise.CobordismFixedBoundaryWeightedKernel', 'JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore'}

    def memory(module):
        return 10000 if module in owned_profile | pending_profile | legacy_high else 6144 if module == 'JainFirst.DiscRotatingFredholm' else 4096

    provider_raw, jobs_raw, job_log = read(args.provider_metadata), read(args.jobs_metadata), read(args.job_log)
    artifacts = payload(decode(provider_raw))['artifacts']
    selected = [entry for entry in artifacts if entry['id'] == args.artifact_id]
    require(len(selected) == 1, 'Provider artifact is missing or ambiguous')
    artifact = selected[0]
    run, attempt = str(args.run_id), str(args.run_attempt)
    require(artifact['name'] == 'cylindrical-native-zero-evidence-' + run + '-' + attempt, 'Provider artifact name differs')
    provider_run = artifact['workflow_run']
    require(provider_run['id'] == args.run_id and provider_run['head_sha'] == HELPER and provider_run['head_branch'] == HEAD_BRANCH, 'Provider run/helper identity differs')
    require(provider_run['repository_id'] == provider_run['head_repository_id'], 'Provider head belongs to a different repository')
    require(artifact['url'] == 'https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/artifacts/' + str(args.artifact_id), 'Provider repository/artifact URL differs')
    zip_digest = artifact['digest'].removeprefix('sha256:')
    require(is_hash(zip_digest) and artifact['digest'] == 'sha256:' + zip_digest, 'Missing provider ZIP digest')
    zip_path = args.zip.resolve()
    zip_before = stamp(zip_path)
    require(zip_before[2] == artifact['size_in_bytes'], 'Provider ZIP size differs')
    with zip_path.open('rb') as stream:
        require(hashlib.file_digest(stream, 'sha256').hexdigest() == zip_digest, 'Provider ZIP digest differs')
    require(stamp(zip_path) == zip_before, 'ZIP changed during provider authentication')
    fingerprints[str(zip_path)] = zip_before
    jobs = [job for job in payload(decode(jobs_raw))['jobs'] if job['run_id'] == args.run_id and job['name'] == 'cylindrical-native-zero']
    require(len(jobs) == 1, 'Provider validation job missing or ambiguous')
    job = jobs[0]
    needed_steps = ["Check out this validation branch's helpers", 'Check out the exact published proof source',
                    'Prepare the disposable workspace and verified compiler', 'Bind all changed-source descendants to fresh replay',
                    'Bootstrap exact official external caches', 'Restore per-module proof progress from this PR or its base branch',
                    'Check all thirteen exact owned targets freshly and strictly', 'Preserve exact compiler evidence and candidate artifacts',
                    "Upload this job's independent review candidate"]
    for name in needed_steps:
        matches = [step for step in job['steps'] if step['name'] == name]
        require(len(matches) == 1 and matches[0]['status'] == 'completed' and matches[0]['conclusion'] == 'success', 'Required provider step has not succeeded: ' + name)
    log_text = job_log.decode()
    for commit in (HELPER, PROOF):
        require('git checkout --progress --force ' + commit in log_text, 'Actual checkout is not identified in provider job log: ' + commit)

    raw_to_copy = {}
    with zipfile.ZipFile(zip_path) as archive:
        infos = archive.infolist()
        names = [item.filename for item in infos]
        require(len(names) == len(set(names)), 'Duplicate ZIP member names')
        for item in infos:
            name, path = item.filename, PurePosixPath(item.filename)
            require(not path.is_absolute() and '..' not in path.parts and '\\' not in name and '\x00' not in name, 'Unsafe ZIP member')
            require(str(path) == name.rstrip('/') and not stat.S_ISLNK(item.external_attr >> 16), 'Noncanonical or symlink ZIP member')
        files = {item.filename: item for item in infos if not item.is_dir()}
        manifest_raw = archive.read('manifest.json')
        manifest = decode(manifest_raw)
        require(manifest['schema'] == 'cylindrical-native-zero-evidence/v1' and manifest['source_commit'] == PROOF, 'Archive source/schema differs')
        require(str(manifest['run_id']) == run and str(manifest['run_attempt']) == attempt and manifest['compiler_sha256'] == COMPILER, 'Archive run/compiler differs')
        require(set(files) == set(manifest['files']) | {'manifest.json'}, 'ZIP member set differs from its manifest')
        for name, record in manifest['files'].items():
            require(files[name].file_size == record['bytes'] and is_hash(record['sha256']), 'ZIP member size/hash declaration differs: ' + name)
            with archive.open(name) as stream:
                require(hashlib.file_digest(stream, 'sha256').hexdigest() == record['sha256'], 'ZIP member digest differs: ' + name)

        def raw(name, preserve=False):
            require(name in manifest['files'], 'Required actual evidence member is missing: ' + name)
            value = archive.read(name)
            require(sha(value) == manifest['files'][name]['sha256'], 'ZIP evidence changed: ' + name)
            if preserve:
                raw_to_copy[name] = value
            return value

        def obj(name, preserve=False):
            return decode(raw(name, preserve))

        raw_to_copy['manifest.json'] = manifest_raw
        candidate_name = 'cylindrical-zero-acceptance-candidate.json'
        hosted = obj(candidate_name, True)
        require(manifest['candidate_complete'] is True and hosted['schema'] == 'cylindrical-native-zero-hosted-candidate/v1', 'No actual complete hosted candidate')
        require(hosted['status'] == 'strict-checks-complete-independent-review-required', 'Hosted validator did not finish its checks')
        require(hosted['proof_source_commit'] == PROOF and hosted['owned_source_sha256'] == spec['files'], 'Hosted source binding differs')
        require(len(hosted['targets']) == 13 and set(hosted['targets']) == set(targets) and set(hosted['target_receipts']) == set(targets), 'Hosted thirteen-root inventory differs')
        require(str(hosted['run_id']) == run and str(hosted['run_attempt']) == attempt and hosted['compiler_sha256'] == COMPILER, 'Hosted candidate belongs to another run/compiler')
        github_sha, workflow_sha = hosted['workflow_commit'], hosted['workflow_sha']
        require(is_hash(github_sha, 40) and is_hash(workflow_sha, 40), 'Missing actual merge/workflow identity')
        require('CONSERVATION_CI_WORKFLOW_SHA: ' + workflow_sha in log_text, 'Actual workflow identity is absent from provider log')
        require(all(type(hosted[key]) in (int, float) and math.isfinite(hosted[key]) for key in ('started_unix', 'finished_unix')) and hosted['started_unix'] <= hosted['finished_unix'], 'Invalid hosted validation interval')
        prepare = obj('ci-prepare.json', True)
        require(prepare['proof_source_commit'] == PROOF and prepare['files'] == spec['files'] and prepare['compiler_sha256'] == COMPILER, 'Preparation source/compiler differs')
        require(prepare['workflow_commit'] == github_sha and prepare['workflow_sha'] == workflow_sha, 'Preparation merge/workflow identities differ')
        require(prepare['toolchain_archive_sha256'] == TOOLCHAIN_ARCHIVE and prepare['logical_base'] == LOGICAL_BASE and prepare['logical_repo'] == LOGICAL_REPO and prepare['logical_lean'] == LOGICAL_LEAN, 'Prepared compiler archive/logical roots differ')
        closure_raw = raw('current-closure.json', True)
        nodes = decode(closure_raw)
        policy_raw = raw('transitive-source-replay-policy.json', True)
        policy = decode(policy_raw)
        provenance = obj('ci-bootstrap/provenance.json', True)
        before_sources = obj('ci-bootstrap/source-config-before.json', True)
        source_hashes = obj('ci-bootstrap/source-config-after.json', True)
        require(before_sources == source_hashes and provenance['sources_and_configurations_unchanged'] is True, 'Bootstrap source/configuration inventory is unstable')
        require(provenance['status'] == 'ready' and provenance['external_proof_build_fallback'] is False and provenance['all_six_external_parts'] is True, 'External foundation bootstrap was not complete')
        require(provenance['builder_sha256'] == HELPER_HASHES[SCRIPTS + 'lean_build.py'] and provenance['helper_sha256'] == HELPER_HASHES[SCRIPTS + 'bootstrap_external.py'], 'Actual bootstrap/builder bytes differ from reviewed helper')
        require(provenance['closure_sha256'] == sha(closure_raw) and provenance['closure_count'] == len(nodes), 'Bootstrap closure differs')
        require(provenance['target_inventory_sha256'] == HELPER_HASHES[SCRIPTS + 'targets.txt'] and set(provenance['targets']) == set(targets), 'Bootstrap target inventory differs')
        require(provenance['compiler']['lean_sha256'] == COMPILER and provenance['compiler']['toolchain'] == 'leanprover/lean4:v4.36.0', 'Bootstrap compiler differs')
        ci = provenance['ci']
        require(ci['GITHUB_REPOSITORY'] == 'gexahedron/unit-vector-flows-lean' and ci['GITHUB_JOB'] == 'cylindrical-native-zero' and str(ci['GITHUB_RUN_ID']) == run and str(ci['GITHUB_RUN_ATTEMPT']) == attempt and ci['GITHUB_SHA'] == github_sha and ci['GITHUB_WORKFLOW_SHA'] == workflow_sha, 'Bootstrap CI identity differs')
        root_config_bytes = committed_files(repo, PROOF, CONFIGS)
        configs = {name: sha(value) for name, value in root_config_bytes.items()}
        require(provenance['root_configs'] == configs, 'Bootstrap root configurations differ from immutable proof')
        for name, value in root_config_bytes.items():
            read(repo / name, sha(value))
            require(source_hashes[LOGICAL_REPO + '/' + name] == sha(value), 'Recorded root configuration differs')
        global_configs = {LOGICAL_REPO + '/' + name: configs[name] for name in CONFIGS}
        package_manifest = decode(root_config_bytes['lake-manifest.json'])
        pins = {entry['name']: entry for entry in package_manifest['packages']}
        require(len(pins) == 10 and set(provenance['packages']) == set(pins), 'Package pin inventory differs')
        for name, pin in pins.items():
            actual = provenance['packages'][name]
            require(pin['type'] == 'git' and pin.get('subDir') is None and actual['head'] == actual['revision'] == pin['rev'] and actual['url'].rstrip('/').removesuffix('.git') == pin['url'].rstrip('/').removesuffix('.git') and is_hash(actual['tree'], 40), 'Actual package pin differs: ' + name)
        require(provenance['repository']['head'] == PROOF and provenance['repository']['tree'] == git(repo, 'rev-parse', PROOF + '^{tree}').decode().strip(), 'Actual project Git tree differs')
        allowed_roots = {LOGICAL_REPO} | {LOGICAL_REPO + '/.lake/packages/' + name for name in pins}
        projects = set()
        for module, node in nodes.items():
            require(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*', module) is not None and node['root'] in allowed_roots, 'Unexpected closure module/root')
            relative = module.replace('.', '/')
            require(node['source'] == node['root'] + '/' + relative + '.lean' and node['output'] == node['root'] + '/.lake/build/lib/lean/' + relative + '.olean', 'Noncanonical hosted source/output path: ' + module)
            require(is_hash(source_hashes[node['source']]), 'Missing authenticated closure source hash: ' + module)
            if node['root'] == LOGICAL_REPO:
                projects.add(module)
        require(pending_profile <= projects and set(targets) <= projects, 'Reviewed resource/target set escapes project closure')
        project_names = sorted(module.replace('.', '/') + '.lean' for module in projects)
        project_blobs = committed_files(repo, PROOF, project_names)
        current_project_hashes = {}
        for module in sorted(projects):
            relative = module.replace('.', '/') + '.lean'
            value = project_blobs[relative]
            digest = sha(value)
            require(source_hashes[nodes[module]['source']] == digest and header_imports(value) == nodes[module]['imports'], 'Hosted project source/imports differ from immutable proof: ' + module)
            read(repo / relative, digest)
            current_project_hashes[relative] = digest
        require({name: current_project_hashes[name] for name in owned_paths} == spec['files'], 'Current owned sources differ')
        del project_blobs
        source_tree = tree_blobs(repo, PROOF)
        baseline_tree = tree_blobs(repo, BASELINE)
        changed = {name[:-5].replace('/', '.') for name, (_, blob) in source_tree.items() if name.startswith('JainFirst/') and name.endswith('.lean') and baseline_tree.get(name, (None, None))[1] != blob}
        require(policy['schema'] == 'forced-transitive-source-replay-v1' and policy['baseline_immutable_source'] == BASELINE, 'Unexpected replay policy')
        require(len(policy['changed_project_sources']) == len(changed) and set(policy['changed_project_sources']) == changed and policy['seeds'] == sorted(changed | set(targets)), 'Replay seeds differ from immutable source changes')
        seeds = set(policy['seeds'])
        digests, masks, affected, visiting = {}, {}, {}, set()
        indices = {module: index for index, module in enumerate(sorted(nodes))}

        def package_configuration(root):
            if root == LOGICAL_REPO:
                return {}
            return {root + '/' + name: source_hashes[root + '/' + name] for name in PACKAGE_CONFIGS if root + '/' + name in source_hashes}

        def source_digest(module):
            if module in digests:
                return digests[module]
            if module not in nodes:
                require(module.split('.')[0] in {'Init', 'Lean', 'Std', 'Lake'}, 'Missing non-builtin import in hosted closure: ' + module)
                value = {'builtin': module, 'compiler': COMPILER}
                masks[module], affected[module] = 0, False
            else:
                require(module not in visiting, 'Cyclic hosted import graph')
                visiting.add(module)
                node = nodes[module]
                children = [[name, source_digest(name)] for name in node['imports']]
                value = {'module': module, 'source': node['source'], 'source_sha256': source_hashes[node['source']],
                         'configuration': global_configs, 'packageConfiguration': package_configuration(node['root']),
                         'packageOptions': package_options(module, node['root']), 'compiler': COMPILER, 'imports': children}
                mask = 1 << indices[module]
                for name in node['imports']:
                    mask |= masks[name]
                masks[module] = mask
                affected[module] = module in seeds or any(affected[name] for name in node['imports'])
                visiting.remove(module)
            digests[module] = sha(canonical(value))
            return digests[module]

        for module in targets:
            source_digest(module)
        reached = {module for module in digests if module in nodes}
        require(reached == set(nodes), 'Hosted closure has omitted or extra source nodes')

        def certificate(module):
            return {'schema': 'recursive-source-dag-sha256-v1', 'module': module,
                    'sha256': digests[module], 'source_modules': masks[module].bit_count()}

        external_raw = raw('ci-bootstrap/external-artifacts.json', True)
        require(sha(external_raw) == provenance['external_artifact_inventory_sha256'], 'External artifact inventory binding differs')
        external = decode(external_raw)
        require(set(external) == set(nodes) - projects and provenance['external_module_count'] == len(external) and provenance['artifact_part_count'] == 6 * len(external), 'External foundation inventory differs')
        artifact_maps = {}

        def output_paths(module):
            stem = nodes[module]['output'][:-len('.olean')]
            return {suffix: stem + suffix for suffix in PARTS}

        for module, record in external.items():
            require(not affected[module] and record['source_sha256'] == source_hashes[nodes[module]['source']] and set(record['artifacts']) == set(PARTS), 'External source/artifact keys differ: ' + module)
            paths = output_paths(module)
            artifact_maps[module] = {}
            for suffix in PARTS:
                part = record['artifacts'][suffix]
                require(part['path'] == paths[suffix] and is_hash(part['sha256']) and type(part['bytes']) is int and part['bytes'] >= 0, 'Invalid pinned external part')
                artifact_maps[module][part['path']] = part['sha256']

        receipts, receipt_hashes = {}, {}
        for module in sorted(projects):
            name = 'receipts/' + module + '.json'
            receipt_raw = raw(name, module in targets)
            receipt, digest = decode(receipt_raw), sha(receipt_raw)
            require(receipt['module'] == module and type(receipt['exit_code']) is int and receipt['exit_code'] == 0 and receipt['stable'] is True, 'Project receipt is not a stable success: ' + module)
            require(receipt['source_and_imports_before'] == receipt['source_and_imports_after'] and receipt['all_six_artifacts'] is True, 'Project receipt inputs/outputs incomplete: ' + module)
            require(set(receipt['artifacts']) == set(output_paths(module).values()) and all(is_hash(h) for h in receipt['artifacts'].values()), 'Project receipt six-part inventory differs: ' + module)
            require(type(receipt['warningAsError']) is bool and receipt['packageOptions'] == [] and receipt['packageConfiguration'] == {}, 'Project compiler options differ: ' + module)
            expected_command = [LOGICAL_LEAN, '-j1', '-M' + str(memory(module))]
            if receipt['warningAsError']:
                expected_command.append('-DwarningAsError=true')
            expected_command += ['-o', nodes[module]['output'], '-i', nodes[module]['output'][:-6] + '.ilean', nodes[module]['source']]
            require(receipt['command'] == expected_command and receipt['cwd'] == LOGICAL_REPO, 'Project compiler recipe differs: ' + module)
            require(receipt['compilerDistribution'] == {'release': 'v4.36.0', 'lean_binary_sha256': COMPILER} and not receipt.get('verificationKind'), 'Project compiler/provenance differs: ' + module)
            log = raw('logs/' + module + '.log', module in targets)
            require(sha(log) == receipt['log_sha256'], 'Project log digest differs: ' + module)
            if module in targets:
                require(receipt['warningAsError'] is True and digest == hosted['target_receipts'][module], 'Owned strict receipt binding differs: ' + module)
                execution = receipt['ciExecution']
                require(str(execution['GITHUB_RUN_ID']) == run and str(execution['GITHUB_RUN_ATTEMPT']) == attempt and execution['GITHUB_SHA'] == github_sha and execution['CONSERVATION_CI_WORKFLOW_SHA'] == workflow_sha, 'Owned receipt is from a different run/workflow: ' + module)
                require(hosted['started_unix'] <= execution['started_unix_time'] <= execution['finished_unix_time'] <= hosted['finished_unix'], 'Owned receipt is not fresh in this validation interval: ' + module)
                if module != AUDIT:
                    require(log == b'', 'Nonempty owned success log requires separate review: ' + module)
            if affected[module]:
                replay = receipt['sourceReplay']
                require(replay['kind'] == 'fresh-compiler' and type(replay['strictInvocation']) is bool and replay['strictInvocation'] == receipt['warningAsError'], 'Affected receipt lacks its actual compiler replay: ' + module)
                require(replay['before'] == replay['after'] == certificate(module), 'Actual recursive source replay differs: ' + module)
                require(replay['started_unix_time'] <= replay['finished_unix_time'], 'Invalid source replay interval')
            receipts[module], receipt_hashes[module] = receipt, digest
            artifact_maps[module] = receipt['artifacts']

        for module, receipt in receipts.items():
            expected_inputs = {nodes[module]['source']: source_hashes[nodes[module]['source']], **global_configs}
            for child in nodes[module]['imports']:
                if child in nodes:
                    expected_inputs[nodes[child]['source']] = source_hashes[nodes[child]['source']]
                    expected_inputs.update(artifact_maps[child])
            require(receipt['source_and_imports_after'] == expected_inputs, 'Hosted direct input graph differs: ' + module)
        replay_validation = hosted['source_replay_validation']
        expected_affected = {module for module in nodes if affected[module]}
        require(replay_validation['schema'] == 'recursive-source-dag-sha256-v1' and replay_validation['policy_sha256'] == sha(policy_raw), 'Final replay validation policy/schema differs')
        validated = replay_validation['validated']
        require(replay_validation['affected_count'] == len(expected_affected) == len(validated) and {row['module'] for row in validated} == expected_affected, 'Final replay validation is incomplete')
        for row in validated:
            module = row['module']
            require(module in receipts and row['receipt'] == LOGICAL_BUILD + '/receipts/' + module + '.json' and row['receipt_sha256'] == receipt_hashes[module] and row['certificate'] == certificate(module), 'Final replay receipt/certificate binding differs: ' + module)

        owned_artifacts = {}
        for module in targets:
            owned_artifacts[module] = {}
            for original_path, digest in receipts[module]['artifacts'].items():
                prefix = LOGICAL_REPO + '/.lake/build/lib/lean/'
                require(original_path.startswith(prefix), 'Owned artifact escapes its original root')
                member = 'target-artifacts/' + original_path[len(prefix):]
                require(member in manifest['files'] and manifest['files'][member]['sha256'] == digest, 'Actual owned ZIP artifact differs: ' + module)
                owned_artifacts[module][original_path] = {'zipMember': member, 'sha256': digest, 'bytes': manifest['files'][member]['bytes']}
        audit_log = raw('logs/' + AUDIT + '.log', True)
        rows, origins, total, axioms = audit_inventory(audit_log, targets)
        inventory = {'schema': 'gexahedron.cylindrical-actual-origin-inventory/v1', 'proofCommit': PROOF,
                     'auditModule': AUDIT, 'auditReceiptOriginalSha256': receipt_hashes[AUDIT],
                     'auditLogSha256': sha(audit_log), 'declarations': rows, 'origins': origins, 'total': total}
        inventory_raw = encoded(inventory)
        sources_raw = encoded({'schema': 'gexahedron.hosted-project-source-check/v1', 'actualHostedProofCommit': PROOF,
                               'source': 'Authenticated hosted bootstrap inventory, immutable proof Git blobs, and current project source files; no local artifact input.',
                               'projectSourceSha256': current_project_hashes, 'rootConfigurationSha256': configs})
        paper_path = 'paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex'
        paper_hash = sha(read(repo / paper_path))
        final = {
            'schema': 'gexahedron.cylindrical-isolated-index-candidate/v1', 'status': 'pending-independent-acceptance',
            'date': datetime.datetime.now(ZoneInfo('Europe/Berlin')).date().isoformat(),
            'source': {'proofCommit': PROOF, 'ownedSourceSha256': spec['files'], 'paperSourceSha256': paper_hash},
            'verification': {
                'receiptFormat': RECEIPT_FORMAT, 'expectedStrictRoots': targets, 'freshRootCount': len(targets),
                'freshRootCountMeaning': 'All thirteen actual owned-source strict compiler successes have this hosted run/attempt identity and lie within its validation interval.',
                'strictReceipts': {module: {'path': 'raw-hosted/receipts/' + module + '.json', 'sha256': receipt_hashes[module]} for module in targets},
                'originalReceiptSha256': {module: receipt_hashes[module] for module in targets},
                'receiptRepresentation': 'Original hosted receipt bytes are copied unchanged; absolute source/artifact paths and source_and_imports maps are not rewritten into the local receipt format.',
                'compilerSha256': COMPILER, 'configurationSha256': configs,
                'hosted': {
                    'runId': run, 'runAttempt': attempt, 'providerArtifactId': args.artifact_id, 'providerJobId': job['id'],
                    'helperCommit': HELPER, 'githubSha': github_sha, 'workflowSha': workflow_sha,
                    'identityMeaning': 'helperCommit is the provider head and actual helpers checkout; githubSha is the recorded PR event merge identity; workflowSha is the separately recorded workflow identity. None is substituted for the actual proof checkout.',
                    'logicalRepository': LOGICAL_REPO, 'logicalCompiler': LOGICAL_LEAN,
                    'rawCandidate': {'path': 'raw-hosted/' + candidate_name, 'sha256': manifest['files'][candidate_name]['sha256']},
                    'archive': {'path': 'hosted-evidence.zip', 'sha256': zip_digest, 'bytes': zip_before[2]},
                    'manifest': {'path': 'raw-hosted/manifest.json', 'sha256': sha(manifest_raw), 'verifiedMemberCount': len(manifest['files'])},
                    'providerMetadata': {'path': 'provider/artifact-metadata.json', 'sha256': sha(provider_raw)},
                    'jobsMetadata': {'path': 'provider/jobs-metadata.json', 'sha256': sha(jobs_raw)},
                    'jobLog': {'path': 'provider/job.log', 'sha256': sha(job_log)},
                    'reviewedHelperFiles': HELPER_HASHES, 'actualPreparation': prepare,
                    'sourceReplayValidation': replay_validation,
                    'sourceReplayMeaning': 'Actual hosted replay certificates are preserved and independently compared with the authenticated recursive source graph. This assembler starts no compiler and does not replay inherited proof kernels.',
                    'sourceClosure': {'path': 'raw-hosted/current-closure.json', 'sha256': sha(closure_raw), 'sourceModules': len(nodes), 'projectModules': len(projects)},
                    'projectSourceCheck': {'path': 'verified-project-sources.json', 'sha256': sha(sources_raw)},
                    'ownedArtifacts': owned_artifacts,
                    'externalFoundation': {'provenancePath': 'raw-hosted/ci-bootstrap/provenance.json', 'provenanceSha256': manifest['files']['ci-bootstrap/provenance.json']['sha256'],
                                           'inventoryPath': 'raw-hosted/ci-bootstrap/external-artifacts.json', 'inventorySha256': sha(external_raw), 'pins': provenance['packages'],
                                           'scope': provenance['trust_scope']},
                    'inheritedProjectReceiptCount': len(projects - set(targets)),
                    'inheritedProjectEvidenceMeaning': 'All original inherited receipts/logs remain in the authenticated ZIP. Their recorded source/input/command/artifact graph was checked; their current compiled binary artifacts were not imported from the local lane.',
                },
            },
            'audit': {'implementationOrigins': total['modules'], 'requiredPublicHeads': total['required_public'], 'requiredTheorems': total['required_theorems'],
                      'requiredDefinitions': total['required_definitions'], 'observedDeclarations': total['declarations'], 'observedPrivateDeclarations': total['private'],
                      'observedAxioms': axioms, 'inventory': 'axiom-inventory.json', 'inventorySha256': sha(inventory_raw), 'auditLogSha256': sha(audit_log)},
            'pendingCoordinatorBindings': ['independent final acceptance', 'latest integrated main', 'final source/paper referee hash', 'durable publication/archive bindings'],
            'additionalCompilersStarted': 0,
        }

    for name, previous in fingerprints.items():
        require(stamp(Path(name)) == previous, 'Input changed during hosted candidate assembly: ' + name)
    output.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(zip_path, output / 'hosted-evidence.zip')
    with (output / 'hosted-evidence.zip').open('rb') as stream:
        require(hashlib.file_digest(stream, 'sha256').hexdigest() == zip_digest, 'Copied original ZIP differs')
    for name, value in raw_to_copy.items():
        destination = output / 'raw-hosted' / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(value)
    for name, value in [('artifact-metadata.json', provider_raw), ('jobs-metadata.json', jobs_raw), ('job.log', job_log)]:
        destination = output / 'provider' / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(value)
    for name, value in helper_files.items():
        destination = output / 'reviewed-helper' / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(value)
    (output / 'axiom-inventory.json').write_bytes(inventory_raw)
    (output / 'verified-project-sources.json').write_bytes(sources_raw)
    for name, previous in fingerprints.items():
        require(stamp(Path(name)) == previous, 'Input changed while preserving hosted candidate: ' + name)
    final_raw = encoded(final)
    (output / 'candidate.json').write_bytes(final_raw)
    print(json.dumps({'candidate': str(output / 'candidate.json'), 'candidateSha256': sha(final_raw),
                      'inventorySha256': sha(inventory_raw), 'status': final['status'],
                      'actualHostedProofCommit': PROOF, 'actualOwnedStrictSuccesses': len(targets),
                      'actualAuditTotal': total, 'additionalCompilersStarted': 0}, indent=2))


if __name__ == '__main__':
    main()
