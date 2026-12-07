"""Independently match hosted evidence against this exact local source/import environment."""
import hashlib
import json
import pathlib
import subprocess
import sys

BASE = pathlib.Path('/tmp/jain-c1c23a72-build')
REPO = pathlib.Path('/tmp/jain-c1c23a72-repo')
PKG = pathlib.Path('/workspace/scratch/9171561f449d/unit-vector-flows-lean/.lake/packages')
EVIDENCE = pathlib.Path(sys.argv[1])
HISTORICAL = '--allow-pinned-historical-source' in sys.argv[2:]
PARTS = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
CANON = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
CANON_COMPILER = '/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
LARGE_DEPENDENCIES = {'JainFirst.Pairwise.NativeRelativeContinuation' + s for s in
                      ('MovingTracks', 'CompactSelected', 'Windows', 'CompactRelative')}
manifest = json.loads((EVIDENCE / 'manifest.json').read_text())
spec = json.loads((EVIDENCE / 'helpers/expected-sources.json').read_text())
RUN = manifest['run_id']
primary_path = BASE / ('strict-primary-' + RUN + '.json')
primary = json.loads(primary_path.read_text()) if primary_path.is_file() else None
if manifest['candidate_complete']:
    assert primary is not None, 'Final acceptance review needs authenticated primary run/helper metadata'
    provider = primary['provider_run']
    assert str(provider['id']) == RUN and provider['conclusion'] == 'success'
    assert provider['status'] == 'completed' and provider['event'] == 'push'
    assert provider['head_sha'] == manifest['helper_head']
    assert provider['run_attempt'] == int(manifest['run_attempt'])
    artifact = primary['provider_artifact']
    assert artifact['workflow_run']['id'] == provider['id']
    assert artifact['workflow_run']['head_sha'] == provider['head_sha']
    extraction = json.loads(EVIDENCE.with_name(EVIDENCE.name + '-review.json').read_text())
    assert artifact['digest'] == 'sha256:' + extraction['zip_sha256']
    assert extraction['manifest_files_verified'] == len(manifest['files'])
    assert len(primary['provider_jobs']) == 1
    job = primary['provider_jobs'][0]
    assert job['id'] == primary['job_id'] and job['conclusion'] == 'success'
    assert all(step['conclusion'] == 'success' for step in job['steps'])
if primary is not None:
    assert primary['helper_commit'] == manifest['helper_head']
    assert primary['proof_source_commit'] == manifest['source_commit']
    assert str(primary['run_id']) == RUN
    helpers = EVIDENCE / 'helpers'
    assert {p.name for p in helpers.iterdir()} == set(primary['helper_blobs']) | {'workflow.yml'}
    for name, blob in primary['helper_blobs'].items():
        data = (helpers / name).read_bytes()
        assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == blob, name
    assert (helpers / 'workflow.yml').read_bytes() == primary['workflow']['primary_content'].encode()
REPLAY_REQUIRED = set(json.loads((EVIDENCE / 'replay-status.json').read_text())['source_replay_required'])
MEMO = {}


def sha(path):
    path = pathlib.Path(path)
    key = str(path)
    if key not in MEMO:
        MEMO[key] = hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None
    return MEMO[key]


compiler = sha(BASE / 'lean-overlay/bin/lean')
assert manifest['compiler_sha256'] == compiler
assert manifest['source_commit'] == spec['source_commit']
worktree_drift = []
for path, digest in {**spec['files'], **spec['strict_dependency_sources'], **spec['configuration_files']}.items():
    archived = EVIDENCE / 'proof-source' / path
    assert sha(archived) == digest, path
    published = subprocess.check_output(['git', 'show', spec['source_commit'] + ':' + path], cwd=REPO)
    assert hashlib.sha256(published).hexdigest() == digest, path
    if sha(REPO / path) != digest:
        worktree_drift.append(path)
        assert HISTORICAL, 'Current worktree differs from immutable evidence: ' + path

fresh = {}
failed = {}
for module in spec['targets'] + spec['strict_dependencies']:
    path = EVIDENCE / 'receipts' / (module + '.json')
    if not path.is_file():
        continue
    receipt = json.loads(path.read_text())
    if receipt.get('ciExecution', {}).get('GITHUB_RUN_ID') != RUN:
        continue
    if receipt['exit_code'] != 0:
        failed[module] = {'exit_code': receipt['exit_code'], 'seconds': receipt['seconds'],
                          'command': receipt['command']}
        continue
    assert receipt['module'] == module and receipt['stable'] is True
    assert receipt['warningAsError'] is True and receipt['all_six_artifacts'] is True
    assert receipt['source_and_imports_before'] == receipt['source_and_imports_after']
    assert receipt['compilerDistribution']['lean_binary_sha256'] == compiler
    assert receipt['ciExecution']['GITHUB_SHA'] == manifest['helper_head']
    assert sha(EVIDENCE / 'logs' / (module + '.log')) == receipt['log_sha256']
    memory = 10000 if module in spec['targets'] or module in LARGE_DEPENDENCIES else 4096
    diagnostic = ['-Dtrace.profiler=true', '-Dtrace.profiler.threshold=1000'] if module in spec['targets'] else []
    output = CANON + '/.lake/build/lib/lean/' + module.replace('.', '/')
    expected_command = [CANON_COMPILER, '-j1', '-M' + str(memory)] + diagnostic + [
        '-DwarningAsError=true', '-o', output + '.olean', '-i', output + '.ilean',
        CANON + '/' + module.replace('.', '/') + '.lean']
    assert receipt['command'] == expected_command and receipt['cwd'] == CANON
    assert receipt['packageOptions'] == [] and receipt['packageConfiguration'] == {}
    if module in REPLAY_REQUIRED:
        assert receipt['sourceReplay']['kind'] == 'fresh-compiler'
        assert receipt['sourceReplay']['strictInvocation'] is True
        assert receipt['sourceReplay']['before'] == receipt['sourceReplay']['after']
    stem = EVIDENCE / 'fresh-artifacts' / module.replace('.', '/')
    expected_names = {str(stem) + suffix for suffix in PARTS}
    canonical = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/build/lib/lean/' + module.replace('.', '/')
    assert set(receipt['artifacts']) == {canonical + suffix for suffix in PARTS}
    for suffix in PARTS:
        assert sha(pathlib.Path(str(stem) + suffix)) == receipt['artifacts'][canonical + suffix]
    fresh[module] = receipt


def remap(path):
    if '/.lake/packages/' in path:
        tail = path.split('/.lake/packages/', 1)[1]
        if tail.startswith('TauCeti/.lake/build/lib/lean/'):
            return BASE / 'universal/external-lib' / tail.split('/.lake/build/lib/lean/', 1)[1]
        return PKG / tail
    if '/.lake/build/lib/lean/' in path:
        rel = path.split('/.lake/build/lib/lean/', 1)[1]
        candidate = EVIDENCE / 'fresh-artifacts' / rel
        if candidate.is_file():
            return candidate
        return BASE / 'universal/output/lib/lean' / rel
    if '/unit-vector-flows-lean/' in path:
        rel = path.split('/unit-vector-flows-lean/', 1)[1]
        archived = EVIDENCE / 'proof-source' / rel
        return archived if HISTORICAL and archived.is_file() else REPO / rel
    raise RuntimeError('Unexpected proof input path: ' + path)


failures = {}
for module, receipt in fresh.items():
    bad = [str(remap(path)) for path, digest in receipt['source_and_imports_after'].items()
           if sha(remap(path)) != digest]
    if bad:
        failures[module] = bad

closure = json.loads((EVIDENCE / 'exact-import-closure.json').read_text())
assert closure['compiler_sha256'] == compiler
source_mismatches = []
nodes = json.loads((EVIDENCE / 'current-closure.json').read_text())
assert set(nodes) == set(closure['modules'])
source_hashes = {}
for module, record in closure['modules'].items():
    current_source = remap(nodes[module]['source'])
    source_hashes[module] = sha(current_source)
    if source_hashes[module] != record['source_sha256']:
        source_mismatches.append(module)
    actual = [r[0] for r in record['imports'] if r[0] in nodes]
    scheduled = [d for d in nodes[module]['imports'] if d in nodes]
    assert actual == scheduled, module

# Independently recompute the recursive source certificates of a complete run.
# This is a pure digest calculation, with no imported hosted guard or compiler.
dag_mismatches = []
dag_checked = 0
candidate_path = EVIDENCE / 'relative-homotopy-acceptance-candidate.json'
if manifest['candidate_complete']:
    assert not failed and len(fresh) == len(set(spec['targets'] + spec['strict_dependencies']))
    candidate = json.loads(candidate_path.read_text())
    assert candidate['proof_source_commit'] == spec['source_commit']
    assert candidate['workflow_commit'] == manifest['helper_head']
    assert candidate['run_id'] == RUN and candidate['compiler_sha256'] == compiler
    assert candidate['owned_source_sha256'] == spec['files']
    assert candidate['targets'] == spec['targets']
    assert candidate['strict_dependencies'] == spec['strict_dependencies']
    assert all(sha(EVIDENCE / 'receipts' / (m + '.json')) == h
               for m, h in candidate['target_receipts'].items())
    configs = {CANON + '/' + p: h for p, h in spec['configuration_files'].items()}
    package_configs = {}

    def package_configuration(root):
        if root == CANON:
            return {}
        if root not in package_configs:
            local = remap(root + '/lakefile.toml').parent
            names = ('lakefile.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json')
            package_configs[root] = {root + '/' + n: sha(local / n) for n in names if (local / n).is_file()}
        return package_configs[root]

    def package_options(module, root):
        if pathlib.PurePosixPath(root).name == 'mathlib' and module.split('.')[0] in {'Mathlib', 'Archive', 'Counterexamples'}:
            return ['-Dpp.unicode.fun=true', '-DautoImplicit=false', '-DmaxSynthPendingDepth=3',
                    '-Dweak.linter.unreachableTactic=false', '-Dweak.linter.unnecessarySeqFocus=false',
                    '-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.style.header=true',
                    '-Dweak.linter.checkInitImports=true', '-Dweak.linter.allScriptsDocumented=true',
                    '-Dweak.linter.style.longFile=1500']
        if pathlib.PurePosixPath(root).name == 'TauCeti' and module.split('.')[0] == 'TauCeti':
            return ['-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.unusedVariables.analyzeTactics=true',
                    '-Dweak.linter.style.longFile=1500', '-Dweak.linter.style.longFileDefValue=1500',
                    '-Dweak.linter.style.header=true', '-DwarningAsError=true']
        return []

    digests, visiting = {}, set()

    def dag_digest(module):
        if module in digests:
            return digests[module]
        assert module not in visiting, module
        visiting.add(module)
        if module not in nodes:
            payload = {'builtin': module, 'compiler': compiler}
        else:
            node = nodes[module]
            payload = {'module': module, 'source': node['source'], 'source_sha256': source_hashes[module],
                       'configuration': configs, 'packageConfiguration': package_configuration(node['root']),
                       'packageOptions': package_options(module, node['root']), 'compiler': compiler,
                       'imports': [[d, dag_digest(d)] for d in node['imports']]}
        visiting.remove(module)
        digests[module] = hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        return digests[module]

    def reachable(module):
        visited = set()

        def visit(m):
            if m not in nodes or m in visited:
                return
            visited.add(m)
            for d in nodes[m]['imports']:
                visit(d)

        visit(module)
        return len(visited)

    policy_path = EVIDENCE / 'transitive-source-replay-policy.json'
    policy = json.loads(policy_path.read_text())
    seeds = set(policy['seeds'])
    affected_memo = {}

    def affected(module):
        if module not in nodes:
            return False
        if module not in affected_memo:
            affected_memo[module] = module in seeds or any(affected(d) for d in nodes[module]['imports'])
        return affected_memo[module]

    affected_set = {m for m in nodes if affected(m)}
    replay = candidate['source_replay_validation']
    assert replay['policy_sha256'] == sha(policy_path)
    assert replay['affected_count'] == len(affected_set)
    assert {r['module'] for r in replay['validated']} == affected_set
    for row in replay['validated']:
        module = row['module']
        receipt_path = EVIDENCE / 'receipts' / (module + '.json')
        receipt = json.loads(receipt_path.read_text())
        certificate = {'schema': 'recursive-source-dag-sha256-v1', 'module': module,
                       'sha256': dag_digest(module), 'source_modules': reachable(module)}
        assert row['receipt_sha256'] == sha(receipt_path)
        assert receipt['exit_code'] == 0 and receipt['stable'] is True
        assert receipt['sourceReplay']['kind'] == 'fresh-compiler'
        assert receipt['sourceReplay']['before'] == receipt['sourceReplay']['after'] == row['certificate']
        if row['certificate'] != certificate:
            dag_mismatches.append(module)
        dag_checked += 1

report = {'schema': 'jain-c1c23a72-hosted-evidence-local-review/v1',
          'run_id': RUN, 'source_commit': spec['source_commit'], 'helper_head': manifest['helper_head'],
          'compiler_sha256': compiler, 'fresh_strict_receipts_checked': len(fresh),
          'fresh_input_artifact_mismatches': failures, 'failed_receipts': failed,
          'actual_import_source_files_checked': len(closure['modules']),
          'actual_import_source_mismatches': source_mismatches,
          'candidate_complete': manifest['candidate_complete'],
          'helper_files_bound_to_primary_git': len(primary['helper_blobs']) + 1 if primary else None,
          'recursive_source_certificates_checked': dag_checked,
          'recursive_source_certificate_mismatches': dag_mismatches,
          'historical_source_mode': HISTORICAL, 'current_worktree_source_drift': worktree_drift,
          'scope': 'Authenticates exact current source/config/compiler/direct-import/output bindings of the fresh successful records, and matches every actual Lean import-closure source hash. The overall run can still fail; no unconditional proof acceptance is inferred from partial progress.'}
path = EVIDENCE.with_name(EVIDENCE.name + '-local-binding-review.json')
path.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k not in ('failed_receipts', 'scope')}, indent=2))
if failures or source_mismatches or dag_mismatches:
    sys.exit(1)
