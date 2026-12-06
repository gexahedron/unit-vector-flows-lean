#!/usr/bin/env python3
"""Read-only verification of the separate, provider-authenticated CI candidate.

This program does not invoke Lean, import the live builder, change statuses, or
authenticate GitHub. Obtain the expected run/attempt/commit from GitHub's raw run
and artifact objects, authenticate the downloaded ZIP digest, and compare this
helper with that workflow commit before running it. A pass verifies the recorded
compilation evidence; it does not independently replay inherited proof kernels.
"""
import argparse
import base64
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re

SOURCE_HEAD = '1cabafaff1e8a0c9833e419511dd08a774218a27'
IMPLEMENTATION_DIGEST = 'f04732fe70046d9fe18e126d1044e2930eceb9e45acf3662b14b73562f229a0a'
BINARY_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
ARCHIVE_SHA = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
SPEC_SHA = '019e6a986bb5e620fb0463e8b3ebd6e01c52efb371997aa3001ad7336472fc48'
POLICY_SHA = '709fd4e6bb9f99c70d9817962c392c13e4e6adabe258af4352c67a82167be90d'
AUDIT_SHA = '24d96ab246feac9905abf5a4673b7d7d567be7c4dc0a7d81c895eb249fe54fb1'
BASE = '/workspace/scratch/33b22a72589c'
REPO = BASE + '/unit-vector-flows-lean'
LEAN = '/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
BRANCH = 'refs/heads/codex/base-conservation-verification-20261206-33b22'
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
MAX_BYTES = 512 * 1024 * 1024
MAX_MEMBERS = 100000
EXPECTED_COUNTS = {'closure': 11608, 'project': 3316, 'external': 8292,
                   'strict': 11, 'source_replay': 14, 'forced_fresh': 21}
MEMORY_FAILURE_LOG = (b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: "
                      b"excessive memory consumption detected at 'interpreter' "
                      b"(potential solution: increase memory consumption threshold)")
MAX_RETRY_RECEIPT_BYTES = 4 * 1024 * 1024
MAX_RETRY_LOG_BYTES = 4096


def require(ok, message):
    if not ok:
        raise ValueError(message)


def file_hash(path):
    require(path.is_file() and not path.is_symlink(), 'Not a regular evidence file: ' + str(path))
    before = path.stat()
    result = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            result.update(block)
    after = path.stat()
    signature = lambda st: (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
    require(signature(before) == signature(after), 'Evidence changed while hashing: ' + str(path))
    return result.hexdigest()


def load_json(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'Duplicate JSON key: ' + key)
            result[key] = value
        return result
    def invalid_constant(value):
        raise ValueError('Non-finite JSON value: ' + value)
    return json.loads(path.read_text(), object_pairs_hook=unique, parse_constant=invalid_constant)


def member(root, name):
    relative = PurePosixPath(name)
    require(isinstance(name, str) and name and '\\' not in name and '\x00' not in name
            and not relative.is_absolute() and all(p not in {'.', '..'} for p in relative.parts)
            and relative.as_posix() == name, 'Unsafe evidence member: ' + str(name))
    path = root.joinpath(*relative.parts)
    require(path.resolve().is_relative_to(root.resolve()), 'Evidence member escapes artifact')
    return path


def canonical_hash(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def topological(modules):
    done, visiting, order = set(), set(), []
    def visit(name):
        if name not in modules or name in done:
            return
        require(name not in visiting, 'Source import cycle: ' + name)
        visiting.add(name)
        for dependency in modules[name]['imports']:
            visit(dependency)
        visiting.remove(name)
        done.add(name)
        order.append(name)
    for name in sorted(modules):
        visit(name)
    return order


def artifact_paths(output):
    require(output.endswith('.olean'), 'Unexpected output extension')
    stem = output[:-len('.olean')]
    return {part: stem + part for part in PARTS}


def memory_mib(name):
    if name in {'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision',
                'JainFirst.Floer.Cards.TorusAlgebraBaseChange',
                'JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives',
                'JainFirst.Floer.V4.PairExistence.StationaryStripTrace'}:
        return 10000
    return 6144 if name == 'JainFirst.DiscRotatingFredholm' else 4096


def package_options(name, root):
    if Path(root).name == 'mathlib' and name.split('.')[0] in {'Mathlib', 'Archive', 'Counterexamples'}:
        return ['-Dpp.unicode.fun=true', '-DautoImplicit=false', '-DmaxSynthPendingDepth=3',
                '-Dweak.linter.unreachableTactic=false', '-Dweak.linter.unnecessarySeqFocus=false',
                '-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.style.header=true',
                '-Dweak.linter.checkInitImports=true', '-Dweak.linter.allScriptsDocumented=true',
                '-Dweak.linter.style.longFile=1500']
    if Path(root).name == 'TauCeti' and name.split('.')[0] == 'TauCeti':
        return ['-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.unusedVariables.analyzeTactics=true',
                '-Dweak.linter.style.longFile=1500', '-Dweak.linter.style.longFileDefValue=1500',
                '-Dweak.linter.style.header=true', '-DwarningAsError=true']
    return []


def replay_certificates(dag, order, affected):
    modules, digests = dag['modules'], {}
    for name in order:
        node = modules[name]
        for dependency in node['imports']:
            if dependency not in modules:
                digests[dependency] = canonical_hash({'builtin': dependency, 'compiler': BINARY_SHA})
        digests[name] = canonical_hash({
            'module': name, 'source': node['source'], 'source_sha256': node['source_sha256'],
            'configuration': dag['root_configuration'],
            'packageConfiguration': dag['package_configuration'][node['root']],
            'packageOptions': node['package_options'], 'compiler': BINARY_SHA,
            'imports': [[d, digests[d]] for d in node['imports']]})
    result = {}
    for name in sorted(affected):
        seen, pending = set(), [name]
        while pending:
            current = pending.pop()
            if current in modules and current not in seen:
                seen.add(current)
                pending.extend(modules[current]['imports'])
        result[name] = {'schema': 'recursive-source-dag-sha256-v1', 'module': name,
                        'sha256': digests[name], 'source_modules': len(seen)}
    return result


def expected_inputs(name, dag, inventory):
    node, modules = dag['modules'][name], dag['modules']
    inputs = {node['source']: node['source_sha256'], **dag['root_configuration']}
    for dependency in node['imports']:
        if dependency in modules:
            dep = modules[dependency]
            inputs[dep['source']] = dep['source_sha256']
            inputs.update({v['path']: v['sha256'] for v in inventory[dependency]['artifacts'].values()})
    return inputs


def finite_number(value):
    return isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value)


def checked_receipt_budget(name, q, node, is_strict):
    """Independently verify the embedded failed invocation before admitting 10000."""
    # is_strict comes from the independently hash-verified exact eleven targets.
    baseline = 10000 if is_strict else memory_mib(name)
    if 'memoryRetry' not in q:
        return baseline, None
    require(not is_strict and node['root'] == REPO and baseline in (4096, 6144)
            and 'verificationKind' not in q,
            'Only inherited project baseline invocations may have one retry')
    envelope = q['memoryRetry']
    require(envelope['schema'] == 'gexahedron.lean-memory-retry/v1'
            and type(envelope['retry_number']) is int and envelope['retry_number'] == 1
            and type(envelope['baseline_memory_mib']) is int and envelope['baseline_memory_mib'] == baseline
            and type(envelope['retry_memory_mib']) is int and envelope['retry_memory_mib'] == 10000,
            'Unreviewed memory retry policy')
    encoded = (envelope['failed_receipt_b64'], envelope['failed_log_b64'])
    limits = (MAX_RETRY_RECEIPT_BYTES, MAX_RETRY_LOG_BYTES)
    require(all(isinstance(value, str) and len(value) <= 4 * ((limit + 2) // 3)
                for value, limit in zip(encoded, limits)), 'Embedded failure exceeds its fixed bound')
    raw, log = (base64.b64decode(value, validate=True) for value in encoded)
    require(len(raw) <= limits[0] and len(log) <= limits[1]
            and hashlib.sha256(raw).hexdigest() == envelope['failed_receipt_sha256']
            and hashlib.sha256(log).hexdigest() == envelope['failed_log_sha256'], 'Embedded failed-byte hash differs')
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'Duplicate embedded receipt JSON key')
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('Non-finite embedded receipt JSON value')
    first = json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)
    require(first['module'] == name and 'memoryRetry' not in first and 'verificationKind' not in first
            and type(first['exit_code']) is int and first['exit_code'] != 0 and first['stable'] is True,
            'First invocation is not a direct stable baseline failure')
    require(log.strip() == MEMORY_FAILURE_LOG and first['log_sha256'] == envelope['failed_log_sha256'],
            'First failure is not the exact observed Lean memory exception')
    paths = artifact_paths(node['output'])
    expected = [LEAN, '-j1', '-M' + str(baseline), *node['package_options'],
                '-o', paths['.olean'], '-i', paths['.ilean'], node['source']]
    require(first['command'] == expected and q['command'] == expected[:2] + ['-M10000'] + expected[3:]
            and first['warningAsError'] is False, 'Memory retry changed the compiler recipe')
    for key in ('cwd', 'warningAsError', 'packageOptions', 'packageConfiguration', 'compilerDistribution', 'environment_sha256'):
        require(first[key] == q[key], 'Memory retry changed ' + key)
    require(isinstance(first['environment_sha256'], str)
            and re.fullmatch(r'[0-9a-f]{64}', first['environment_sha256']), 'Missing exact environment fingerprint')
    require(first['source_and_imports_before'] == first['source_and_imports_after']
            == q['source_and_imports_before'] == q['source_and_imports_after'], 'Inputs changed between memory attempts')
    require(envelope['failed_ci'] == first['ciExecution'] and envelope['retry_ci'] == q['ciExecution']
            and all(first['ciExecution'][k] == q['ciExecution'][k] for k in (
                'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT', 'GITHUB_SHA', 'CONSERVATION_CI_WORKFLOW_SHA')),
            'Memory attempts have different actual CI producers')
    start, finish = first['ciExecution']['started_unix_time'], first['ciExecution']['finished_unix_time']
    retry_start, retry_finish = q['ciExecution']['started_unix_time'], q['ciExecution']['finished_unix_time']
    admission = envelope['admission']
    require(all(finite_number(value) for value in (start, finish, retry_start, retry_finish, admission['unix_time']))
            and 0 < start <= finish <= admission['unix_time'] <= retry_start <= retry_finish
            and type(admission['other_workers']) is int and admission['other_workers'] == 0
            and type(admission['available_memory_mib']) is int and admission['available_memory_mib'] >= 12048,
            'Memory retry was not admitted once, in isolation, above its resource bound')
    stem = BASE + '/build/receipts/history/' + name + '.' + envelope['failed_receipt_sha256']
    require(envelope['history'] == {
        'receipt': {'path': stem + '.json', 'sha256': envelope['failed_receipt_sha256']},
        'log': {'path': stem + '.log', 'sha256': envelope['failed_log_sha256']}}, 'Failed history identity differs')
    require(('sourceReplay' in first) == ('sourceReplay' in q), 'Recursive replay evidence was dropped or invented')
    if 'sourceReplay' in q:
        old, new = first['sourceReplay'], q['sourceReplay']
        require(old['kind'] == 'fresh-compiler' and old['strictInvocation'] is False
                and old['before'] == old['after'] == new['before'] == new['after']
                and new['kind'] == old['kind'] and new['strictInvocation'] is False
                and old['started_unix_time'] == start and finite_number(old['finished_unix_time'])
                and finish <= old['finished_unix_time'] <= admission['unix_time']
                and new['started_unix_time'] == retry_start and finite_number(new['finished_unix_time'])
                and retry_finish <= new['finished_unix_time'],
                'First recursive source replay is unstable or changed')
    return 10000, {'module': name, 'baseline_memory_mib': baseline, 'retry_memory_mib': 10000,
                   'failed_receipt_sha256': envelope['failed_receipt_sha256'],
                   'failed_log_sha256': envelope['failed_log_sha256']}


def check_receipt(name, q, dag, inventory, strict, forced, certificates, run, identity):
    node = dag['modules'][name]
    require(q['module'] == name and not q.get('verificationKind'), 'Not a direct compiler receipt: ' + name)
    require(q['exit_code'] == 0 and q['stable'] is True and q['all_six_artifacts'] is True,
            'Incomplete compiler receipt: ' + name)
    require(q['compilerDistribution'] == {'release': 'v4.36.0', 'lean_binary_sha256': BINARY_SHA},
            'Wrong receipt compiler: ' + name)
    inputs = expected_inputs(name, dag, inventory)
    require(q['source_and_imports_before'] == q['source_and_imports_after'] == inputs,
            'Direct source/import hashes differ: ' + name)
    require(q['artifacts'] == {v['path']: v['sha256'] for v in inventory[name]['artifacts'].values()},
            'Receipt output hashes differ: ' + name)
    options = node['package_options']
    require(q['packageOptions'] == options and q['packageConfiguration'] == dag['package_configuration'][node['root']],
            'Receipt package settings differ: ' + name)
    require(q['cwd'] == node['root'] == REPO, 'Unexpected project compiler working directory: ' + name)
    is_strict = name in strict
    budget, retry = checked_receipt_budget(name, q, node, is_strict)
    command = [LEAN, '-j1', '-M' + str(budget), *options]
    if is_strict:
        command.append('-DwarningAsError=true')
    paths = artifact_paths(node['output'])
    command += ['-o', paths['.olean'], '-i', paths['.ilean'], node['source']]
    require(q['command'] == command and q['warningAsError'] is (is_strict or '-DwarningAsError=true' in options),
            'Exact compiler command/strictness differs: ' + name)
    ci = q['ciExecution']
    require(all(re.fullmatch(r'[1-9][0-9]*', ci.get(key, '')) for key in ('GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT'))
            and all(re.fullmatch(r'[0-9a-f]{40}', ci.get(key, '')) for key in ('GITHUB_SHA', 'CONSERVATION_CI_WORKFLOW_SHA')),
            'Missing concrete producer identity: ' + name)
    require(ci['GITHUB_SHA'] == ci['CONSERVATION_CI_WORKFLOW_SHA'], 'Producer workflow differs: ' + name)
    start, finish = ci['started_unix_time'], ci['finished_unix_time']
    require(finite_number(start) and finite_number(finish) and start <= finish, 'Invalid compiler times: ' + name)
    if name in forced:
        require(all(ci[key] == identity[key] for key in identity)
                and run['started_unix_time'] <= start <= finish <= run['finished_unix_time'],
                'Forced module is not fresh in the authenticated run: ' + name)
        if retry is not None:
            require(run['started_unix_time'] <= q['memoryRetry']['failed_ci']['started_unix_time'],
                    'Forced module first memory attempt predates the authenticated run: ' + name)
    if name in certificates:
        replay = q['sourceReplay']
        require(replay['kind'] == 'fresh-compiler' and replay['strictInvocation'] is is_strict
                and replay['before'] == replay['after'] == certificates[name],
                'Recursive source replay differs: ' + name)
        require(replay['started_unix_time'] == start and finite_number(replay['finished_unix_time'])
                and finish <= replay['finished_unix_time'] <= run['finished_unix_time'],
                'Invalid recursive replay time window: ' + name)
    return retry


def audit_summary(log, source, targets):
    table = re.search(r'let required : Array \(Name × Name × String\) := #\[(.*?)\]\s*unless required.size', source, re.S)
    require(table is not None, 'Missing frozen required-head table')
    required = re.findall(r'\(`([A-Za-z_0-9.]+), `([A-Za-z_0-9.]+), "(theorem|definition|structure)"\)', table[1])
    require(len(required) == len({row[0] for row in required}) == 35
            and {row[1] for row in required} == set(targets[:-1]), 'Wrong frozen public-head identities')
    parsed = {'AXIOMS': [], 'ORIGIN': [], 'SUMMARY': []}
    for line in log.splitlines():
        match = re.search(r'NATIVE_BASE_ALL_STAGE_CONSERVATION_(AXIOMS|ORIGIN|SUMMARY) (\{.*\})', line)
        if match:
            parsed[match[1]].append(json.loads(match[2]))
    require(len(parsed['SUMMARY']) == 1, 'Missing or duplicate actual audit summary')
    summary, rows, origins = parsed['SUMMARY'][0], parsed['AXIOMS'], parsed['ORIGIN']
    require(summary['origins'] == 10 and summary['required_public'] == 35, 'Wrong actual audit scope')
    require(len(origins) == 10 and {r['module'] for r in origins} == set(targets[:-1]), 'Wrong actual audit origins')
    require({r['module'] for r in rows} == set(targets[:-1]), 'Missing actual declaration origin')
    require(len({r['name'] for r in rows}) == len(rows) == summary['declarations'], 'Duplicate/missing declarations')
    require(all(type(r['private']) is bool and type(r['required_public']) is bool for r in rows), 'Invalid audit flags')
    require(sum(r['private'] for r in rows) == summary['private'], 'Wrong private count')
    require({(r['name'], r['module']) for r in rows if r['required_public']}
            == {(name, owner) for name, owner, _ in required}
            and sum(r['required_public'] for r in rows) == 35
            and all(not r['private'] for r in rows if r['required_public']), 'Public-head identities differ')
    require(set(summary['distinct_axioms']) == {a for r in rows for a in r['axioms']}
            <= {'propext', 'Classical.choice', 'Quot.sound'}, 'Unexpected recursive axioms')
    for origin in origins:
        belonging = [r for r in rows if r['module'] == origin['module']]
        require(len(belonging) == origin['declarations']
                and sum(r['private'] for r in belonging) == origin['private']
                and sum(r['required_public'] for r in belonging) == origin['required_public'], 'Origin counts differ')
    # Kinds are checked by the freshly compiled, source-pinned Lean audit; the
    # output rows themselves contain names/owners/flags/axioms, not kind fields.
    return parsed, required


def verify(root, run_id, run_attempt, workflow_commit):
    root = Path(root)
    require(root.is_dir() and not root.is_symlink(), 'Expected a real evidence directory')
    require(re.fullmatch(r'[1-9][0-9]*', run_id) and re.fullmatch(r'[1-9][0-9]*', run_attempt)
            and re.fullmatch(r'[0-9a-f]{40}', workflow_commit), 'Invalid externally supplied run identity')
    manifest = load_json(root / 'manifest.json')
    require(manifest['schema'] == 'gexahedron.base-conservation-proof-evidence/v1'
            and manifest['packaging_status'] == 'complete' and manifest['verification_status'] == 'candidate-pass'
            and manifest['accepted'] is False and not manifest['errors'], 'Not a complete candidate')
    identity = {'GITHUB_RUN_ID': run_id, 'GITHUB_RUN_ATTEMPT': run_attempt,
                'GITHUB_SHA': workflow_commit, 'CONSERVATION_CI_WORKFLOW_SHA': workflow_commit}
    require(manifest['ci_execution'] == identity and manifest['repository'] == 'gexahedron/unit-vector-flows-lean'
            and manifest['ref'] == BRANCH, 'Candidate is not from the externally supplied GitHub run')
    require(manifest['proof_source_commit'] == SOURCE_HEAD and manifest['implementation_digest'] == IMPLEMENTATION_DIGEST
            and manifest['compiler_sha256'] == BINARY_SHA and manifest['counts'] == EXPECTED_COUNTS,
            'Wrong frozen proof/compiler/scope')
    files = manifest['files']
    require(len(files) < MAX_MEMBERS and 'manifest.json' not in files, 'Invalid payload inventory size')
    actual = set()
    for path in root.rglob('*'):
        require(not path.is_symlink(), 'Symlink in candidate evidence')
        if path.is_file():
            actual.add(path.relative_to(root).as_posix())
    require(actual == set(files) | {'manifest.json'}, 'Unlisted or missing artifact members')
    total = 0
    for name, record in files.items():
        path = member(root, name)
        require(type(record['bytes']) is int and record['bytes'] >= 0
                and path.stat().st_size == record['bytes'] and file_hash(path) == record['sha256'],
                'Payload hash/size differs: ' + name)
        total += record['bytes']
    require(total == manifest['payload_bytes'] and manifest['max_total_bytes'] == MAX_BYTES
            and total + (root / 'manifest.json').stat().st_size == manifest['total_artifact_bytes'] <= MAX_BYTES,
            'Artifact byte bound differs')
    read = lambda name: load_json(member(root, name))
    require(files['helpers/expected-sources.json']['sha256'] == SPEC_SHA
            and files['helpers/transitive-source-replay-policy.json']['sha256'] == POLICY_SHA,
            'Frozen specification/policy differs')
    spec, policy = read('helpers/expected-sources.json'), read('helpers/transitive-source-replay-policy.json')
    targets, strict = spec['targets'], set(spec['targets'])
    require(len(targets) == len(strict) == 11 and manifest['strict_targets'] == targets, 'Wrong strict targets')
    run = read('run/ci-run.json')
    require(run['schema'] == 'base-conservation-ci-build/v1' and run['status'] == 'ci-strict-complete'
            and run['exit_code'] == 0 and run['fresh_strict_targets'] == 11 and run['source_replay_count'] == 14
            and run['source_commit'] == SOURCE_HEAD and run['implementation_digest'] == IMPLEMENTATION_DIGEST
            and run['run_id'] == run_id and run['run_attempt'] == run_attempt
            and run['workflow_commit'] == workflow_commit and run['targets'] == targets,
            'Driver did not finish the exact authenticated gate')
    require(finite_number(run['started_unix_time']) and finite_number(run['finished_unix_time'])
            and run['started_unix_time'] <= run['finished_unix_time'], 'Invalid driver time window')
    dag = read('run/full-source-dag-before.json')
    require(dag == read('run/full-source-dag-after.json') and dag['source_commit'] == SOURCE_HEAD
            and dag['compiler_sha256'] == BINARY_SHA
            and dag['schema'] == 'gexahedron.base-conservation-ci-source-dag/v1', 'Source DAG changed or has wrong epoch')
    dag_sha = files['run/full-source-dag-before.json']['sha256']
    require(dag_sha == files['run/full-source-dag-after.json']['sha256']
            == run['source_dag_before_sha256'] == manifest['source_dag_sha256'], 'Source-DAG fingerprints differ')
    require(read('run/ci-cache-pin.json') == {'schema': 'base-conservation-exact-source-cache/v1',
            'source_commit': SOURCE_HEAD, 'compiler_sha256': BINARY_SHA, 'source_dag_sha256': dag_sha},
            'Cache provenance does not bind this complete source epoch')
    modules = dag['modules']
    require(len(modules) == EXPECTED_COUNTS['closure'], 'Incomplete source closure')
    order = topological(modules)
    reached, pending = set(), list(targets)
    while pending:
        name = pending.pop()
        if name in modules and name not in reached:
            reached.add(name)
            pending.extend(modules[name]['imports'])
    require(reached == set(modules), 'Source inventory is not the exact target closure')
    affected = set()
    require(set(policy['seeds']) <= set(modules), 'Missing recursive replay seed')
    for name in order:
        if name in policy['seeds'] or any(d in affected for d in modules[name]['imports']):
            affected.add(name)
    forced = strict | affected
    require(len(affected) == 14 and len(forced) == 21
            and sorted(affected) == manifest['source_replay_modules'] == run['affected14']
            and sorted(forced) == manifest['forced_fresh_modules'] == run['forced_fresh'], 'Wrong forced replay scope')
    roots = {v['root'] for v in modules.values()}
    require(set(dag['package_configuration']) == roots and dag['package_configuration'][REPO] == {},
            'Package configuration coverage differs')
    configs = {**dag['root_configuration']}
    for values in dag['package_configuration'].values():
        configs.update(values)
    require(set(configs) == set(manifest['configuration_files']), 'Missing exact configuration files')
    for path, digest in configs.items():
        require(files[manifest['configuration_files'][path]]['sha256'] == digest, 'Configuration bytes differ')
    require(dag['root_configuration'] == {REPO + '/' + p: spec['files'][p]
            for p in ('lean-toolchain', 'lake-manifest.json', 'lakefile.toml')}, 'Frozen root configuration differs')
    lake_manifest = read(manifest['configuration_files'][REPO + '/lake-manifest.json'])
    packages = {p['name']: p for p in lake_manifest['packages']}
    require(len(packages) == 10 and roots <= {REPO, *(REPO + '/.lake/packages/' + n for n in packages)},
            'Unpinned package roots')
    inventory_doc = read('complete-artifact-inventory.json')
    inventory = inventory_doc['modules']
    require(inventory_doc['schema'] == 'gexahedron.base-conservation-complete-artifact-inventory/v1'
            and inventory_doc['source_dag_sha256'] == dag_sha and inventory_doc['dependency_order'] == order
            and set(inventory) == set(modules), 'Incomplete dependency-ordered artifact inventory')
    project = {n for n, node in modules.items() if node['root'] == REPO}
    require(len(project) == EXPECTED_COUNTS['project'] and forced <= project, 'Wrong project receipt coverage')
    prepare = read('run/ci-prepare.json')
    require(prepare['proof_source_commit'] == SOURCE_HEAD and prepare['workflow_commit'] == workflow_commit
            and prepare['workflow_sha'] == workflow_commit and prepare['files'] == spec['files']
            and prepare['compiler_sha256'] == BINARY_SHA and prepare['toolchain_archive_sha256'] == ARCHIVE_SHA,
            'Verified compiler preparation differs')
    bootstrap = read('bootstrap/provenance.json')
    external = read('bootstrap/external-artifacts.json')
    require(bootstrap['status'] == 'ready' and bootstrap['all_six_external_parts'] is True
            and bootstrap['external_proof_build_fallback'] is False
            and bootstrap['sources_and_configurations_unchanged'] is True
            and bootstrap['compiler']['lean_sha256'] == BINARY_SHA
            and bootstrap['repository']['head'] == SOURCE_HEAD
            and bootstrap['ci']['GITHUB_RUN_ID'] == run_id and bootstrap['ci']['GITHUB_RUN_ATTEMPT'] == run_attempt
            and bootstrap['ci']['GITHUB_SHA'] == workflow_commit
            and bootstrap['external_artifact_inventory_sha256'] == files['bootstrap/external-artifacts.json']['sha256']
            and set(external) == set(modules) - project
            and len(external) == bootstrap['external_module_count'] == EXPECTED_COUNTS['external'],
            'Pinned external provenance is incomplete')
    require(set(bootstrap['packages']) == set(packages), 'Missing exact package Git identities')
    for name, entry in packages.items():
        actual_package = bootstrap['packages'][name]
        require(actual_package['revision'] == actual_package['head'] == entry['rev']
                and actual_package['url'] == entry['url'], 'External package identity differs: ' + name)
    snapshot = read('bootstrap/source-config-before.json')
    require(snapshot == read('bootstrap/source-config-after.json'), 'Bootstrap sources/configurations changed')
    require(bootstrap['builder_sha256'] == snapshot[BASE + '/build/lean_build.py']
            == files['helpers/lean_build.py']['sha256'], 'Actual builder is not the packaged builder')
    for path, digest in configs.items():
        require(snapshot[path] == digest, 'Bootstrap configuration differs')
    certificates = replay_certificates(dag, order, affected)
    replay_rows, memory_retries = [], []
    for name in order:
        node, row = modules[name], inventory[name]
        require(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*', name)
                and node['source'] == node['source_realpath'] == node['root'] + '/' + name.replace('.', '/') + '.lean'
                and node['output'] == node['root'] + '/.lake/build/lib/lean/' + name.replace('.', '/') + '.olean'
                and node['package_options'] == package_options(name, node['root'])
                and snapshot[node['source']] == node['source_sha256'], 'Unresolved or changed module source: ' + name)
        require(set(row['artifacts']) == set(PARTS), 'Missing output part: ' + name)
        paths = artifact_paths(node['output'])
        for part, value in row['artifacts'].items():
            require(value['path'] == paths[part] and re.fullmatch(r'[0-9a-f]{64}', value['sha256'])
                    and type(value['bytes']) is int and value['bytes'] >= 0, 'Invalid artifact inventory: ' + name)
            if name in forced:
                copied = files[value['member']]
                require(copied == {'bytes': value['bytes'], 'sha256': value['sha256']}, 'Actual forced output differs')
            else:
                require('member' not in value, 'Unexpected inherited binary payload')
        if name in project:
            require(row['kind'] == 'direct-ci-compiler', 'Wrong project provenance kind')
            q = read(row['receipt'])
            require(files[row['receipt']]['sha256'] == row['receipt_sha256']
                    and files[row['log']]['sha256'] == q['log_sha256'], 'Raw receipt/log fingerprint differs')
            retry = check_receipt(name, q, dag, inventory, strict, forced, certificates, run, identity)
            if retry is not None:
                memory_retries.append(retry)
            if name in affected:
                replay_rows.append({'module': name, 'receipt': BASE + '/build/receipts/' + name + '.json',
                                    'receipt_sha256': row['receipt_sha256'], 'certificate': certificates[name]})
        else:
            require(row['kind'] == 'pinned-external-cache' and external[name]['source_sha256'] == node['source_sha256']
                    and external[name]['artifacts'] == row['artifacts'], 'External cache artifact inventory differs')
    replay = read('run/ci-source-replay.json')
    require(replay['schema'] == 'recursive-source-dag-sha256-v1' and replay['policy_sha256'] == POLICY_SHA
            and replay['affected_count'] == 14 and len(replay['validated']) == 14
            and {r['module'] for r in replay['validated']} == affected
            and {r['module']: r for r in replay['validated']} == {r['module']: r for r in replay_rows},
            'Actual recursive replay collector differs')
    require(set(manifest['source_files']) == forced, 'Missing actual forced source payloads')
    for name in forced:
        require(files[manifest['source_files'][name]]['sha256'] == modules[name]['source_sha256'], 'Forced source differs')
    for path, digest in spec['files'].items():
        if path.endswith('.lean'):
            name = path[:-5].replace('/', '.')
            require(modules[name]['source_sha256'] == digest, 'Frozen owned source differs')
    audit_log = member(root, inventory[targets[-1]]['log']).read_text()
    require(files[manifest['source_files'][targets[-1]]]['sha256'] == AUDIT_SHA, 'Frozen exhaustive audit source differs')
    audit_source = member(root, manifest['source_files'][targets[-1]]).read_text()
    audit, required = audit_summary(audit_log, audit_source, targets)
    require(audit == read('run/ci-audit.json') and audit['SUMMARY'][0] == run['audit_summary'],
            'Actual audit output differs from collector/driver summary')
    return {'verification_status': 'candidate-pass', 'accepted': False, 'run_id': run_id,
            'run_attempt': run_attempt, 'workflow_commit': workflow_commit,
            'proof_source_commit': SOURCE_HEAD, 'source_dag_sha256': dag_sha,
            'implementation_digest': IMPLEMENTATION_DIGEST, 'counts': EXPECTED_COUNTS,
            'audit_summary': audit['SUMMARY'][0], 'required_public_kinds_checked_in_frozen_lean_audit': len(required),
            'memory_retries': memory_retries,
            'total_artifact_bytes': manifest['total_artifact_bytes']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--run-id', required=True)
    parser.add_argument('--run-attempt', required=True)
    parser.add_argument('--workflow-commit', required=True)
    args = parser.parse_args()
    print(json.dumps(verify(args.directory, args.run_id, args.run_attempt, args.workflow_commit), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
