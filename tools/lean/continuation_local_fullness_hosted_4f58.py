#!/usr/bin/env python3
"""Recover one pinned proof through authenticated cache and unchanged fresh gates.

The original native-cache helper is preserved byte-for-byte; only its explicit
proof and dependency-scope parameters are instantiated here. Exactly the eight
owned roots and one already-proved IVT prerequisite are freshly compiled. No
cold inherited project build or mathematical acceptance occurs in this driver.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import traceback
import zipfile

PROOF = '8aae6fe5829cafb925b5882268572ce5dbfa2054'
REPOSITORY = 'gexahedron/unit-vector-flows-lean'
ACTION = 'continuation-maps--breaking-local-fullness'
PREFIX = 'JainFirst.Unconditional.ContinuationLocalFullness.'
IVT = 'JainFirst.Analysis.NativeCurveLocalFullness'
MANIFEST = 'ci/lean/contributions/continuation-local-fullness-4f58.json'
HELPER = 'tools/lean/continuation_local_fullness_cache_4f58.py'
HELPER_SHA256 = '223c873c82978c5f4877b138aefe671a65dc428a51ee3c4448275fd7d87ad416'
WORKFLOW = '.github/workflows/continuation-local-fullness-check-4f58.yml'
CONTROLLER = 'tools/lean/continuation_local_fullness_hosted_4f58.py'
OWNED = sorted(PREFIX + name for name in (
    'FixedParameter', 'RealCoordinate', 'Curve', 'NativeTopology',
    'NativeRecovery', 'Recovery', 'Paper', 'Audit'))
HYDRATION_ROOTS = sorted([
    'JainFirst.Pairwise.NativeSelectedContinuationRegularityData',
    'JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit',
    'JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces',
    'JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper'])
COMPILER_SHA256 = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
ABI = '46bc52e7df9951794fac271d46a5013a'
DONOR = '8dff0128950400292d98f16e584be93e058ac31e'
DONOR_RUN = 48169698680
DONOR_ARTIFACT = 16223281123
ZIP_BYTES = 3599096777
ZIP_SHA256 = 'c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f'
ARCHIVE_BYTES = 3599096419
ARCHIVE_SHA256 = '3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051'
RUNTIME_BYTES = 607649028
RUNTIME_SHA256 = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
PINNED_SOURCES = {'JainFirst/Analysis/NativeCurveLocalFullness.lean': '69f227b948aadd07ebd51cea770978b9ea679ce1a2810be09bbe29b3e203b244', 'JainFirst/Unconditional/ContinuationLocalFullness/Audit.lean': 'a1787ddd16fe995083e83762814030a0dfece8e6c060cb8538bd0882a4cfb84f', 'JainFirst/Unconditional/ContinuationLocalFullness/Curve.lean': 'bf2ddb15f86b7ce9076c168bbd8697b2dee78618ce515cb21a6872bf69f26954', 'JainFirst/Unconditional/ContinuationLocalFullness/FixedParameter.lean': 'a7c6fd1ed4f4bbe94f51eb858fd4baa2a96dfcf7b5341eaf2b8980c42b818a82', 'JainFirst/Unconditional/ContinuationLocalFullness/NativeRecovery.lean': '965e2c5d8916abc39642cc69f4249c8b6b599e6cc7ad2f71b4d70fca98a3f443', 'JainFirst/Unconditional/ContinuationLocalFullness/NativeTopology.lean': 'e99baa5bd122d666538329ea2845158da98c1b8f29b09d2cab9507577fae0b6a', 'JainFirst/Unconditional/ContinuationLocalFullness/Paper.lean': '6655e5d4f1323b91497e3fa8c3e3f30e6473c4f861cd4ec10744c55b4a67a252', 'JainFirst/Unconditional/ContinuationLocalFullness/RealCoordinate.lean': '16e0785c8b4ecfd0d7a832becb377bb8430a4499ff333bc0ab6f3f30b7ba4a32', 'JainFirst/Unconditional/ContinuationLocalFullness/Recovery.lean': 'a29f45064aa48ebbe38f537e06f83571434b3404b91f3d80b4c5071dfdd83fa4', 'ci/lean/contributions/continuation-local-fullness-4f58.json': 'b4f110dae6391a856bf026dd4a6febc0244eb948536a36ac66cedb75548b1b40', 'lake-manifest.json': '540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10', 'lakefile.toml': '112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d', 'lean-toolchain': '582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a', 'tools/lean/ci.py': '8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be', 'tools/lean/lean_gate.py': '83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e'}

def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + '\n')


def get(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def modules(repo, ci):
    specification = json.loads((repo / MANIFEST).read_text())
    if (specification['action'] != ACTION or specification['audits'] != [PREFIX + 'Audit']
            or sorted(set(specification['roots'] + specification['audits'])) != OWNED):
        raise ValueError('Wrong original action or owned/audit manifest')
    plan = ci.plan(repo, contribution=repo / MANIFEST)
    if plan['source_commit'] != PROOF or plan['roots'] != OWNED or plan['whole_project']:
        raise ValueError('Fresh plan differs from pinned owned roots')
    return plan



def captured(command, repo, env, log, command_record=None):
    """Keep the complete unchanged checker output without flooding job console."""
    log.parent.mkdir(parents=True, exist_ok=True)
    started = time.time()
    print('RUN ' + ' '.join(map(str, command)), flush=True)
    with log.open('w') as stream:
        code = subprocess.run(command, cwd=repo, env=env, stdout=stream,
                              stderr=subprocess.STDOUT).returncode
    if command_record is not None:
        write(command_record, {'command': list(map(str, command)), 'cwd': str(repo),
              'started_unix': started, 'finished_unix': time.time(),
              'exit_code': code, 'log': str(log), 'log_sha256': sha(log)})
    print('EXIT ' + str(code) + ' LOG ' + str(log), flush=True)
    return code


def controls(repo, out, ci, cache, controller_repo, source_mode=False):
    if sha(controller_repo / HELPER) != HELPER_SHA256:
        raise ValueError('Reviewed native-cache helper changed')
    cache.PROOF = PROOF
    cache.OWNED_PREFIX = (PREFIX, IVT)
    cache.ROOTS = HYDRATION_ROOTS
    cache.source_pin(repo)
    for path, digest in PINNED_SOURCES.items():
        if sha(repo / path) != digest:
            raise ValueError('Pinned source/configuration/common controller changed: ' + path)
    # Independently derive the four project dependency roots from all nine fresh
    # source files; the IVT source imports external mathlib only.
    project = set()
    fresh = set(OWNED + [IVT])
    pattern = re.compile(r'^(?:(?:public|private)\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)', re.M)
    for module in fresh:
        for imported in pattern.findall(ci.module_source(repo, module).read_text()):
            if imported.startswith('JainFirst.') and imported not in fresh:
                project.add(imported)
    if sorted(project) != HYDRATION_ROOTS:
        raise ValueError('Fresh-source import frontier differs from reviewed hydration scope')
    controller_commit = get(['git', 'rev-parse', 'HEAD'], controller_repo)
    control_files = {p: sha(controller_repo / p) for p in (CONTROLLER, WORKFLOW, HELPER)}
    for path, digest in control_files.items():
        if hashlib.sha256(subprocess.check_output(
                ['git', 'show', controller_commit + ':' + path], cwd=controller_repo)).hexdigest() != digest:
            raise ValueError('Controller worktree differs from workflow commit: ' + path)
    if os.environ.get('GITHUB_ACTIONS') == 'true':
        if (os.environ.get('GITHUB_REPOSITORY') != REPOSITORY
                or os.environ.get('GITHUB_SHA') != controller_commit
                or os.environ.get('GITHUB_EVENT_NAME') != 'push'):
            raise ValueError('Unexpected controller producer')
    if not source_mode:
        identity = ci.identity(repo)
        if identity['compiler_sha256'] != COMPILER_SHA256 or ci.abi_key(identity) != ABI:
            raise ValueError('Official compiler/configuration ABI changed')
        archive = json.loads((out / 'runtime-archive.json').read_text())
        if archive != {'bytes': RUNTIME_BYTES, 'sha256': RUNTIME_SHA256, 'verified': True}:
            raise ValueError('Pinned complete runtime archive was not authenticated')
    elif sha(Path(os.environ['JAIN_REAL_LEAN'])) != COMPILER_SHA256:
        raise ValueError('Native source-graph compiler changed')
    write(out / 'runner-provenance.json', {
        'acceptance': 'none', 'action': ACTION, 'proof_commit': PROOF,
        'controller_commit': controller_commit, 'controller_files': control_files,
        'common_helpers': {p: sha(repo / p) for p in (*ci.CONFIGS, 'tools/lean/ci.py', 'tools/lean/lean_gate.py')},
        'pinned_sources': PINNED_SOURCES,
        'workflow': {key: os.environ.get(key) for key in ('GITHUB_REPOSITORY',
            'GITHUB_SHA', 'GITHUB_WORKFLOW_SHA', 'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT', 'GITHUB_EVENT_NAME')},
        'owned_roots': OWNED, 'audit_roots': [PREFIX + 'Audit'], 'fresh_prerequisite': IVT,
        'hydration_roots': HYDRATION_ROOTS, 'memory_mib': 12000, 'jobs': 1,
        'cold_inherited_project_compilation_permitted': False})


def fetch(repo, state, out, ci):
    api_root = 'repos/' + REPOSITORY
    def api(endpoint, name):
        result = json.loads(get(['gh', 'api', '--method', 'GET', api_root + '/' + endpoint], repo))
        write(out / name, result)
        return result
    run = api(f'actions/runs/{DONOR_RUN}/attempts/1', 'producer-run.json')
    expected_run = {'id': DONOR_RUN, 'run_attempt': 1, 'event': 'push', 'status': 'completed',
                    'conclusion': 'success', 'head_sha': DONOR, 'head_branch': 'main',
                    'path': '.github/workflows/lean-ci.yml'}
    if any(run.get(k) != v for k, v in expected_run.items()) or any(
            run.get(k, {}).get('full_name') != REPOSITORY for k in ('repository', 'head_repository')):
        raise ValueError('Pinned successful donor run differs')
    artifact = api(f'actions/artifacts/{DONOR_ARTIFACT}', 'producer-artifact.json')
    expected_artifact = {'id': DONOR_ARTIFACT, 'name': 'lean-checkpoint-1', 'expired': False,
                         'size_in_bytes': ZIP_BYTES, 'digest': 'sha256:' + ZIP_SHA256}
    if any(artifact.get(k) != v for k, v in expected_artifact.items()) or any(
            artifact.get('workflow_run', {}).get(k) != v for k, v in
            {'id': DONOR_RUN, 'head_sha': DONOR, 'head_branch': 'main'}.items()):
        raise ValueError('Pinned donor artifact differs')
    with tempfile.TemporaryDirectory(prefix='full-checkpoint-4f58-', dir=state) as directory:
        outer, inner = Path(directory) / 'artifact.zip', Path(directory) / 'checkpoint.tar.gz'
        with outer.open('xb') as stream:
            subprocess.run(['gh', 'api', '--method', 'GET',
                            api_root + f'/actions/artifacts/{DONOR_ARTIFACT}/zip'],
                           cwd=repo, stdout=stream, check=True)
        if outer.stat().st_size != ZIP_BYTES or sha(outer) != ZIP_SHA256:
            raise ValueError('Outer checkpoint archive checksum/size differs')
        with zipfile.ZipFile(outer) as archive:
            entries = archive.infolist()
            if (len(entries) != 2 or {e.filename for e in entries} !=
                    {'checkpoint.tar.gz', 'checkpoint.sha256'} or any(
                    e.is_dir() or stat.S_IFMT(e.external_attr >> 16) not in (0, stat.S_IFREG)
                    or e.flag_bits & 1 for e in entries)):
                raise ValueError('Unexpected checkpoint ZIP inventory')
            if (archive.getinfo('checkpoint.tar.gz').file_size != ARCHIVE_BYTES
                    or archive.getinfo('checkpoint.sha256').file_size > 256):
                raise ValueError('Unexpected checkpoint member size')
            if archive.read('checkpoint.sha256').decode('ascii').split() != [ARCHIVE_SHA256, 'checkpoint.tar.gz']:
                raise ValueError('Authenticated checkpoint sidecar differs from pinned inner SHA')
            with archive.open('checkpoint.tar.gz') as source, inner.open('xb') as target:
                shutil.copyfileobj(source, target, length=1024 * 1024)
        outer.unlink()
        if inner.stat().st_size != ARCHIVE_BYTES or sha(inner) != ARCHIVE_SHA256:
            raise ValueError('Inner checkpoint checksum/size differs')
        with tarfile.open(inner, 'r|gz') as archive:
            first = archive.next()
            if first is None or first.name != 'checkpoint.json' or not first.isfile() or first.size > 64 * 1024**2:
                raise ValueError('Unexpected bounded checkpoint marker')
            raw_marker = archive.extractfile(first).read()
        marker = json.loads(raw_marker)
        expected_producer = {'GITHUB_REPOSITORY': REPOSITORY, 'GITHUB_RUN_ID': str(DONOR_RUN),
            'GITHUB_RUN_ATTEMPT': '1', 'GITHUB_EVENT_NAME': 'push', 'GITHUB_SHA': DONOR,
            'GITHUB_WORKFLOW_SHA': DONOR}
        if (marker.get('schema') != ci.SCHEMA or marker.get('source_commit') != DONOR
                or marker.get('producer') != expected_producer
                or marker.get('acceptance') != 'cache-and-progress-only'
                or marker.get('identity') != ci.identity(repo) or ci.abi_key(marker['identity']) != ABI
                or len(marker.get('files_sha256', {})) != 101476):
            raise ValueError('Pinned checkpoint marker provenance differs')
        (out / 'checkpoint.json').write_bytes(raw_marker)
        command = [sys.executable, str(repo / 'tools/lean/ci.py'), '--repo', str(repo),
                   '--state', str(state), 'restore', str(inner), '--sha256', ARCHIVE_SHA256]
        code = captured(command, repo, os.environ.copy(), out / 'restore.log', out / 'restore-command.json')
        if code:
            raise ValueError('Unchanged common checkpoint restore failed')
    write(out / 'restore-receipt.json', {'status': 'restored', 'acceptance': 'cache-only',
        'donor_source': DONOR, 'donor_run': DONOR_RUN, 'artifact': DONOR_ARTIFACT,
        'outer_sha256': ZIP_SHA256, 'inner_sha256': ARCHIVE_SHA256,
        'checkpoint_sha256': sha(out / 'checkpoint.json'),
        'restore_log_sha256': sha(out / 'restore.log'),
        'restore_command_sha256': sha(out / 'restore-command.json')})


def runtime_snapshot(repo, ci):
    root = Path(get(['lean', '--print-prefix'], repo)).resolve()
    return {'root': str(root), 'compiler_sha256': sha(root / 'bin/lean'),
            'files': {p.relative_to(root).as_posix(): sha(p) for p in sorted(root.rglob('*')) if p.is_file()}}


def no_owned_cache(repo, allow_ivt=False):
    built = repo / '.lake/build/lib/lean'
    for module in OWNED + ([] if allow_ivt else [IVT]):
        stem = built / Path(*module.split('.'))
        if any(stem.parent.glob(stem.name + '.*')):
            raise ValueError('Fresh output entered inherited namespace: ' + module)


def source_graph(repo, out, ci, cache):
    cache.source_graph(repo, out, ci)
    compiler = os.environ['JAIN_REAL_LEAN']
    fresh_inputs = {}
    for module in OWNED + [IVT]:
        source = ci.module_source(repo, module)
        paths = {}
        for value in get([compiler, '--src-deps', str(source)], repo).splitlines():
            path = Path(value)
            if not path.is_absolute():
                path = repo / path
            path = path.resolve(strict=True)
            paths[str(path)] = sha(path)
        fresh_inputs[module] = {'source_sha256': sha(source), 'source_inputs': paths}
    write(out / 'fresh-source-inputs.json', fresh_inputs)


def validate_fresh_run(run, plan, ci, parts):
    result = json.loads((run / 'strict-results.json').read_text())
    inherited = json.loads((run / 'strict-inherited.json').read_text())
    records = result['records']
    if (len(records) != len(plan['roots']) or sorted(r['module'] for r in records) != plan['roots']
            or result['audits'] != plan['audits'] or inherited['owned_roots'] != plan['roots']
            or inherited['inputs_stable'] is not True):
        raise ValueError('Fresh root scope or borrowed-input stability differs')
    for row in records:
        module = row['module']
        if (row['status'] != 'passed' or row['exit_code'] != 0 or row['inputs_stable'] is not True
                or row['source_sha256'] != plan['source_sha256'][module]
                or row['compiler_sha256'] != COMPILER_SHA256
                or '-DwarningAsError=true' not in row['compiler_command']
                or '-M12000' not in row['compiler_command']):
            raise ValueError('Unsuccessful or changed fresh root: ' + module)
        relative = 'strict/' + module.replace('.', '/')
        if set(row['outputs_sha256']) != {relative + suffix for suffix in parts}:
            raise ValueError('Fresh root does not retain exactly six facets: ' + module)
        if any(sha(run / p) != h for p, h in row['outputs_sha256'].items()):
            raise ValueError('Fresh output hash changed: ' + module)
        if sha(run / 'logs' / (module + '.log')) != row['log_sha256']:
            raise ValueError('Fresh compiler log changed: ' + module)
    return records


def check(repo, state, out, ci, cache):
    plan = modules(repo, ci)
    run = state / 'runs' / ('continuation-local-fullness-4f58-' + PROOF)
    ivt_run = state / 'runs' / ('continuation-local-fullness-ivt-4f58-' + PROOF)
    for path in (run, ivt_run):
        path.mkdir(parents=True, exist_ok=False)
    write(run / 'plan.json', plan)
    ivt_plan = ci.plan(repo, roots=[IVT])
    write(ivt_run / 'plan.json', ivt_plan)
    identity = ci.identity(repo)
    runtime_before = runtime_snapshot(repo, ci)
    write(out / 'runtime-before.json', runtime_before)
    summary = {'schema': ci.SCHEMA, 'identity': identity, 'plan': plan,
        'started_unix': time.time(), 'status': 'running', 'acceptance': 'none'}
    write(run / 'summary.json', summary)
    write(out / 'active-run.json', {'run': str(run), 'ivt_run': str(ivt_run), 'proof_commit': PROOF})
    code = 1
    try:
        env = cache.common_environment(repo, state, ci)
        env['JAIN_LEAN_MEMORY_MIB'] = '12000'
        no_owned_cache(repo)
        command = ['lake', 'env', sys.executable, str(Path(__file__).resolve()),
                   '--repo', str(repo), '--output', str(out), '_sources']
        code = captured(command, repo, env, out / 'native-source-graph.log', out / 'native-source-command.json')
        if code:
            raise ValueError('Native inherited/fresh source qualification failed')
        graph = json.loads((out / 'source-graph.json').read_text())['modules']
        if len(graph) != 3029 or any(m in OWNED or m == IVT for m in graph):
            raise ValueError('Native dependency cohort differs from reviewed3029-module closure')
        source_before = {str(repo / row['source']): row['source_sha256'] for row in graph.values()}
        for row in graph.values():
            source_before.update(row['source_inputs'])
        for row in json.loads((out / 'fresh-source-inputs.json').read_text()).values():
            source_before.update(row['source_inputs'])
        source_before.update({str(repo / p): h for p, h in PINNED_SOURCES.items()})
        command = ['lake', '--no-build', '--rehash', '--no-ansi', '--wfail', 'build',
                   *['+' + m + ':olean' for m in HYDRATION_ROOTS]]
        code = captured(command, repo, env, out / 'native-hydration.log', out / 'native-hydration.json')
        if code != 0:
            raise ValueError('Incomplete native cache hydration: no cold inherited build permitted')
        no_owned_cache(repo)
        for module, row in graph.items():
            stem = repo / '.lake/build/lib/lean' / Path(*module.split('.'))
            if sha(repo / row['source']) != row['source_sha256'] or not all(
                    Path(str(stem) + suffix).is_file() for suffix in cache.PARTS):
                raise ValueError('Changed source or incomplete qualified native facets: ' + module)
        write(out / 'inherited-coverage.json', {'qualified_modules': len(graph),
            'all_six_companions_present': True, 'fresh_modules_present': False,
            'qualification': 'locked native source graph and Lake no-build rehash', 'acceptance': 'none'})
        # The already-proved direct IVT prerequisite receives its own unchanged
        # common fresh run; it is never accepted from an inherited binary.
        for current_run, current_plan in ((ivt_run, ivt_plan), (run, plan)):
            command = ['lake', 'env', sys.executable, str(repo / 'tools/lean/ci.py'),
                '--repo', str(repo), '--state', str(state), '_strict',
                '--plan', str(current_run / 'plan.json'), '--run', str(current_run), '--memory-mib', '12000']
            code = captured(command, repo, env, current_run / 'logs/fresh-driver.log', current_run / 'invocation.json')
            if code:
                raise ValueError('Fresh compiler gate failed: ' + str(current_run))
            records = validate_fresh_run(current_run, current_plan, ci, cache.PARTS)
            ci.check_sources(repo, current_plan)
            if current_run == ivt_run:
                # Explicitly adapt only the six freshly checked prerequisite
                # facets into this isolated checkout's inherited namespace.
                attached = {}
                for relative, digest in records[0]['outputs_sha256'].items():
                    source = ivt_run / relative
                    target = repo / '.lake/build/lib/lean' / relative.removeprefix('strict/')
                    if target.exists() or target.is_symlink():
                        raise ValueError('Refusing to overwrite an IVT inherited facet')
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(source, target)
                    if sha(target) != digest:
                        raise ValueError('Fresh IVT adaptation changed bytes')
                    attached[str(target)] = {'source': str(source), 'sha256': digest}
                write(out / 'fresh-ivt-adapter.json', {'module': IVT,
                    'source_sha256': PINNED_SOURCES['JainFirst/Analysis/NativeCurveLocalFullness.lean'],
                    'facets': attached, 'acceptance': 'fresh prerequisite only; owned run remains required'})
                no_owned_cache(repo, allow_ivt=True)
        borrowed = json.loads((run / 'strict-inherited.json').read_text())['borrowed']
        adapted = json.loads((out / 'fresh-ivt-adapter.json').read_text())['facets']
        for target, row in adapted.items():
            if not any(item['source'] == target and item['sha256'] == row['sha256'] for item in borrowed.values()):
                raise ValueError('Owned fresh run did not borrow the exact fresh IVT facet')
        runtime_after = runtime_snapshot(repo, ci)
        write(out / 'runtime-after.json', runtime_after)
        source_after = {p: sha(p) for p in source_before}
        stable = runtime_after == runtime_before and source_after == source_before and ci.identity(repo) == identity
        write(out / 'full-input-boundary.json', {'stable': stable, 'source_before': source_before,
            'source_after': source_after, 'runtime_before_sha256': sha(out / 'runtime-before.json'),
            'runtime_after_sha256': sha(out / 'runtime-after.json'),
            'proof_commit': PROOF, 'compiler_sha256': COMPILER_SHA256})
        if not stable:
            raise ValueError('Complete runtime/source/configuration boundary changed')
        cache.source_pin(repo)
        summary['status'] = 'strict-roots-passed-review-required'
        code = 0
        return code
    finally:
        if summary['status'] == 'running':
            summary['status'] = 'interrupted-or-invalidated'
            if code == 0:
                code = 1
        summary.update(finished_unix=time.time(), elapsed_seconds=time.time() - summary['started_unix'], exit_code=code)
        write(run / 'summary.json', summary)

def pack(repo, state, out, ci, controller_repo):
    plan = modules(repo, ci)
    run = state / 'runs' / ('continuation-local-fullness-4f58-' + PROOF)
    files = {}
    ivt_run = state / 'runs' / ('continuation-local-fullness-ivt-4f58-' + PROOF)
    for prefix, current_run, roots in [('run', run, OWNED), ('direct-ivt', ivt_run, [IVT])]:
        stems = [Path(*module.split('.')) for module in roots]
        if not current_run.is_dir():
            continue
        for path in sorted(current_run.rglob('*')):
            if not path.is_file():
                continue
            relative = path.relative_to(current_run)
            if relative.parts[0] == 'strict':
                suffix = path.relative_to(current_run / 'strict')
                if not any(suffix.parent == stem.parent and suffix.name.startswith(stem.name + '.') for stem in stems):
                    continue
            elif relative.parts[0] != 'logs' and not (len(relative.parts) == 1 and path.suffix == '.json'):
                raise ValueError('Unexpected scoped evidence file: ' + str(relative))
            if path.is_symlink():
                raise ValueError('Scoped raw evidence may not contain symlinks')
            files[prefix + '/' + relative.as_posix()] = path
    for path in sorted(out.iterdir()):
        if path.is_file() and path.suffix in ('.json', '.log'):
            files['control/' + path.name] = path
    for module in OWNED + [IVT]:
        path = ci.module_source(repo, module)
        files['source/' + path.relative_to(repo).as_posix()] = path
    for name in (*ci.CONFIGS, 'tools/lean/ci.py', 'tools/lean/lean_gate.py', MANIFEST):
        files['source/' + name] = repo / name
    controller_commit = get(['git', 'rev-parse', 'HEAD'], controller_repo)
    for name in (CONTROLLER, WORKFLOW, HELPER):
        files['controller/' + name] = controller_repo / name
    for name, path in files.items():
        if name.startswith(('source/', 'controller/')):
            prefix, relative = name.split('/', 1)
            cwd, commit = (repo, PROOF) if prefix == 'source' else (controller_repo, controller_commit)
            committed = subprocess.check_output(['git', 'show', commit + ':' + relative], cwd=cwd)
            if hashlib.sha256(committed).hexdigest() != sha(path):
                raise ValueError('Exported source/control differs from pinned Git commit: ' + name)
    inventory = {name: {'sha256': sha(path), 'bytes': path.stat().st_size}
        for name, path in files.items()}
    uncompressed = sum(row['bytes'] for row in inventory.values())
    if uncompressed > 384 * 1024**2:
        raise ValueError('Owned raw evidence exceeds transport budget')
    manifest = {'schema': 'continuation-local-fullness-scoped-raw-evidence-4f58/v1',
        'action': ACTION, 'proof_commit': PROOF, 'controller_commit': controller_commit,
        'owned_roots': OWNED, 'audit_roots': plan['audits'], 'fresh_prerequisite': IVT,
        'expected_owned_facets': 48, 'expected_prerequisite_facets': 6, 'files': inventory,
        'uncompressed_bytes': uncompressed, 'borrowed_dependency_files_included': False,
        'strict_results_present': (run / 'strict-results.json').is_file(),
        'borrowed_inventory_present': (run / 'strict-inherited.json').is_file(),
        'acceptance': 'raw-compiler-evidence-only-independent-axiom-and-original-contract-review-required'}
    packet = out / 'packet'
    packet.mkdir(exist_ok=True)
    write(packet / 'manifest.json', manifest)
    archive = packet / 'evidence.tar.gz'
    if archive.exists():
        raise ValueError('Refusing to overwrite an existing raw evidence archive')
    with tarfile.open(archive, 'w:gz', compresslevel=6) as tar:
        tar.add(packet / 'manifest.json', arcname='manifest.json', recursive=False)
        for name, path in files.items():
            tar.add(path, arcname=name, recursive=False)
            if sha(path) != inventory[name]['sha256']:
                raise ValueError('Evidence changed during serialization: ' + name)
    if archive.stat().st_size > 240 * 1024**2:
        raise ValueError('Owned raw evidence exceeds bounded artifact transport')
    (packet / 'evidence.sha256').write_text(sha(archive) + '  evidence.tar.gz\n')
    print(json.dumps({'archive': str(archive), 'sha256': sha(archive),
        'bytes': archive.stat().st_size, 'files': len(files), 'acceptance': 'none'}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('command', choices=['fetch', 'check', '_sources', 'pack'])
    args = parser.parse_args()
    repo, out = args.repo.resolve(), args.output.resolve()
    controller_repo = Path(__file__).resolve().parents[2]
    state = repo / '.lean-ci'
    state.mkdir(exist_ok=True); out.mkdir(parents=True, exist_ok=True)
    ci = load_module('common_ci', repo / 'tools/lean/ci.py')
    cache = load_module('reviewed_cache', controller_repo / HELPER)
    try:
        controls(repo, out, ci, cache, controller_repo, source_mode=args.command == '_sources')
        if args.command == 'fetch':
            fetch(repo, state, out, ci)
        elif args.command == '_sources':
            source_graph(repo, out, ci, cache)
        elif args.command == 'check':
            return check(repo, state, out, ci, cache)
        else:
            pack(repo, state, out, ci, controller_repo)
        return 0
    except Exception:
        (out / ('control-error-' + args.command + '.log')).write_text(traceback.format_exc())
        raise


if __name__ == '__main__':
    sys.exit(main())
