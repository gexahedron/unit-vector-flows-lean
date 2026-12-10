#!/usr/bin/env python3
"""Run the unchanged common strict engine on an authenticated symlink namespace.

Only dependency staging differs from ci.strict_check: no cross-filesystem
hard-link fallback copies large immutable inputs into tmpfs. The same owned
roots are all fresh; the common engine, proof flags, receipts, complete audit,
and before/after input-integrity gates are retained. This is not acceptance.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import signal
import subprocess
import sys
import time

ROOT = Path('/tmp/jain-0d075')
FEASIBILITY = ROOT / 'local-cohort-feasibility'
PINS = {
    'namespace-recovered-summary.json': '8bfa1a64ff8bc5729fa4e4e45ba6827e23bfe0d25e0f10e2916c5d88985acef3',
    'namespace-recovered-manifest.json': '47034dd203568d805c953862f8bac92e12332c181f6e14b35cf17e9f978ac9f1',
    'source-abi-assessment.json': '49ce7369fa0f22530f40a94e9460110ff5b4ac913924acdf2c005fd4832f7155',
    'toolchain-recheck.json': 'd644b20fa9cf41426a0d6b2432a084701331caf1fa7fc10a53aed2eb3142a899',
}
COMMON_SHA = '8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be'
GATE_SHA = '83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e'


def digest(p):
    h = hashlib.sha256()
    with Path(p).open('rb') as f:
        for b in iter(lambda: f.read(1024 * 1024), b''):
            h.update(b)
    return h.hexdigest()


def write_json(p, v):
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_suffix(p.suffix + '.tmp')
    tmp.write_text(json.dumps(v, indent=2, sort_keys=True) + '\n')
    tmp.replace(p)


def load_pinned(name):
    p = FEASIBILITY / name
    if digest(p) != PINS[name]:
        raise ValueError('Qualification changed: ' + name)
    return json.loads(p.read_text())


def signature(p):
    s = p.stat()
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)


def verify_inputs(repo, run, phase):
    """Rehash the qualified inputs in a separate process, outside Lean's heap."""
    started = time.time()
    summary = load_pinned('namespace-recovered-summary.json')
    manifest = load_pinned('namespace-recovered-manifest.json')
    qualification = load_pinned('source-abi-assessment.json')
    runtime = load_pinned('toolchain-recheck.json')
    if qualification['errors'] or qualification['missing_original_inputs'] or \
            qualification['missing_paths'] or qualification['unstable_paths'] or \
            qualification['remaining_physical_parts']:
        raise ValueError('Incomplete qualification')
    if len(manifest['links']) != 64476 or len(qualification['original_receipts']) != 2456:
        raise ValueError('Unexpected qualified scope')
    cache, observed, count_bytes = {}, {}, 0

    def check(p, expected, size=None):
        nonlocal count_bytes
        p = Path(p)
        before = signature(p)
        if size is not None and before[2] != size:
            raise ValueError('Size changed: ' + str(p))
        if before not in cache:
            cache[before] = digest(p)
            count_bytes += before[2]
        if signature(p) != before or cache[before] != expected:
            raise ValueError('Input changed: ' + str(p))
        observed[str(p)] = list(before)

    for path, row in qualification['verified_file_metadata'].items():
        check(path, row['sha256'], row['bytes'])
    ns = Path(summary['namespace'])
    for relative, row in manifest['links'].items():
        parts = PurePosixPath(relative)
        if parts.is_absolute() or '..' in parts.parts or '\\' in relative:
            raise ValueError('Unsafe namespace path')
        p = ns / relative
        if not p.is_symlink() or os.readlink(p) != row['target']:
            raise ValueError('Namespace link changed: ' + relative)
        check(p, row['sha256'], row['bytes'])
    for relative, row in runtime['members'].items():
        p = Path(runtime['prefix']) / relative
        if 'target' in row:
            if not p.is_symlink() or os.readlink(p) != row['target']:
                raise ValueError('Runtime link changed: ' + relative)
        else:
            check(p, row['sha256'], row['bytes'])
    for rel, sha in summary['configs_sha256'].items():
        check(repo / rel, sha)
    for module, sha in summary['owned_source_sha256'].items():
        check(repo.joinpath(*module.split('.')).with_suffix('.lean'), sha)
    check(summary['compiler'], summary['compiler_sha256'])
    check(repo / 'tools/lean/lean_gate.py', GATE_SHA)
    result = {'phase': phase, 'status': 'exact-inputs-verified',
              'qualification_pins': PINS, 'paths_checked': len(observed),
              'unique_file_objects_hashed': len(cache), 'bytes_hashed': count_bytes,
              'elapsed_seconds': time.time() - started,
              'inputs_stable': True, 'compiler_invoked': False,
              'trimmed_toolchain_absent_auxiliary_files': runtime['errors'],
              'acceptance': 'Input integrity only; no proof acceptance.'}
    if phase == 'before':
        write_json(run / 'before-input-stat-signatures.json', observed)
    else:
        old = json.loads((run / 'before-input-stat-signatures.json').read_text())
        if old != observed:
            raise ValueError('Input identities or timestamps changed during the run')
        for p in (run / 'source/tools/lean/lean_gate.py', run / 'worker/lean'):
            if digest(p) != GATE_SHA:
                raise ValueError('Frozen worker gate changed: ' + str(p))
        result['frozen_worker_gate_sha256'] = GATE_SHA
    write_json(run / (phase + '-input-verification.json'), result)
    print(json.dumps({k: v for k, v in result.items() if k not in
                      ('qualification_pins', 'trimmed_toolchain_absent_auxiliary_files')}), flush=True)


def prepare_namespace(repo, run):
    summary = load_pinned('namespace-recovered-summary.json')
    manifest = load_pinned('namespace-recovered-manifest.json')
    owned = set(summary['owned_roots_excluded'])
    stems = [Path(*m.split('.')) for m in owned]
    fresh = run / 'strict'
    fresh.mkdir(parents=True, exist_ok=False)
    borrowed = {}
    for relative, row in manifest['links'].items():
        rel = Path(relative)
        if not (relative.startswith('JainFirst/') or relative.startswith('JainFirst.')):
            continue
        if any(rel.parent == stem.parent and rel.name.startswith(stem.name + '.') for stem in stems):
            raise ValueError('An owned output entered the inherited namespace')
        source = Path(summary['namespace']) / relative
        target = fresh / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(source)
        borrowed[str(target)] = {'source': str(source), 'target': row['target'],
                                 'sha256': row['sha256']}
    for stem in stems:
        if any((fresh / stem.parent).glob(stem.name + '.*')):
            raise ValueError('Cached owned output leaked into fresh namespace')
    write_json(run / 'strict-inherited.json', {
        'owned_roots': sorted(owned), 'borrowed': borrowed,
        'transport': 'symlinks to previously authenticated immutable inputs',
        'copied_artifact_bytes': 0, 'inputs_stable': None,
        'acceptance': 'dependency-progress-only'})


def available_mib():
    rows = dict(line.split(':', 1) for line in Path('/proc/meminfo').read_text().splitlines())
    return int(rows['MemAvailable'].split()[0]) // 1024


def run_engine(repo, run, memory, seconds):
    summary = load_pinned('namespace-recovered-summary.json')
    if not 512 <= memory <= 2400:
        raise ValueError('Use a conservative one-process memory cap')
    if not 1 <= seconds <= 600:
        raise ValueError('Use a positive engine timeout of at most 600 seconds')
    if available_mib() < memory + 512:
        raise RuntimeError('Insufficient available memory for the bounded diagnostic')
    common = repo / 'tools/lean/ci.py'
    if digest(common) != COMMON_SHA:
        raise ValueError('Common checker changed')
    spec = importlib.util.spec_from_file_location('unchanged_common_ci', common)
    ci = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ci)
    plan = ci.plan(repo, contribution=repo / 'ci/lean/contributions/relative-moving-sections-0d075.json')
    if set(plan['roots']) != set(summary['owned_roots_excluded']) or \
            plan['source_sha256'] != summary['owned_source_sha256']:
        raise ValueError('Owned scope or reviewed source changed')
    ci.write_json(run / 'plan.json', plan)
    for module in plan['roots']:
        src = ci.module_source(repo, module)
        dst = run / 'source' / src.relative_to(repo)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
    for relative in summary['configs_sha256']:
        dst = run / 'source' / relative
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(repo / relative, dst)
    shutil.copy2(Path(__file__), run / 'validate_local_recovered.py')
    gate = run / 'worker' / 'lean'
    gate.parent.mkdir(parents=True, exist_ok=True)
    if digest(repo / 'tools/lean/lean_gate.py') != GATE_SHA:
        raise ValueError('Worker gate source changed')
    shutil.copy2(repo / 'tools/lean/lean_gate.py', gate)
    gate_source = run / 'source/tools/lean/lean_gate.py'
    gate_source.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(repo / 'tools/lean/lean_gate.py', gate_source)
    if digest(gate) != GATE_SHA or digest(gate_source) != GATE_SHA:
        raise ValueError('Worker gate snapshot changed')
    gate.chmod(0o755)
    os.environ.update(summary['environment'])
    os.environ.update(LEAN=str(gate), JAIN_LEAN_SLOTS=str(ROOT / 'build/worker-slots'),
                      JAIN_LEAN_JOBS='1', JAIN_LEAN_MEMORY_MIB=str(memory))
    outcome = {'schema': 'jain-0d075-recovered-local-strict/v1',
               'source_commit': plan['source_commit'], 'started_unix': time.time(),
               'memory_mib': memory, 'engine_timeout_seconds': seconds,
               'common_helper_sha256': COMMON_SHA,
               'worker_gate_sha256': GATE_SHA,
               'engine': 'unchanged ci._strict_check_seeded',
               'outer_input_gate': 'pinned full before/after qualification and borrowed-link checks',
               'acceptance': 'Compiler results only; independent exhaustive audit and contract review required.',
               'status': 'running'}
    ci.write_json(run / 'strict-summary.json', outcome)

    def expired(signum, frame):
        raise TimeoutError('Bounded local engine time limit reached')

    signal.signal(signal.SIGALRM, expired)
    signal.signal(signal.SIGTERM, expired)
    signal.alarm(seconds)
    code = 1
    try:
        # Fresh namespace exists, all owned outputs are absent, and every
        # original source/import/ABI byte was checked in a separate process.
        code = ci._strict_check_seeded(repo, ROOT / 'build', run / 'plan.json', run, memory)
        outcome['status'] = 'strict-roots-passed-review-required' if code == 0 else 'failed'
        return code
    except BaseException as e:
        outcome['status'] = 'interrupted-or-invalidated'
        outcome['exception'] = type(e).__name__ + ': ' + str(e)
        raise
    finally:
        signal.alarm(0)
        outcome.update(exit_code=code, elapsed_seconds=time.time() - outcome['started_unix'])
        ci.write_json(run / 'strict-summary.json', outcome)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=ROOT / 'repo')
    parser.add_argument('--run', type=Path, required=True)
    parser.add_argument('--memory-mib', type=int, default=2200)
    parser.add_argument('--timeout-seconds', type=int, default=300)
    parser.add_argument('--phase', choices=('before', 'after', 'prepare', 'engine'))
    args = parser.parse_args()
    if not 1 <= args.timeout_seconds <= 600:
        parser.error('--timeout-seconds must be between 1 and 600')
    if args.phase in ('before', 'after'):
        verify_inputs(args.repo, args.run, args.phase)
        return 0
    if args.phase == 'prepare':
        prepare_namespace(args.repo, args.run)
        return 0
    if args.phase == 'engine':
        return run_engine(args.repo, args.run, args.memory_mib, args.timeout_seconds)
    args.run.mkdir(parents=True, exist_ok=False)
    base = [sys.executable, str(Path(__file__).resolve()), '--repo', str(args.repo),
            '--run', str(args.run), '--memory-mib', str(args.memory_mib),
            '--timeout-seconds', str(args.timeout_seconds)]
    subprocess.run(base + ['--phase', 'before'], check=True, timeout=180)
    subprocess.run(base + ['--phase', 'prepare'], check=True, timeout=60)
    code = 1
    try:
        code = subprocess.call(base + ['--phase', 'engine'])
    finally:
        stable, errors = False, []
        inherited_path = args.run / 'strict-inherited.json'
        inherited = json.loads(inherited_path.read_text())
        try:
            try:
                post = subprocess.run(base + ['--phase', 'after'], timeout=180)
                stable = post.returncode == 0
                if not stable:
                    errors.append('Full postcheck exited ' + str(post.returncode))
            except BaseException as e:
                errors.append('Full postcheck: ' + type(e).__name__ + ': ' + str(e))
            for target, row in inherited['borrowed'].items():
                try:
                    p = Path(target)
                    if not p.is_symlink() or os.readlink(p) != row['source'] or digest(p) != row['sha256']:
                        raise ValueError('Borrowed input changed: ' + target)
                except (OSError, ValueError) as e:
                    stable = False
                    errors.append(type(e).__name__ + ': ' + str(e))
        finally:
            # Delete only our unchanged staging links, never their targets or
            # unexpected replacement files. Keep every fresh owned output.
            for target, row in inherited['borrowed'].items():
                try:
                    p = Path(target)
                    if p.is_symlink() and os.readlink(p) == row['source']:
                        p.unlink()
                except OSError as e:
                    stable = False
                    errors.append('Staging cleanup: ' + type(e).__name__ + ': ' + str(e))
            inherited['inputs_stable'] = stable
            inherited['postcheck_errors'] = errors
            write_json(inherited_path, inherited)
            write_json(args.run / 'wrapper-result.json', {
                'engine_exit_code': code, 'all_original_and_borrowed_inputs_stable': stable,
                'postcheck_errors': errors, 'exit_code': code if stable else 1,
                'acceptance': 'Compiler evidence only; independent exhaustive audit and contract review required.'})
    return code if stable else 1


if __name__ == '__main__':
    sys.exit(main())
