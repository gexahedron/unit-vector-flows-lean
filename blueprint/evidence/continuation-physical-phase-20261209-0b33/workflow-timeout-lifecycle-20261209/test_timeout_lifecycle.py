#!/usr/bin/env python3
"""Bounded process-lifecycle experiment; never runs a Lean compiler.

Run the unchanged common ci.py build CLI with explicitly synthetic Lean/Lake
stand-ins. Test its real SIGTERM handler, build finally, and run_logged cleanup
both directly and with a second session-owning run_logged driver. The stand-ins
only identify themselves or launch a bounded text writer. This is not compiler,
cache qualification, artifact acceptance, or a full hosted workflow test.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def executable(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(0o755)


def process_state(pid: int) -> str:
    status = Path('/proc') / str(pid) / 'status'
    try:
        return next(line for line in status.read_text().splitlines()
                    if line.startswith('State:')).split()[1]
    except FileNotFoundError:
        return 'absent'


def run_case(common: Path, root: Path, scenario: str, timeout: str) -> dict:
    repo = root / scenario
    repo.mkdir()
    state = repo / 'state'
    prefix = repo / 'fixture-toolchain'
    bindir = prefix / 'bin'
    bindir.mkdir(parents=True)
    module = repo / 'JainFirst' / 'LifecycleFixture.lean'
    module.parent.mkdir()
    module.write_text('-- Process lifecycle fixture; no proof is compiled.\n')
    plan = {
        'schema': 'jain-lean-checkpoint-v1',
        'action': 'process-lifecycle-fixture-only',
        'roots': ['JainFirst.LifecycleFixture'],
        'audits': ['JainFirst.LifecycleFixture'],
        'source_sha256': {'JainFirst.LifecycleFixture': sha(module)},
    }
    plan_path = repo / 'plan.json'
    plan_path.write_text(json.dumps(plan))
    worker = repo / 'writer.py'
    executable(worker, f'''#!{sys.executable}
import json, os, signal, time
from pathlib import Path
root = Path({str(repo)!r})
running = True
def stop(signum, frame):
    global running
    running = False
signal.signal(signal.SIGTERM, stop)
(root / 'writer-ready.json').write_text(json.dumps({{'pid': os.getpid(), 'pgid': os.getpgrp()}}))
deadline = time.monotonic() + 10
with (root / 'writer.log').open('w') as stream:
    while running and time.monotonic() < deadline:
        stream.write('bounded fixture write\\n')
        stream.flush()
        time.sleep(0.02)
(root / 'writer-stopped.json').write_text(json.dumps({{'signal_received': not running}}))
''')
    executable(bindir / 'lean', f'''#!{sys.executable}
import sys
if sys.argv[1:] == ['--print-prefix']:
    print({str(prefix)!r})
elif sys.argv[1:] == ['--version']:
    print('synthetic lifecycle fixture; not a Lean compiler')
else:
    raise SystemExit('Fixture forbids compiling Lean')
''')
    executable(bindir / 'lake', f'''#!{sys.executable}
import importlib.util, os, signal, sys
from pathlib import Path
args = sys.argv[1:]
if args == ['--version']:
    print('synthetic lifecycle fixture; not Lake')
    raise SystemExit(0)
if args[:3] == ['--no-ansi', '--wfail', 'build']:
    if {scenario!r} == 'nested-fresh-driver':
        raise SystemExit(0)
    os.execv(sys.executable, [sys.executable, {str(worker)!r}])
if args and args[0] == 'env' and {scenario!r} == 'nested-fresh-driver':
    spec = importlib.util.spec_from_file_location('unchanged_common_ci', {str(common)!r})
    ci = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ci)
    signal.signal(signal.SIGTERM, ci.terminate_cli)
    try:
        raise SystemExit(ci.run_logged([sys.executable, {str(worker)!r}],
                         Path({str(repo)!r}), os.environ.copy(),
                         Path({str(repo / 'nested-driver.log')!r})))
    finally:
        Path({str(repo / 'nested-finally.txt')!r}).write_text('nested cleanup returned\\n')
raise SystemExit('Unexpected synthetic Lake invocation')
''')
    env = os.environ.copy()
    env['PATH'] = str(bindir) + os.pathsep + env['PATH']
    env.pop('JAIN_LEAN_CACHE', None)
    command = [timeout, '--signal=TERM', '--kill-after=3s', '2s',
               sys.executable, str(common), '--repo', str(repo), '--state', str(state),
               'build', '--plan', str(plan_path), '--jobs', '1',
               '--memory-mib', '10000', '--fresh']
    started = time.monotonic()
    result = subprocess.run(command, env=env, text=True, capture_output=True,
                            timeout=12, check=False)
    elapsed = time.monotonic() - started
    latest = json.loads((state / 'latest.json').read_text())
    run = Path(latest['run'])
    summary = json.loads((run / 'summary.json').read_text())
    ready = json.loads((repo / 'writer-ready.json').read_text())
    stopped = json.loads((repo / 'writer-stopped.json').read_text())
    digest_at_return = sha(repo / 'writer.log')
    time.sleep(0.15)
    digest_after_grace = sha(repo / 'writer.log')
    status = process_state(ready['pid'])
    assert result.returncode == 124, result
    assert latest['status'] == summary['status'] == 'interrupted-or-invalidated', summary
    assert summary['acceptance'] == 'none', summary
    assert stopped['signal_received'] is True, stopped
    assert status in ('absent', 'Z'), status
    assert digest_at_return == digest_after_grace
    assert elapsed < 8, elapsed
    if scenario == 'nested-fresh-driver':
        assert (repo / 'nested-finally.txt').read_text() == 'nested cleanup returned\n'
    return {
        'scenario': scenario, 'command': command, 'exit_code': result.returncode,
        'elapsed_seconds': elapsed, 'stdout': result.stdout, 'stderr': result.stderr,
        'latest': latest, 'summary': summary, 'writer': ready,
        'writer_stop_receipt': stopped, 'writer_process_state_after_return': status,
        'writer_sha256_at_return': digest_at_return,
        'writer_sha256_after_150ms': digest_after_grace,
        'nested_cleanup_marker': scenario == 'nested-fresh-driver',
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--common', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    common = args.common.resolve()
    timeout = shutil.which('timeout')
    assert timeout is not None, 'GNU timeout is required'
    common_before = sha(common)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='phase-lifecycle-', dir=args.output.parent) as temp:
        cases = [run_case(common, Path(temp), scenario, timeout)
                 for scenario in ('incremental-child', 'nested-fresh-driver')]
    assert sha(common) == common_before
    report = {
        'kind': 'synthetic-process-lifecycle-experiment', 'passed': True,
        'common_driver_path': str(common), 'common_driver_sha256': common_before,
        'common_gate_sha256': sha(common.with_name('lean_gate.py')),
        'test_source_sha256': sha(Path(__file__)),
        'timeout_version': subprocess.check_output([timeout, '--version'], text=True).splitlines()[0],
        'cases': cases,
        'limits': [
            'No Lean compiler is run; all toolchain/process workloads are synthetic.',
            'Tests unchanged common build, SIGTERM and run_logged lifecycle using shorter delays.',
            'Does not certify hosted runner behavior, cache save, or phase theorem acceptance.',
            'No source, gate, receipt, runtime, or cache outside this private fixture is modified.',
        ],
    }
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'passed': True, 'cases': len(cases),
                      'output': str(args.output), 'sha256': sha(args.output)}))


if __name__ == '__main__':
    main()
