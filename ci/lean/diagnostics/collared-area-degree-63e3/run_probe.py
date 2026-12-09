#!/usr/bin/env python3
"""Bounded elaboration diagnostics only; never accepts a mathematical action."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

REPO = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
STATE = REPO / '.lean-ci'
OUT = REPO / '.collared-area-degree-probe-63e3'
SOURCE = HERE / 'ApplicationProbe.lean'
MODULE = 'JainFirst.Diagnostics.CollaredAreaDegreeApplicationProbe'
SOURCE_ROOT = OUT / 'source'
SNAPSHOT = SOURCE_ROOT / (MODULE.replace('.', '/') + '.lean')
WORKFLOW = REPO / '.github/workflows/collared-area-degree-probe-63e3.yml'
ROOTS = sorted([
    'JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core',
    'JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection',
])


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def write(path, value):
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO, text=True).strip()


def common_driver():
    spec = importlib.util.spec_from_file_location('unchanged_jain_common_ci', REPO / 'tools/lean/ci.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def prepare():
    OUT.mkdir(exist_ok=True)
    source_bytes = SOURCE.read_bytes()
    if b'set_option maxHeartbeats 500000' not in source_bytes:
        raise ValueError('The disposable probe must retain its stricter diagnostic cutoff')
    inputs = {}
    for path in (SOURCE, Path(__file__).resolve(), WORKFLOW):
        relative = path.relative_to(REPO).as_posix()
        committed = subprocess.check_output(['git', 'show', 'HEAD:' + relative], cwd=REPO)
        if committed != path.read_bytes():
            raise ValueError('Diagnostic input differs from checked commit: ' + relative)
        inputs[relative] = sha(path)
    parents = git('rev-list', '--parents', '-n', '1', 'HEAD').split()
    if len(parents) != 3 or parents[0] != os.environ['GITHUB_SHA'] or parents[2] != os.environ['PR_HEAD_SHA']:
        raise ValueError('Expected the exact two-parent PR integration')
    subprocess.run(['git', 'merge-base', '--is-ancestor', os.environ['BASE_SHA'], parents[1]], cwd=REPO, check=True)
    SNAPSHOT.parent.mkdir(parents=True, exist_ok=True)
    if SNAPSHOT.exists() and SNAPSHOT.read_bytes() != source_bytes:
        raise ValueError('Refusing to replace a different diagnostic snapshot')
    SNAPSHOT.write_bytes(source_bytes)
    if not (OUT / 'probe.log').exists():
        (OUT / 'probe.log').write_text('')
    provenance = {
        'schema': 'collared-area-degree-bounded-diagnostic-v1',
        'acceptance': 'none; this workflow does not validate the registered action',
        'repository': os.environ['GITHUB_REPOSITORY'],
        'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
        'head_sha': parents[2], 'integration_sha': parents[0],
        'original_event_base_sha': os.environ['BASE_SHA'], 'actual_base_sha': parents[1],
        'diagnostic_inputs_sha256': inputs, 'probe_source_sha256': sha(SOURCE),
        'prerequisite_roots': ROOTS, 'probe_max_heartbeats': 500000,
        'memory_mib': 10000, 'jobs': 1,
        'implementation_manifest_and_acceptance_gates_changed': False,
    }
    write(OUT / 'provenance.json', provenance)
    return provenance


def run_probe():
    provenance = prepare()
    ci = common_driver()
    current = ci.identity(REPO)
    latest = json.loads((STATE / 'latest.json').read_text())
    dependency_run = Path(latest['run'])
    summary = json.loads((dependency_run / 'summary.json').read_text())
    if summary['status'] != 'incremental-build-passed' or summary['plan']['roots'] != ROOTS:
        raise ValueError('The exact prerequisite-only common build did not succeed')
    if summary['identity'] != current:
        raise ValueError('Compiler/configuration changed after prerequisite build')
    ci.check_sources(REPO, summary['plan'])
    prefix = Path(ci.output(['lean', '--print-prefix'], REPO))
    compiler = prefix / 'bin/lean'
    abi = ci.abi_key(current)
    gate = STATE / 'toolchains' / abi / 'bin/lean'
    if sha(gate) != sha(REPO / 'tools/lean/lean_gate.py'):
        raise ValueError('The common worker gate changed')
    env = os.environ.copy()
    env.update(LEAN=str(gate), LEAN_SYSROOT=str(prefix), JAIN_REAL_LEAN=str(compiler),
        JAIN_LEAN_SLOTS=str(ci.cache_root(STATE) / abi / 'worker-slots'),
        JAIN_LEAN_JOBS='1', JAIN_LEAN_MEMORY_MIB='10000', LEAN_NUM_THREADS='1')
    run = OUT / 'compile'
    run.mkdir(exist_ok=True)
    result = {'acceptance': 'none; diagnostic probe only', 'status': 'running',
        'source_sha256': provenance['probe_source_sha256'], 'compiler_identity': current,
        'common_gate_sha256': sha(gate), 'common_driver_sha256': sha(REPO / 'tools/lean/ci.py'),
        'prerequisite_summary_sha256': sha(dependency_run / 'summary.json')}
    write(OUT / 'probe-result.json', result)
    code = 1
    started = time.time()
    with ci.fresh_project_namespace(REPO, run, [MODULE]) as borrowed:
        fresh = run / 'strict'
        env['LEAN_PATH'] = str(fresh) + os.pathsep + env.get('LEAN_PATH', '')
        destination = fresh / MODULE.replace('.', '/')
        destination.parent.mkdir(parents=True, exist_ok=True)
        dependencies = ci.output([str(compiler), '--root=' + str(SOURCE_ROOT), '--deps', str(SNAPSHOT)], REPO, env).splitlines()
        imports = ci.dependency_artifacts(REPO, dependencies)
        command = [str(gate), '-DwarningAsError=true', '-j1', '-M10000', '--profile',
            '--root=' + str(SOURCE_ROOT), '-o', str(destination.with_suffix('.olean')),
            '-i', str(destination.with_suffix('.ilean')), str(SNAPSHOT)]
        result.update(command=command, imports_sha256=imports,
            inherited_namespace_artifacts=len(borrowed), started_unix=started)
        write(OUT / 'probe-result.json', result)
        try:
            code = ci.run_logged(command, REPO, env, OUT / 'probe.log')
        finally:
            stable = ci.dependency_artifacts(REPO, dependencies) == imports
            stable = stable and sha(SOURCE) == provenance['probe_source_sha256'] and sha(SNAPSHOT) == provenance['probe_source_sha256']
            stable = stable and ci.identity(REPO) == current
            try:
                ci.check_sources(REPO, summary['plan'])
            except ValueError:
                stable = False
            result.update(exit_code=code, inputs_stable=stable, elapsed_seconds=time.time() - started,
                status='diagnostic-compile-passed' if code == 0 and stable else 'failed-or-interrupted',
                outputs_sha256={str(p.relative_to(OUT)): sha(p) for p in destination.parent.glob(destination.name + '.*') if p.is_file()})
            if (OUT / 'probe.log').exists():
                result['log_sha256'] = sha(OUT / 'probe.log')
            write(OUT / 'probe-result.json', result)
    return 0 if code == 0 and result['inputs_stable'] else 1


def finalize(outcomes):
    prepare()
    latest = STATE / 'latest.json'
    if latest.exists():
        run = Path(json.loads(latest.read_text())['run'])
        target = OUT / 'prerequisites'
        target.mkdir(exist_ok=True)
        for name in ('plan.json', 'summary.json', 'logs/incremental.log'):
            path = run / name
            if path.is_file():
                shutil.copyfile(path, target / path.name)
    write(OUT / 'workflow-outcomes.json', {'acceptance': 'none; diagnostic workflow only',
        'prerequisites': outcomes[0], 'probe': outcomes[1]})
    included = []
    for path in sorted(OUT.rglob('*')):
        if not path.is_file() or path.is_symlink():
            continue
        relative = path.relative_to(OUT).as_posix()
        if relative.startswith('compile/') and not relative.startswith('compile/strict/' + MODULE.replace('.', '/') + '.'):
            continue
        if relative != 'inventory.json':
            included.append({'path': relative, 'bytes': path.stat().st_size, 'sha256': sha(path)})
    write(OUT / 'inventory.json', {'acceptance': 'none', 'files': included})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['prepare', 'run', 'finalize'])
    parser.add_argument('--prerequisite-outcome', default='unknown')
    parser.add_argument('--probe-outcome', default='unknown')
    args = parser.parse_args()
    if args.mode == 'prepare':
        prepare()
        return 0
    if args.mode == 'run':
        return run_probe()
    finalize((args.prerequisite_outcome, args.probe_outcome))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
