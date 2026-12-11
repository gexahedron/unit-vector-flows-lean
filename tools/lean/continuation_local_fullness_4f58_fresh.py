#!/usr/bin/env python3
"""Run unchanged local_ci.py plan/strict over qualified continuation local-fullness dependencies.

This wrapper does not implement a replacement proof gate. It authenticates the
read-only donor namespace and diagnostic prerequisites, invokes the repository's
unchanged common planner and fresh-root checker, and records the source boundary.
The unchanged checker borrows only this qualified project namespace. On this
host its cross-filesystem fallback copies dependencies, so preflight the exact
byte requirement against the private state filesystem before invoking it.
"""
from __future__ import annotations

import argparse
import fcntl
import gc
import json
import os
from pathlib import Path
import subprocess
import shutil
import sys
import time

import continuation_local_fullness_4f58_build as q


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--contribution', required=True, type=Path)
    parser.add_argument('--base', default='origin/main')
    parser.add_argument('--memory-mib', type=int, default=3500)
    parser.add_argument('--state', type=Path, default=Path(
        os.environ.get('JAIN_4F58_COMMON_STATE', '/home/agent/jain-4f58/build/common-ci')))
    args = parser.parse_args()
    if args.memory_mib <= 0:
        raise ValueError('Memory limit must be positive')
    spec = args.contribution.resolve()
    cfg = json.loads(spec.read_bytes())
    owned = set(cfg['roots'] + cfg['audits'])
    if (cfg['action'] != 'continuation-maps--breaking-local-fullness'
            or not cfg['roots'] or not cfg['audits']
            or any(not m.startswith('JainFirst.Unconditional.ContinuationLocalFullness.') for m in owned)):
        raise ValueError('Unexpected contribution action or owned root scope')
    q.BUILD.mkdir(parents=True, exist_ok=True)
    with (q.BUILD / 'compile.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        q.load_measured_hashes()
        runtime_before = q.verify_runtime()
        runtime_before_sha256 = q.sha(q.BUILD / 'runtime-qualification.json')
        qualification_path = q.BUILD / 'qualification.json'
        qualification = json.loads(qualification_path.read_bytes())
        if qualification['external_missing']:
            raise ValueError('Unqualified external dependencies remain')
        if q.sha(q.LEAN) != q.COMPILER_SHA:
            raise ValueError('Compiler identity mismatch')
        graph = q.graph(sorted(owned))
        diagnostic_dependencies = {}
        dependency_artifacts_before = {}
        for module in graph:
            if module in owned:
                continue
            item = qualification['modules'].get(module)
            if item is not None:
                if q.sha(q.source(module)) != item['source_sha256']:
                    raise ValueError('Qualified dependency source changed: ' + module)
                for suffix, artifact in item['outputs'].items():
                    path = q.NS / (module.replace('.', '/') + suffix)
                    dependency_artifacts_before[str(path)] = artifact['sha256']
                    if q.sha(path) != artifact['sha256']:
                        raise ValueError('Qualified dependency artifact changed: ' + module + suffix)
            else:
                receipt_path = q.BUILD / 'receipts' / (module + '.json')
                item = json.loads(receipt_path.read_bytes())
                log = q.BUILD / 'logs' / (module + '.log')
                if not (q.diagnostic_recipe_matches(module, item)
                        and item['status'] == 'passed' and item['exit_code'] == 0
                        and item['inputs_stable'] is True
                        and item['compiler_sha256'] == q.COMPILER_SHA
                        and q.sha(q.source(module)) == item['source_sha256']
                        and q.sha(log) == item['log_sha256']
                        and item['command'][0] == str(q.LEAN)
                        and '-DwarningAsError=true' in item['command']
                        and all(q.sha(p) == h for p, h in item['imports_sha256'].items())
                        and all(q.sha(p) == h for p, h in item['outputs_sha256'].items())
                        and len(item['outputs_sha256']) == len(q.SUFFIXES)):
                    raise ValueError('Unqualified diagnostic prerequisite: ' + module)
                dependency_artifacts_before.update(item['imports_sha256'])
                dependency_artifacts_before.update(item['outputs_sha256'])
                diagnostic_dependencies[module] = {
                    'receipt': str(receipt_path), 'sha256': q.sha(receipt_path)}
        sources_before = {m: q.sha(q.source(m)) for m in graph}
        configs_before = {p: q.sha(q.REPO / p) for p in
                          ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')}
        producer = json.loads((q.PRODUCER / 'evidence/control/provenance.json').read_bytes())
        if configs_before != producer['identity']['configuration']:
            raise ValueError('Configuration changed from qualified producer')
        helpers = [Path(__file__).resolve(), Path(q.__file__).resolve(),
                   q.REPO / 'tools/lean/local_ci.py', q.REPO / 'tools/lean/ci.py',
                   q.REPO / 'tools/lean/lean_gate.py']
        helpers_before = {str(p): q.sha(p) for p in helpers}
        lake_view = q.REPO / '.lake/build/lib/lean'
        lake_view.parent.mkdir(parents=True, exist_ok=True)
        if not lake_view.exists() and not lake_view.is_symlink():
            lake_view.symlink_to(q.NS, target_is_directory=True)
        if lake_view.resolve() != q.NS.resolve():
            raise ValueError('Refusing to replace another build namespace')
        state = args.state.resolve()
        state.mkdir(parents=True, exist_ok=True)
        state_device = state.stat().st_dev
        copy_bytes = sum(p.stat().st_size for p in (q.NS / 'JainFirst').rglob('*')
                         if p.is_file() and p.resolve().stat().st_dev != state_device
                         and not any(p.relative_to(q.NS).parent == Path(*m.split('.')).parent
                                     and p.name.startswith(m.rsplit('.', 1)[-1] + '.') for m in owned))
        free_bytes = shutil.disk_usage(state).free
        if copy_bytes + 512 * 1024**2 > free_bytes:
            raise ValueError(f'Common strict cross-filesystem copy requires {copy_bytes} bytes '
                             f'plus 512 MiB reserve, but only {free_bytes} bytes are free')
        run = state / 'runs' / str(time.time_ns())
        run.mkdir(parents=True, exist_ok=False)
        env = dict(os.environ)
        env.update(PATH=str(q.RUNTIME / 'bin') + os.pathsep + env.get('PATH', ''),
                   LEAN_PATH=str(q.NS),
                   LEAN_SRC_PATH=os.pathsep.join([str(q.REPO),
                       *[str(q.PACKAGES / p) for p in q.PREFIX.values()], str(q.RUNTIME / 'src/lean')]),
                   LEAN=str(q.REPO / 'tools/lean/lean_gate.py'),
                   JAIN_REAL_LEAN=str(q.LEAN),
                   JAIN_LEAN_SLOTS='/home/agent/jain-shared-lean-slots',
                   JAIN_LEAN_JOBS='1', JAIN_LEAN_MEMORY_MIB=str(args.memory_mib))
        common = [sys.executable, str(q.REPO / 'tools/lean/local_ci.py'),
                  '--repo', str(q.REPO), '--state', str(state)]
        plan_command = [*common, 'plan', '--base', args.base,
                        '--contribution', str(spec), '--output', str(run / 'plan.json')]
        with (run / 'plan-driver.log').open('w') as stream:
            subprocess.run(plan_command, cwd=q.REPO, env=env, stdout=stream,
                           stderr=subprocess.STDOUT, check=True)
        plan = json.loads((run / 'plan.json').read_bytes())
        if set(plan['roots']) != owned:
            raise ValueError('Common planner found additional changed roots; expand qualification first')
        command = [*common, '_strict', '--plan', str(run / 'plan.json'),
                   '--run', str(run), '--memory-mib', str(args.memory_mib)]
        record = {
            'schema': 'jain-4f58-common-fresh-invocation/v1', 'status': 'running',
            'acceptance': 'compiler evidence only; independent contract and exhaustive axiom review required',
            'source_commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=q.REPO, text=True).strip(),
            'compiler_sha256': q.COMPILER_SHA, 'qualification_sha256': q.sha(qualification_path),
            'runtime_qualification_sha256_before': runtime_before_sha256,
            'dependency_artifacts_sha256_before': dependency_artifacts_before,
            'configuration_sha256_before': configs_before,
            'transitive_source_sha256_before': sources_before,
            'helpers_sha256_before': helpers_before,
            'contribution_sha256': q.sha(spec), 'plan_sha256': q.sha(run / 'plan.json'),
            'private_dependency_copy_bytes': copy_bytes, 'state_free_bytes_before': free_bytes,
            'diagnostic_dependencies': diagnostic_dependencies,
            'plan_command': plan_command, 'command': command, 'started_unix': time.time()}
        q.write(run / 'invocation.json', record)
        q.write(q.BUILD / 'common-fresh-active.json', {'run': str(run), 'status': 'running'})
        q.save_measured_hashes()
        del qualification, graph, producer
        q.HASHES.clear()
        gc.collect()
        with (state / 'lock').open('a') as state_lock:
            fcntl.flock(state_lock, fcntl.LOCK_EX)
            with (run / 'driver.log').open('w') as stream:
                code = subprocess.run(command, cwd=q.REPO, env=env, stdout=stream,
                                      stderr=subprocess.STDOUT).returncode
        runtime_after = q.verify_runtime()
        runtime_after_sha256 = q.sha(q.BUILD / 'runtime-qualification.json')
        dependency_artifacts_after = {p: q.sha(p) for p in dependency_artifacts_before}
        sources_after = {m: q.sha(q.source(m)) for m in sources_before}
        configs_after = {p: q.sha(q.REPO / p) for p in configs_before}
        helpers_after = {str(p): q.sha(p) for p in helpers}
        stable = (runtime_after == runtime_before and runtime_after_sha256 == runtime_before_sha256
                  and dependency_artifacts_after == dependency_artifacts_before
                  and sources_after == sources_before and configs_after == configs_before
                  and helpers_after == helpers_before and q.sha(q.LEAN) == q.COMPILER_SHA
                  and q.sha(spec) == record['contribution_sha256']
                  and q.sha(qualification_path) == record['qualification_sha256'])
        record.update(status='finished', exit_code=code, finished_unix=time.time(),
                      transitive_source_sha256_after=sources_after,
                      configuration_sha256_after=configs_after,
                      helpers_sha256_after=helpers_after, full_input_boundary_stable=stable,
                      runtime_qualification_sha256_after=runtime_after_sha256,
                      dependency_artifacts_sha256_after=dependency_artifacts_after)
        if not stable:
            code = 1
            record.update(exit_code=code, failure='Source/configuration/compiler/helper boundary changed')
        q.write(run / 'invocation.json', record)
        q.write(q.BUILD / 'common-fresh-active.json',
                {'run': str(run), 'status': 'finished', 'exit_code': code})
        q.save_measured_hashes()
        print(json.dumps({'run': str(run), 'exit_code': code}, indent=2), flush=True)
        return code


if __name__ == '__main__':
    raise SystemExit(main())
