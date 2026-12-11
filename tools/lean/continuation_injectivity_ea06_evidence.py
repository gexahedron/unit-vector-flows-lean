#!/usr/bin/env python3
"""Package exact local compiler evidence without borrowed baseline binaries.

A successful package is a byte inventory, not mathematical acceptance. Historical
diagnostics, current sources, fresh common-gate evidence and donor metadata have
separate archive prefixes. This reads only the contribution's private state.
"""
from __future__ import annotations

import argparse
import fcntl
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile

import continuation_injectivity_ea06_build as q


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def verify_common_fresh(run: Path, roots: list[str], sources: dict[str, str], spec: Path) -> dict:
    """Reopen all authoritative fresh output bytes and their exact receipts."""
    state = Path('/workspace/library-files/jain-ea06-common').resolve()
    run = run.resolve()
    if run.parent != state / 'runs' or not run.name.isdigit():
        raise ValueError('Run is outside the private common fresh state')
    invocation = json.loads((run / 'invocation.json').read_bytes())
    plan_data = (run / 'plan.json').read_bytes()
    plan = json.loads(plan_data)
    results = json.loads((run / 'strict-results.json').read_bytes())
    inherited = json.loads((run / 'strict-inherited.json').read_bytes())
    command = invocation.get('command', [])
    if (len(command) != 13 or command[1:12] != [str(q.REPO / 'tools/lean/local_ci.py'),
            '--repo', str(q.REPO), '--state', str(state), '_strict',
            '--plan', str(run / 'plan.json'), '--run', str(run), '--memory-mib']
            or not command[-1].isdigit() or int(command[-1]) <= 0):
        raise ValueError('Fresh wrapper command/run binding mismatch')
    memory = command[-1]
    if not (invocation['exit_code'] == 0 and invocation.get('full_input_boundary_stable') is True
            and digest(plan_data) == invocation['plan_sha256']
            and digest(spec.read_bytes()) == invocation['contribution_sha256']
            and digest((q.BUILD / 'qualification.json').read_bytes()) == invocation['qualification_sha256']
            and invocation['compiler_sha256'] == q.COMPILER_SHA
            and set(plan['roots']) == set(roots) and len(plan['roots']) == len(roots)
            and plan['source_sha256'] == sources
            and inherited.get('inputs_stable') is True
            and set(inherited['owned_roots']) == set(roots)):
        raise ValueError('Incomplete common run or mismatched source/plan/contribution boundary')
    for name, expected in invocation['helpers_sha256_after'].items():
        if digest(Path(name).read_bytes()) != expected or invocation['helpers_sha256_before'].get(name) != expected:
            raise ValueError('Changed fresh helper ' + name)
    runtime_qualification = digest((q.BUILD / 'runtime-qualification.json').read_bytes())
    if not (runtime_qualification == invocation['runtime_qualification_sha256_before']
            == invocation['runtime_qualification_sha256_after']):
        raise ValueError('Archived/current runtime qualification does not match the fresh run')
    for prefix in ['transitive_source_sha256', 'configuration_sha256', 'dependency_artifacts_sha256']:
        before, after = invocation[prefix + '_before'], invocation[prefix + '_after']
        if before != after:
            raise ValueError('Fresh full-boundary maps disagree: ' + prefix)
        for name, expected in after.items():
            if prefix == 'transitive_source_sha256':
                path = q.source(name)
            elif prefix == 'configuration_sha256':
                path = q.REPO / name
            else:
                path = Path(name)
            if q.sha(path) != expected:
                raise ValueError('Fresh full-boundary input changed: ' + name)
    borrowed = inherited['borrowed']
    for name, item in borrowed.items():
        relative = Path(name).relative_to(run / 'strict')
        if any(relative.parent == Path(*m.split('.')).parent
               and relative.name.startswith(m.split('.')[-1] + '.') for m in roots):
            raise ValueError('Owned output was borrowed into the fresh namespace')
        if q.sha(Path(item['source'])) != item['sha256']:
            raise ValueError('Borrowed artifact changed after fresh gate')
    records = results['records']
    if len(records) != len(roots) or {r['module'] for r in records} != set(roots):
        raise ValueError('Fresh module inventory mismatch')
    expected_paths = set()
    for row in records:
        module = row['module']
        stem = run / 'strict' / module.replace('.', '/')
        exact_outputs = {str(Path(str(stem) + suffix).relative_to(run)) for suffix in q.SUFFIXES}
        compiler = [str(q.LEAN), '-DwarningAsError=true', '-j1', '-M' + memory,
                    '-o', str(stem) + '.olean', '-i', str(stem) + '.ilean', str(q.source(module))]
        if not (row['status'] == 'passed' and row['exit_code'] == 0 and row['inputs_stable'] is True
                and row['compiler_sha256'] == q.COMPILER_SHA
                and row['compiler_command'] == compiler
                and row['command'] == [str(q.REPO / 'tools/lean/lean_gate.py'), *compiler[1:]]
                and row['source_sha256'] == sources[module]
                and set(row['outputs_sha256']) == exact_outputs
                and digest((run / 'logs' / (module + '.log')).read_bytes()) == row['log_sha256']):
            raise ValueError('Fresh recipe/source/log/output inventory mismatch: ' + module)
        for relative, expected in row['outputs_sha256'].items():
            path = run / relative
            if path.is_symlink() or digest(path.read_bytes()) != expected:
                raise ValueError('Fresh owned artifact changed: ' + relative)
            expected_paths.add(path)
        for name, expected in row['imports_sha256'].items():
            if name in borrowed:
                if borrowed[name]['sha256'] != expected:
                    raise ValueError('Fresh import/borrowed receipt disagreement')
            elif q.sha(Path(name)) != expected:
                raise ValueError('Fresh imported artifact changed: ' + name)
    actual_paths = {p for p in (run / 'strict').rglob('*') if p.is_file()}
    if actual_paths != expected_paths:
        raise ValueError('Fresh namespace contains missing outputs or leftover borrowed bodies')
    return {'complete_current_source_compiler_gate': True, 'root_count': len(records),
            'source_sha256': sources,
            'acceptance': 'compiler evidence only; independent exhaustive audit and original-contract review remain separate'}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--run', type=Path)
    parser.add_argument('--require-complete', action='store_true')
    args = parser.parse_args()
    output = args.output.resolve()
    allowed = q.REPO / 'docs/validation/continuation-injectivity-ea06'
    if not output.is_relative_to(allowed.resolve()):
        raise ValueError('Evidence destination must remain in this contribution directory')
    if args.require_complete and args.run is None:
        raise ValueError('A complete package requires a common fresh run')
    spec = q.REPO / 'ci/lean/contributions/continuation-injectivity-ea06.json'
    contribution = json.loads(spec.read_bytes())
    roots = contribution['roots'] + contribution['audits']
    if contribution['action'] != 'continuation-maps--breaking-injectivity':
        raise ValueError('Unexpected mathematical action')
    if len(roots) != len(set(roots)) or any(not m.startswith(
            'JainFirst.Unconditional.ContinuationInjectivity.') for m in roots):
        raise ValueError('Unexpected owned root scope')
    files: dict[str, bytes] = {}

    def add(name: str, data: bytes) -> None:
        p = Path(name)
        if p.is_absolute() or '..' in p.parts:
            raise ValueError('Unsafe archive member ' + name)
        if name in files and files[name] != data:
            raise ValueError('Conflicting archive member ' + name)
        files[name] = data

    def add_file(name: str, path: Path) -> None:
        if not path.is_file():
            raise ValueError('Missing evidence file ' + str(path))
        add(name, path.read_bytes())

    with (q.BUILD / 'compile.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        q.load_measured_hashes()
        if digest(q.RUNTIME_AUTH.read_bytes()) != q.RUNTIME_AUTH_SHA:
            raise ValueError('Official runtime inventory pin mismatch')
        if output.exists():
            raise ValueError('Use a new evidence directory; prior packets are immutable')
        source_hashes = {}
        for module in roots:
            path = q.source(module)
            data = path.read_bytes()
            source_hashes[module] = digest(data)
            add('current-source/' + str(path.relative_to(q.REPO)), data)
        controls = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
                    'tools/lean/ci.py', 'tools/lean/local_ci.py', 'tools/lean/lean_gate.py',
                    'tools/lean/continuation_injectivity_ea06_build.py',
                    'tools/lean/continuation_injectivity_ea06_fresh.py',
                    'tools/lean/continuation_injectivity_ea06_evidence.py',
                    'ci/lean/contributions/continuation-injectivity-ea06.json']
        control_hashes_before = {}
        for relative in controls:
            data = (q.REPO / relative).read_bytes()
            control_hashes_before[relative] = digest(data)
            add('control/' + relative, data)
        for path in sorted([*allowed.glob('*.md'), *allowed.glob('*.json')]):
            add_file('reviews/' + path.name, path)
        for name in ['qualification.json', 'runtime-qualification.json',
                     'source-snapshot-recovery.json', 'source-snapshot-inventory.json',
                     'owned-roots.json']:
            path = q.BUILD / name
            if path.exists():
                add_file('local-control/' + name, path)
        for path in sorted((q.BUILD / 'source-snapshots').glob('*.lean')):
            data = path.read_bytes()
            if digest(data) != path.stem:
                raise ValueError('Historical source snapshot hash mismatch')
            add('historical-sources/' + path.name, data)
        # Preserve every prior failed log/receipt, plus redundant successful
        # diagnostics moved aside so the original warm donor could be reused.
        for folder in ['history', 'preserved-redundant-diagnostics']:
            base = q.BUILD / folder
            if base.exists():
                for path in sorted(base.rglob('*')):
                    if path.is_file():
                        if path.is_symlink():
                            raise ValueError('Unexpected link in private diagnostic history')
                        add_file('historical-diagnostics/' + folder + '/' +
                                 str(path.relative_to(base)), path)
        current_records = []
        owned_diagnostics = set()
        for path in sorted((q.BUILD / 'receipts').glob('*.json')):
            row = json.loads(path.read_bytes())
            module = row['module']
            add_file('current-diagnostics/receipts/' + path.name, path)
            log = q.BUILD / 'logs' / (module + '.log')
            if log.exists():
                add_file('current-diagnostics/logs/' + log.name, log)
            source_sha = row.get('source_sha256')
            if source_sha and not (q.BUILD / 'source-snapshots' / (source_sha + '.lean')).exists():
                raise ValueError('Missing exact attempted source for ' + module)
            owned_current = module in source_hashes
            if owned_current and args.require_complete:
                if not (q.diagnostic_recipe_matches(module, row)
                        and row['status'] == 'passed' and row['exit_code'] == 0
                        and row['inputs_stable'] is True
                        and row['compiler_sha256'] == q.COMPILER_SHA
                        and row['source_sha256'] == source_hashes[module]
                        and digest(log.read_bytes()) == row['log_sha256']
                        and all(q.sha(Path(name)) == h for name, h in row['imports_sha256'].items())):
                    raise ValueError('Owned diagnostic does not bind current source/recipe/log: ' + module)
                if 'driver_sha256_before' in row and row['driver_sha256_before'] != row.get('driver_sha256_after'):
                    raise ValueError('Diagnostic driver changed during compilation: ' + module)
            if owned_current:
                owned_diagnostics.add(module)
            copied_outputs = 0
            if row['status'] == 'passed':
                for name, expected in row['outputs_sha256'].items():
                    source = Path(name)
                    # Donor-qualified modules can supersede preserved redundant
                    # diagnostics; their old bytes are in the historical prefix.
                    if source.is_symlink() or not source.is_file() or digest(source.read_bytes()) != expected:
                        if owned_current and args.require_complete:
                            raise ValueError('Owned diagnostic output missing or changed: ' + name)
                        continue
                    add_file('diagnostic-outputs/' + str(source.relative_to(q.NS)), source)
                    copied_outputs += 1
            current_records.append({'module': module, 'status': row['status'],
                'source_sha256': source_sha, 'source_matches_current_owned':
                    source_hashes.get(module) == source_sha if module in source_hashes else None,
                'current_private_output_facets_copied': copied_outputs,
                'helper_identity': ('recorded-at-execution' if 'driver_sha256_before' in row
                    else 'historical-receipt-without-helper-fields; not attributed to the current helper')})
        if args.require_complete and owned_diagnostics != set(roots):
            raise ValueError('Missing current owned diagnostic receipts')
        # These are metadata only. The immutable baseline binary bodies are
        # identified by the original pinned producer manifest and run.
        if digest((q.PRODUCER / 'evidence/manifest.json').read_bytes()) != q.PRODUCER_MANIFEST_SHA:
            raise ValueError('Producer manifest pin mismatch')
        for relative in ['manifest.json', 'control/source-graph.json', 'control/provenance.json',
                         'control/native-hydration.json', 'run/strict-inherited.json']:
            add_file('donor-metadata/' + relative, q.PRODUCER / 'evidence' / relative)
        if digest(q.EXTERNAL.read_bytes()) != q.EXTERNAL_SHA:
            raise ValueError('External artifact inventory pin mismatch')
        add_file('donor-metadata/external-artifacts.json', q.EXTERNAL)
        add_file('donor-metadata/official-runtime-authentication.json', q.RUNTIME_AUTH)
        fresh_summary = None
        if args.run is not None:
            run = args.run.resolve()
            if args.require_complete:
                fresh_summary = verify_common_fresh(run, roots, source_hashes, spec)
            else:
                state = Path('/workspace/library-files/jain-ea06-common').resolve()
                if run.parent != state / 'runs' or not run.name.isdigit():
                    raise ValueError('Diagnostic common run is outside the private state')
                fresh_summary = {'complete_current_source_compiler_gate': False,
                                 'acceptance': 'unqualified common-run progress only'}
            for path in sorted(run.rglob('*')):
                if path.is_file():
                    if path.is_symlink():
                        raise ValueError('Common fresh packet retains an unexpected symbolic link')
                    add_file('common-fresh/' + str(path.relative_to(run)), path)
        if any(digest(q.source(m).read_bytes()) != h for m, h in source_hashes.items()):
            raise ValueError('Owned source changed while gathering evidence')
        if any(digest((q.REPO / name).read_bytes()) != h for name, h in control_hashes_before.items()):
            raise ValueError('Control or packer source changed while gathering evidence')
        manifest = {'schema': 'jain-ea06-compiler-evidence-packet/v1',
            'acceptance': 'byte inventory and compiler evidence only; no mathematical action acceptance',
            'source_commit_at_packaging': subprocess.check_output(
                ['git', 'rev-parse', 'HEAD'], cwd=q.REPO, text=True).strip(),
            'source_sha256': source_hashes, 'contribution': contribution,
            'producer_run': '48236704589', 'producer_attempt': '1',
            'producer_proof_commit': '0ac9ed514b9c7d2f98629ae96fb9babfed430372',
            'producer_manifest_sha256': q.PRODUCER_MANIFEST_SHA,
            'borrowed_baseline_bodies_included': False,
            'diagnostics': current_records, 'common_fresh': fresh_summary,
            'files': {name: {'bytes': len(data), 'sha256': digest(data)}
                      for name, data in sorted(files.items())}}
        manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode()
        add('manifest.json', manifest_bytes)
        output.mkdir(parents=True, exist_ok=False)
        archive = output / 'evidence.tar.gz'
        with archive.open('wb') as stream:
            with gzip.GzipFile(filename='', mode='wb', fileobj=stream, mtime=0) as zipped:
                with tarfile.open(fileobj=zipped, mode='w') as tar:
                    for name, data in sorted(files.items()):
                        info = tarfile.TarInfo(name)
                        info.size, info.mode, info.mtime = len(data), 0o644, 0
                        tar.addfile(info, io.BytesIO(data))
        archive_sha = digest(archive.read_bytes())
        (output / 'manifest.json').write_bytes(manifest_bytes)
        (output / 'evidence.sha256').write_text(archive_sha + '  evidence.tar.gz\n')
        print(json.dumps({'archive': str(archive), 'bytes': archive.stat().st_size,
                          'sha256': archive_sha, 'members': len(files),
                          'common_fresh': fresh_summary}, indent=2))


if __name__ == '__main__':
    main()
