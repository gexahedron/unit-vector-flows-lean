#!/usr/bin/env python3
"""Bounded, individually addressable donor files; no local adoption or status edits."""
import json
import os
from pathlib import Path
import re
import shutil

from ci_common import BASE, REPO, BUILD, SOURCE_HEAD, BINARY_SHA, SCRIPTS, PARTS
from ci_common import guard, require, sha, write_json, check_sources, builder, source_dag, validate_ready

MAX_DONOR_BYTES = 768 * 1024 * 1024
MAX_METADATA_BYTES = 96 * 1024 * 1024


def retry_diagnostic_evidence(checkpoint):
    """Keep first failures even when a pending/failed retry prevents completion."""
    ledger = checkpoint.get('memory_retries', {})
    require(isinstance(ledger, dict), 'Invalid memory retry ledger')
    histories = []
    for name, row in sorted(ledger.items()):
        require(re.fullmatch(r'JainFirst\.[A-Za-z_0-9.]+', name), 'Invalid retry diagnostic module')
        receipt_hash, log_hash = row['failed_receipt_sha256'], row['failed_log_sha256']
        require(re.fullmatch(r'[0-9a-f]{64}', receipt_hash) and re.fullmatch(r'[0-9a-f]{64}', log_hash),
                'Invalid retry diagnostic fingerprint')
        stem = name + '.' + receipt_hash
        expected = {
            'receipt': {'path': str(BUILD / 'receipts/history' / (stem + '.json')), 'sha256': receipt_hash},
            'log': {'path': str(BUILD / 'receipts/history' / (stem + '.log')), 'sha256': log_hash}}
        require(row['history'] == expected, 'Retry diagnostic history paths differ')
        histories += [(Path(value['path']), 'retry-history/' + Path(value['path']).name, value['sha256'])
                      for value in expected.values()]
    return set(ledger), histories


def main():
    guard()
    diagnostics = BASE / 'ci-diagnostics'
    donor = BASE / 'ci-donor'
    diagnostics.mkdir(exist_ok=True)
    donor.mkdir(exist_ok=True)
    errors, exported, skipped = [], [], []
    totals = {'donor': 0, 'metadata': 0}
    inventories = {'donor': {}, 'metadata': {}}

    def copy(path, directory, relative, kind, expected_hash=None):
        path = Path(path)
        require(path.is_file() and not path.is_symlink(), 'Only regular files can be exported: ' + str(path))
        value = sha(path)
        require(expected_hash is None or value == expected_hash, 'Export hash differs: ' + str(path))
        size = path.stat().st_size
        budget = MAX_DONOR_BYTES if kind == 'donor' else MAX_METADATA_BYTES
        require(totals[kind] + size <= budget, 'Export byte budget exceeded: ' + kind)
        target = directory / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
        require(sha(target) == value == sha(path), 'Source changed around export: ' + str(path))
        totals[kind] += size
        inventories[kind][relative] = {'sha256': value, 'bytes': size}
        return relative

    # Preserve exact helpers and failure diagnostics even if the build stopped.
    for path in sorted(SCRIPTS.iterdir()):
        if path.is_file() and path.suffix in {'.py', '.json', '.txt'}:
            copy(path, diagnostics, 'helpers/' + path.name, 'metadata')
    workflow = SCRIPTS.parents[1] / 'workflows/base-conservation-validation.yml'
    if workflow.is_file():
        copy(workflow, diagnostics, 'helpers/base-conservation-validation.yml', 'metadata')
    for name in ['ci-prepare.json', 'disk-preflight.json', 'ci-run.json', 'ci-audit.json',
                 'ci-source-replay.json', 'ci-console.log', 'replay-status.json',
                 'full-source-dag-before.json', 'full-source-dag-after.json', 'ci-cache-pin.json']:
        if (BUILD / name).is_file():
            copy(BUILD / name, diagnostics, 'run/' + name, 'metadata')
    bootstrap = BUILD / 'ci-bootstrap'
    if bootstrap.is_dir():
        for path in sorted(bootstrap.rglob('*')):
            if path.is_file() and not path.is_symlink() and path.suffix in {'.json', '.log', '.txt'}:
                copy(path, diagnostics, 'bootstrap/' + path.relative_to(bootstrap).as_posix(), 'metadata')
    spec = json.loads((SCRIPTS / 'expected-sources.json').read_text())
    request_path = SCRIPTS / 'export-request.json'
    request = json.loads(request_path.read_text())
    excluded = set(request['excluded_own_strict_modules']) | set(request['excluded_forced_local_modules'])
    require(set(spec['targets']) == set(request['excluded_own_strict_modules']), 'Owned-target request mismatch')
    require(request['requested_count'] == len(request['requested_modules']) == 590, 'Wrong frozen donor bound')
    checkpoint_path = BUILD / 'replay-status.json'
    retry_modules, retry_histories = retry_diagnostic_evidence(
        json.loads(checkpoint_path.read_text()) if checkpoint_path.is_file() else {})
    for path, relative, digest in retry_histories:
        copy(path, diagnostics, relative, 'metadata', digest)
    for name in sorted(excluded | retry_modules):
        for folder, suffix in [('receipts', '.json'), ('logs', '.log')]:
            path = BUILD / folder / (name + suffix)
            require(name not in retry_modules or path.is_file(), 'Missing current memory retry diagnostic: ' + str(path))
            if path.is_file():
                copy(path, diagnostics, f'diagnostic-only/{folder}/{name}{suffix}', 'metadata')
    try:
        check_sources()
        b = builder()
        nodes = b.closure(spec['targets'])
        affected = b.configure_source_replay(nodes)
        require(affected == set(request['excluded_forced_local_modules']), 'Forced-local exclusion changed')
        current_dag = source_dag(b, nodes)
        before_path = BUILD / 'full-source-dag-before.json'
        require(before_path.is_file() and json.loads(before_path.read_text()) == current_dag,
                'Missing or changed complete source DAG')
        done = validate_ready(b, nodes)
        copy(before_path, donor, 'full-source-dag.json', 'donor')
        copy(request_path, donor, 'export-request.json', 'donor')
        for requested in request['requested_modules']:
            name = requested['module']
            require(name not in excluded and name.startswith('JainFirst.'), 'Forbidden donor module')
            node = nodes[name]
            require(sha(node['source']) == requested['source_sha256']
                    and node['imports'] == requested['imports'], 'Requested inherited source changed: ' + name)
            if name not in done:
                skipped.append({'module': name, 'reason': 'No current complete dependency-ordered CI receipt'})
                continue
            receipt_path = b.RECEIPTS / (name + '.json')
            raw = receipt_path.read_bytes()
            q = json.loads(raw)
            require(q.get('ciExecution') and not q.get('verificationKind'), 'Donor must be a direct CI compiler receipt')
            require(q['source_and_imports_before'] == q['source_and_imports_after'] == b.snapshot(node),
                    'Donor direct inputs changed')
            require(q['compilerDistribution']['lean_binary_sha256'] == BINARY_SHA, 'Donor compiler mismatch')
            require(q['cwd'] == str(REPO) and len(q['artifacts']) == 6, 'Donor cwd/output mismatch')
            command = [str(b.LEAN), '-j1', '-M' + str(b.receipt_memory_mib(name, node, q))]
            command += b.package_options(name, node)
            if q.get('warningAsError'):
                command += ['-DwarningAsError=true']
            command += ['-o', str(node['output']), '-i', str(node['output'].with_suffix('.ilean')),
                        str(node['source'])]
            require(q['command'] == command, 'Unexpected donor compiler command')
            paths = b.outputs(node['output'])
            require(set(q['artifacts']) == {str(p) for p in paths}, 'Unexpected donor output paths')
            module_bytes = sum(p.stat().st_size for p in paths) + receipt_path.stat().st_size + (b.LOGS / (name + '.log')).stat().st_size
            if totals['donor'] + module_bytes > MAX_DONOR_BYTES:
                skipped.append({'module': name, 'reason': 'Bounded donor byte budget'})
                continue
            prefix = 'modules/' + name
            files = {}
            for suffix, path in zip(PARTS, paths):
                relative = prefix + '/artifact' + suffix
                copy(path, donor, relative, 'donor', q['artifacts'][str(path)])
                files[suffix] = {'member': relative, **inventories['donor'][relative]}
            receipt_member = copy(receipt_path, donor, prefix + '/receipt.json', 'donor')
            log_member = copy(b.LOGS / (name + '.log'), donor, prefix + '/compiler.log', 'donor', q['log_sha256'])
            require(receipt_path.read_bytes() == raw and b.local_receipt_current(name, node, False),
                    'Donor changed during packaging')
            exported.append({'module': name, 'source': str(node['source']),
                             'source_sha256': requested['source_sha256'], 'artifacts': files,
                             'receipt': receipt_member, 'log': log_member,
                             'producer_ci': q['ciExecution'], 'local_acceptance': False})
        require(source_dag(b, nodes) == current_dag, 'Source DAG changed while packaging')
    except Exception as error:
        errors.append(str(error))
    run_path = BUILD / 'ci-run.json'
    run = json.loads(run_path.read_text()) if run_path.is_file() else {}
    common = {'schema': 'gexahedron.base-conservation-ci-artifacts/v1',
              'proof_source_commit': SOURCE_HEAD, 'implementation_digest': spec['implementation_digest'],
              'workflow_commit': os.environ['GITHUB_SHA'], 'run_id': os.environ['GITHUB_RUN_ID'],
              'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'], 'compiler_sha256': BINARY_SHA,
              'all11_ci_status': run.get('status', 'incomplete'), 'local_acceptance': False,
              'errors': errors, 'own11_and_affected14_are_diagnostic_only': True,
              'adoption_rule': 'Separate reviewed local adapter only; dependency-ordered exact current direct-import hashes and source-DAG provenance. Never substitute foreign ancestors. All14 remain fresh LOCAL obligations.'}
    write_json(donor / 'manifest.json', {**common, 'kind': 'bounded-inherited-candidates',
               'packaging_status': 'invalid' if errors else 'complete', 'requested_count': 590,
               'exported_count': len(exported), 'exported': exported, 'skipped': skipped,
               'excluded': sorted(excluded), 'total_payload_bytes': totals['donor'],
               'max_payload_bytes': MAX_DONOR_BYTES, 'files': inventories['donor']})
    write_json(diagnostics / 'manifest.json', {**common, 'kind': 'separate-ci-diagnostics',
               'total_payload_bytes': totals['metadata'], 'max_payload_bytes': MAX_METADATA_BYTES,
               'files': inventories['metadata']})
    print(json.dumps({'exported_candidates': len(exported), 'skipped': len(skipped),
                      'bytes': totals, 'errors': errors, 'all11_status': common['all11_ci_status']}, indent=2))
    return 1 if errors else 0


if __name__ == '__main__':
    # Keep both historical artifact contracts unchanged. The new, separately
    # named candidate has a complete hosted gate and its own fail-closed format.
    legacy_code = 1
    try:
        legacy_code = main()
    except Exception as error:
        print(json.dumps({'legacy_packaging_error': str(error)}))
    from package_candidate_evidence import main as package_candidate
    candidate_code = package_candidate()
    raise SystemExit(max(legacy_code, candidate_code))
