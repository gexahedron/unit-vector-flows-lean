#!/usr/bin/env python3
"""Verify original hosted text evidence without executing Lean or reading binaries.

This checks the artifact bytes, source pins, fresh receipts, inherited-namespace
mapping, output/import receipt consistency, and actual fresh audit. It does not
claim an independent rehash or replay of hosted compiler binaries/artifacts.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import sys
from types import SimpleNamespace
import json
import os
import re
import stat
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
AUDIT_PARSER_SHA = '66737ede0560f75bf3aa87b2f230e43a2616322293bce1d634dadf1099094da2'
PRODUCER = '36bd2e954ea0bb0a99c764d3eac8e4173e05e2f6'
WORKFLOW_SHA = 'd494cc5744e7c351f31d45287abc860eafc58c063394dd0d86ff69be88bbc06c'
RUN = 48543416483
ABI = '46bc52e7df9951794fac271d46a5013a'
SOURCES = {
    "JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv": "aad157d5e9988e6cbbff2036f45146069b855f554743e7e374f210849772a4ce",
    "JainFirst.Pairwise.NativeSelectedContinuationReadoutDerivativeConjugacy": "33b53522b6740dcaa2a73e0f0f9fde13b7a0c5d69ec6d210e18a4b38965691f3",
    "JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange": "ba615d1ee8b0663dbb54e1e698315d29001c0c893a28178395daba93e3092b7a",
    "JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet": "2e9dc74db2595da2526075b1a1a668ffca832d64eb6f97b7a6b841c6bb4ac9bf",
    "JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry": "280197d5b382295321fe57fe906a7d13a0d4f3d34e08c3c9565f74704e9b87dc",
    "JainFirst.Pairwise.NativeSelectedContinuationReadoutMovingInjective": "f8bd4cff3262f1edace33075634e478fc1f1eb434c7663f4551f1761ab34f9cd",
    "JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty": "b3d080a90137f217a65d20aa3653fd7323d0886a7748267071166ef59d199b55",
    "JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutCompact": "a548f373dc90208b3f71d56d8b736dc2a13b56cb4133fe523c4b2d1846c1ea78",
    "JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutMoving": "2583babada392381f144c0bb7a90a92a6c1fca52c7938b45e6da31bfb01c2a76",
    "JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative": "ff41d2a26e84f29a30545726dc4e09b95391fee0f2c515bbcba0e7d632af5cba",
    "JainFirst.Pairwise.NativeSelectedContinuationReadoutPackageAudit": "3764d98bc551d3dba63a073df44fb0b3c3b02f0e0feabc3602143e22a85dad7a"
}
CONTROLS = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    ".github/workflows/lean-ci.yml": "1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45"
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(value, message):
    if not value:
        raise ValueError(message)

def digest(value):
    return isinstance(value, str) and re.fullmatch('[0-9a-f]{64}', value)

def indexed(rows, key):
    result = {row[key]: row for row in rows}
    require(len(result) == len(rows), 'Duplicate receipt ' + key)
    return result

def canonical(value, absolute=None):
    require(isinstance(value, str) and value and '\\' not in value, 'Malformed path')
    path = PurePosixPath(value)
    require(path.as_posix() == value and '..' not in path.parts, 'Noncanonical path')
    if absolute is not None:
        require(path.is_absolute() is absolute, 'Unexpected path anchoring')
    return path

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', type=Path, default=HERE / f'hosted-run-{RUN}-attempt1')
    parser.add_argument('--git-repo', type=Path, default=HERE.parent / 'regional-readout-source')
    parser.add_argument('--audit-parser', type=Path, default=HERE.parent / 'verify_readout_package_audit_records.py')
    args = parser.parse_args()
    packet, readable = args.packet, args.packet / 'readable'
    require(sha(args.audit_parser.read_bytes()) == AUDIT_PARSER_SHA, 'Reviewed audit-record parser changed')
    v = SimpleNamespace(
        REVIEWED_SOURCE_COMMIT='d80edaa713e4a0dbf202603a4e45513301485960',
        COMPILER='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
        DRIVERS={p: h for p, h in CONTROLS.items() if p.startswith('tools/') or p.startswith('.github/')},
        CONFIG={p: h for p, h in CONTROLS.items() if p in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')},
        MANIFEST='ci/lean/contributions/continuation-readout-geometry-20261210-6e96.json',
        MANIFEST_SHA='072918be75aa85eb0088d0dd75d988eb25bc2225fe521d87e878b87cba829de1',
        OWNER='JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry',
        AUDIT='JainFirst.Pairwise.NativeSelectedContinuationReadoutPackageAudit')

    meta = json.loads((packet / 'artifact-api.json').read_bytes())
    archive = (packet / f'readout-geometry-readable-{RUN}-1.zip').read_bytes()
    require(len(archive) == meta['size_in_bytes'] and sha(archive) == meta['digest'].removeprefix('sha256:'), 'Original ZIP identity differs')
    require(meta['name'] == 'readout-geometry-readable-1' and meta['workflow_run']['id'] == RUN and meta['workflow_run']['head_sha'] == PRODUCER, 'Wrong artifact producer')
    require(meta['workflow_run']['repository_id'] == meta['workflow_run']['head_repository_id'] == 1477884363, 'Wrong artifact repository')
    index = json.loads((readable / 'index.json').read_bytes())
    with zipfile.ZipFile(packet / f'readout-geometry-readable-{RUN}-1.zip') as z:
        names = z.namelist()
        require(len(names) == len(set(names)) and set(names) == set(index['files']) | {'index.json'}, 'ZIP member inventory differs')
        for item in z.infolist():
            path = canonical(item.filename, False)
            require(not path.is_absolute() and '..' not in path.parts and not stat.S_ISLNK(item.external_attr >> 16), 'Unsafe ZIP member')
            contents = (readable / item.filename).read_bytes()
            require(contents == z.read(item.filename), 'Materialized file differs from original ZIP')
            if item.filename != 'index.json':
                expected = index['files'][item.filename]
                require(len(contents) == expected['bytes'] and sha(contents) == expected['sha256'], 'Copied file inventory differs')
    producer = index['producer']
    require(producer == {'GITHUB_EVENT_NAME': 'push', 'GITHUB_REPOSITORY': 'gexahedron/unit-vector-flows-lean',
        'GITHUB_RUN_ATTEMPT': '1', 'GITHUB_RUN_ID': str(RUN), 'GITHUB_SHA': PRODUCER,
        'GITHUB_WORKFLOW_SHA': PRODUCER}, 'Wrong readable producer identity')
    require(index['source_commit'] == v.REVIEWED_SOURCE_COMMIT and len(index['new_consumer_runs']) == 1, 'Wrong consumer source/run')
    require(sha((packet / 'workflow.yml').read_bytes()) == WORKFLOW_SHA, 'Reviewed workflow bytes differ')
    original_api = json.loads((packet / 'run-api.json').read_bytes())
    runs = [original_api] if original_api.get('id') == RUN else []
    require(len(runs) == 1 and runs[0]['head_sha'] == PRODUCER and runs[0]['run_attempt'] == 1 and runs[0]['event'] == 'push', 'Original API producer disagrees')
    require(runs[0]['path'] == '.github/workflows/readout-geometry-reviewed-cache-6e96.yml' and runs[0]['head_branch'] == 'validation/continuation-readout-geometry-6e96', 'Wrong workflow or branch')
    expected_sources = SOURCES
    audit = v.AUDIT
    pins = {**v.DRIVERS, **v.CONFIG, v.MANIFEST: v.MANIFEST_SHA,
        **{m.replace('.', '/') + '.lean': h for m, h in expected_sources.items()}}
    for path, expected in pins.items():
        data = subprocess.check_output(['git', 'show', v.REVIEWED_SOURCE_COMMIT + ':' + path], cwd=args.git_repo,
            env={**os.environ, 'GIT_NO_LAZY_FETCH': '1', 'GIT_OPTIONAL_LOCKS': '0'})
        require(sha(data) == expected, 'Immutable proof/control pin differs: ' + path)
        copied = readable / ('pins' if path in v.CONFIG else 'source') / path
        if copied.is_file():
            require(copied.read_bytes() == data, 'Hosted source copy differs: ' + path)
    manifest = json.loads((readable / 'source' / v.MANIFEST).read_bytes())
    require(sorted(manifest['roots']) == sorted(set(expected_sources) - {audit}) and manifest['audits'] == [audit], 'Wrong contribution scope')
    plan, summary, strict, inherited = [json.loads((readable / 'run' / name).read_bytes()) for name in
        ['plan.json', 'summary.json', 'strict-results.json', 'strict-inherited.json']]
    require(summary['plan'] == plan and plan['source_commit'] == v.REVIEWED_SOURCE_COMMIT and
        plan['roots'] == sorted(expected_sources) and plan['audits'] == [audit] and plan['source_sha256'] == expected_sources and
        plan['action'] == manifest['action'] and plan['whole_project'] is False, 'Plan/source scope differs')
    require(plan['base'] == plan['comparison_base'] == 'bafbb7041cf621f8706aff4da529167d7fa29ca5', 'Reviewed comparison base differs')
    require(summary['status'] == 'strict-roots-passed-review-required' and summary['exit_code'] == 0, 'Fresh gate did not pass')
    require(summary['identity']['compiler_sha256'] == v.COMPILER and summary['identity']['configuration'] == v.CONFIG and
        summary['identity']['platform'] == 'Linux' and summary['identity']['architecture'] == 'x86_64', 'Compiler/config identity differs')
    require(strict['acceptance'] == 'compiler-results-only-independent-audit-review-required' and strict['audits'] == [audit], 'Strict receipt scope differs')
    require(inherited['acceptance'] == 'dependency-progress-only' and inherited['inputs_stable'] is True and inherited['owned_roots'] == plan['roots'], 'Inherited namespace provenance differs')
    records = indexed(strict['records'], 'module')
    require(set(records) == set(expected_sources), 'Missing/extra fresh roots')
    source_arg = canonical(records[v.OWNER]['command'][-1], True)
    repo = source_arg.parents[len(v.OWNER.split('.')) - 1]
    run = repo / canonical(index['new_consumer_runs'][0], False)
    fresh = run / 'strict'
    require(re.fullmatch(r'\.lean-ci/runs/[0-9]+', index['new_consumer_runs'][0]), 'Malformed original run path')
    owned = [PurePosixPath(*m.split('.')) for m in expected_sources]
    borrowed = inherited['borrowed']
    for target, row in borrowed.items():
        relative = canonical(target, True).relative_to(fresh)
        require(not any(relative.parent == stem.parent and relative.name.startswith(stem.name + '.') for stem in owned), 'Borrowed owned root')
        require(canonical(row['source'], True).relative_to(repo / '.lake/build/lib/lean') == relative and digest(row['sha256']), 'Malformed inherited mapping')
    all_outputs, reviewed_records = {}, []
    for module, row in records.items():
        require(row['status'] == 'passed' and row['exit_code'] == 0 and row['inputs_stable'] is True and
            row['compiler_sha256'] == v.COMPILER and row['source_sha256'] == expected_sources[module], 'Failed fresh root: ' + module)
        destination = fresh.joinpath(*module.split('.'))
        arguments = ['-DwarningAsError=true', '-j1', '-M10000', '-o', str(destination.with_suffix('.olean')),
            '-i', str(destination.with_suffix('.ilean')), str(repo / (module.replace('.', '/') + '.lean'))]
        require(row['command'][1:] == row['compiler_command'][1:] == arguments, 'Fresh compiler flags differ')
        require(row['command'][0] == str(repo / '.lean-ci/toolchains' / ABI / 'bin/lean') and
            row['compiler_command'][0] == '/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean', 'Unexpected gate/compiler path')
        require(sha((readable / 'run/logs' / (module + '.log')).read_bytes()) == row['log_sha256'], 'Fresh log bytes differ')
        output_rows = row['outputs_sha256']
        required_outputs = {str(destination.with_suffix(ext).relative_to(run)) for ext in ['.olean', '.ilean']}
        require(required_outputs <= set(output_rows), 'Missing native fresh output receipts')
        for path, value in output_rows.items():
            output = run / canonical(path, False)
            require(output.parent == destination.parent and output.name.startswith(destination.name + '.') and digest(value), 'Malformed fresh output receipt')
            all_outputs[str(output)] = value
        reviewed_records.append({'module': module, 'status': row['status'], 'log_sha256': row['log_sha256'],
            'outputs_sha256': output_rows, 'import_receipt_count': len(row['imports_sha256']), 'elapsed_seconds': row['elapsed_seconds']})
    all_imports = {}
    for module, row in records.items():
        require(row['imports_sha256'], 'Missing imported-artifact receipts')
        for path, value in row['imports_sha256'].items():
            canonical(path, True)
            require(digest(value) and (path not in all_imports or all_imports[path] == value), 'Imports changed between roots')
            all_imports[path] = value
            if path in borrowed:
                require(borrowed[path]['sha256'] == value, 'Inherited/import receipt disagreement')
            elif path in all_outputs:
                require(all_outputs[path] == value, 'Owned fresh output/import disagreement')
            else:
                require(not path.startswith(str(repo / '.lake/build/lib/lean') + '/') and
                    not path.startswith(str(fresh) + '/'), 'Unrecorded project import')
        if module == audit:
            for owner in set(expected_sources) - {audit}:
                require(str(fresh.joinpath(*owner.split('.')).with_suffix('.olean')) in row['imports_sha256'],
                    'Audit did not import a freshly compiled owner: ' + owner)
    audit_source = readable / 'source' / (audit.replace('.', '/') + '.lean')
    audit_log = readable / 'run/logs' / (audit + '.log')
    actual = json.loads(subprocess.check_output([sys.executable, str(args.audit_parser),
        '--audit-source', str(audit_source), '--log', str(audit_log)],
        env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'}))
    require(actual['status'] == 'PASS-audit-record-consistency', 'Audit record parser did not pass')
    print(json.dumps({'schema': 'readout-geometry-hosted-readable-review/v1',
        'status': 'PASS-readable-receipt-and-audit-record-consistency-mathematical-review-required',
        'producer_commit': PRODUCER, 'run_id': RUN, 'attempt': 1, 'source_commit': v.REVIEWED_SOURCE_COMMIT,
        'source_sha256': expected_sources, 'artifact_id': meta['id'], 'artifact_zip_sha256': sha(archive),
        'workflow_sha256': WORKFLOW_SHA, 'audit_parser_sha256': AUDIT_PARSER_SHA, 'original_copied_file_count': len(index['files']),
        'receipt_sha256': {name: sha((readable / 'run' / name).read_bytes()) for name in
            ['plan.json', 'summary.json', 'strict-results.json', 'strict-inherited.json']},
        'fresh_records': reviewed_records, 'audit': actual, 'inherited_mapping_count': len(borrowed),
        'distinct_import_receipt_count': len(all_imports), 'pinned_controllers': v.DRIVERS,
        'compiler_sha256': v.COMPILER, 'original_action_status': 'Open',
        'qualification': 'Original small ZIP and every copied text file were independently rehashed. Hosted original receipts report fresh output/import hashes and stable inputs; those binary bytes were not downloaded or independently replayed. Full rendered mathematical contracts still require independent review. No Lean/Lake/compiler/cache mutation was performed by this verifier.'}, indent=2, sort_keys=True))

if __name__ == '__main__':
    main()
