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
AUDIT_PARSER_SHA = '5538188eaa9123be05bcfc391436c7b236dc1874f49352c09c6c51405f844544'
PRODUCER = '7818d7777ebb71896a9438ad534393b99573f020'
WORKFLOW_SHA = '7db10179d01803d30d489a1ff90bb7c77ce5255928b16036fd13d8d56c0adc16'
RUN = 48804524643  # Fail closed until the actual activated run is independently bound.
ABI = '46bc52e7df9951794fac271d46a5013a'
SOURCES = {
    "JainFirst.Native.StripAnalysis.ExactFibreGaugeFredholm": "9a7fe8819c4d06f659052a51ae10adcba4e9ac4f2cbaf70b85e5506372abf4a7",
    "JainFirst.Native.StripAnalysis.FibreGaugeTransportedSymbol": "bc26072bebb91c7327668de460a2a74618e893bf4ad5a36c55d18eb5da7b1442",
    "JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrameGauge": "7862349259c0503447b151aa907e290e24a7121e3882490ce7e50f416221d051",
    "JainFirst.Pairwise.NativePrescribedTransportCompletedOperator": "2a743e38d0dbdc8164ebf63ba86d7e16ddd12e246d450ac0078f227a3c81eb0b",
    "JainFirst.Pairwise.NativePrescribedTransportFrameGauge": "d19e36851f62512480863397348562874d2c5deba16f228d6c890a871af6ae25",
    "JainFirst.Pairwise.NativePrescribedTransportGeometryAudit": "95818c99e456a69a9743cdf0312c29787c7f0ac4db30f9250e96600e00714bd1",
    "JainFirst.Pairwise.NativePrescribedTransportHamiltonianGauge": "b29677a2cad8dbef14df3805e65f87c8d2aa81b2ca3821bab237a4d2e8a7e7f2",
    "JainFirst.Pairwise.NativePrescribedTransportNeckAlignment": "19475507e2d1feb04b4718cbbbf9b7f065d7b8b56fda55e8e59b6590b83feb95"
}
CONTROLS = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    ".github/workflows/lean-ci.yml": "e192af5936d91b85dcf5ac3ff03b3aa3d5a708ebc39da7f63db4900d5a357599"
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
    require(isinstance(RUN, int) and RUN > 0 and
        re.fullmatch('[0-9a-f]{40}', PRODUCER) is not None and digest(WORKFLOW_SHA),
        'Pending orchestration/run identity; this prospective verifier is inactive')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', type=Path, default=HERE / f'hosted-run-{RUN}-attempt1')
    parser.add_argument('--git-repo', type=Path, default=HERE.parent / 'regional-readout-source')
    parser.add_argument('--audit-parser', type=Path, default=HERE / 'verify_prescribed_transport_geometry_audit_records.py')
    args = parser.parse_args()
    packet, readable = args.packet, args.packet / 'readable'
    require(sha(args.audit_parser.read_bytes()) == AUDIT_PARSER_SHA, 'Reviewed audit-record parser changed')
    v = SimpleNamespace(
        REVIEWED_SOURCE_COMMIT='65a868c217cfc0bad6a0fb945d2672be57663787',
        COMPILER='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
        DRIVERS={p: h for p, h in CONTROLS.items() if p.startswith('tools/') or p.startswith('.github/')},
        CONFIG={p: h for p, h in CONTROLS.items() if p in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')},
        MANIFEST='ci/lean/contributions/continuation-prescribed-transport-geometry-20261211-6e96.json',
        MANIFEST_SHA='a8adffd7147f03ae3c744b9d9a1586b4d58dffc25fb788ed2c810f446cac8396',
        OWNER='JainFirst.Native.StripAnalysis.ExactFibreGaugeFredholm',
        AUDIT='JainFirst.Pairwise.NativePrescribedTransportGeometryAudit')

    meta = json.loads((packet / 'artifact-api.json').read_bytes())
    archive = (packet / f'prescribed-transport-geometry-readable-{RUN}-1.zip').read_bytes()
    require(len(archive) == meta['size_in_bytes'] and sha(archive) == meta['digest'].removeprefix('sha256:'), 'Original ZIP identity differs')
    require(meta['name'] == 'prescribed-transport-geometry-readable-1' and meta['workflow_run']['id'] == RUN and meta['workflow_run']['head_sha'] == PRODUCER, 'Wrong artifact producer')
    require(meta['workflow_run']['repository_id'] == meta['workflow_run']['head_repository_id'] == 1477884363, 'Wrong artifact repository')
    index = json.loads((readable / 'index.json').read_bytes())
    with zipfile.ZipFile(packet / f'prescribed-transport-geometry-readable-{RUN}-1.zip') as z:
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
    require(runs[0]['path'] == '.github/workflows/prescribed-transport-geometry-reviewed-cache-6e96.yml' and runs[0]['head_branch'] == 'validation/continuation-prescribed-transport-geometry-repair5-6e96', 'Wrong workflow or branch')
    expected_sources = SOURCES
    audit = v.AUDIT
    pins = {**v.DRIVERS, **v.CONFIG, v.MANIFEST: v.MANIFEST_SHA,
        'docs/validation/continuation-prescribed-transport-geometry-6e96/source-promotion/verify_prescribed_transport_geometry_audit_records.py': AUDIT_PARSER_SHA,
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
    require(plan['base'] == plan['comparison_base'] == '87902d293203e075fdf8d377aa7db3c0acc51da7', 'Reviewed comparison base differs')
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
    print(json.dumps({'schema': 'prescribed-transport-geometry-hosted-readable-review/v1',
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
