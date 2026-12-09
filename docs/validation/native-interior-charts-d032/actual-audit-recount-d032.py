#!/usr/bin/env python3
"""Independently bind and recount actual d032 audit data; never decide mathematics."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zipfile

PROOF = 'e0c40ba3bd9495f53750c074550e77c5d20307a0'
INTEGRATION = 'a00ab7760efa6ae715e366a0757c2ba2f44e5018'
BASE = '53cb74c56ca869acc0db338fcf8856d998e4b278'
ORIGINAL = 'b7e3f4be580b0e0d5ffbffddb8a4495224da2ecd'
ACTION = 'ordinary-low-dimensional-compactification--boundary-interior-charts'
PREFIX = 'JainFirst.Unconditional.NativeInteriorCharts.'
AUDIT = PREFIX + 'AuditD032'
STD3 = {'propext', 'Classical.choice', 'Quot.sound'}
REPORT_SHA = '12cae7180239824493e7c83abb0116738efc71b6134502338daf4b8dbac3ebd5'
ZIP_SHA = '5682c8cc91fc38fb4d98608f803addcac1b4462bfecb44eac92a42d166584040'
INVENTORY_SHA = '84ceff583cf0289be1aeab2c8f48f43c994c3cc55107fba0ecc3d0418f62c243'
PAPER = 'paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex'
PAPER_SHA = 'f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def unique(pairs):
    result = {}
    for key, value in pairs:
        assert key not in result, ('duplicate JSON key', key)
        result[key] = value
    return result


def js(raw):
    return json.loads(raw, object_pairs_hook=unique)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--evidence', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert not args.output.exists(), 'Do not overwrite an independent observation'

    def git(*words):
        return subprocess.check_output(['git', *words], cwd=args.repo)

    def source(commit, path):
        return git('show', commit + ':' + path)

    report_raw = (args.evidence / 'checker-report.json').read_bytes()
    assert sha(report_raw) == REPORT_SHA
    report = js(report_raw)
    assert report['status'] == 'evidence-verified-review-required'
    assert report['mathematical_acceptance'] is False
    assert (report['proof_head'], report['source_commit'], report['integration_base']) == (PROOF, INTEGRATION, BASE)
    assert (report['official_run']['id'], report['official_run']['attempt'], report['artifact']['id']) == (48373133683, 1, 16327771620)
    archive = args.evidence / 'original-artifact.zip'
    with archive.open('rb') as stream:
        actual_zip_sha = hashlib.file_digest(stream, 'sha256').hexdigest()
    assert archive.stat().st_size == 11379747 and actual_zip_sha == ZIP_SHA
    with zipfile.ZipFile(archive) as zipped:
        manifest_raw = zipped.read('manifest.json')
    assert manifest_raw == (args.evidence / 'manifest.json').read_bytes()
    manifest = js(manifest_raw)
    assert manifest['source_commit'] == INTEGRATION
    assert manifest['producer']['PR_HEAD_SHA'] == PROOF

    names = ['audit-public-types.json', 'audit-contract-bodies.json',
             'audit-declarations.jsonl', 'audit-origins.json', 'audit.log.gz']
    files, raw_files = {}, {}
    for name in names:
        raw = (args.evidence / 'readable' / name).read_bytes()
        files[name] = {'bytes': len(raw), 'sha256': sha(raw)}
        assert files[name] == report['readable_files'][name]
        raw_files[name] = raw
    raw_audit = gzip.decompress(raw_files['audit.log.gz'])
    member = 'run/logs/' + AUDIT + '.log'
    raw_binding = {'bytes': len(raw_audit), 'sha256': sha(raw_audit)}
    assert raw_binding == manifest['files'][member]
    assert raw_binding['sha256'] == report['gzip_storage']['audit.log.gz']['uncompressed_sha256']
    assert len(raw_audit) == report['gzip_storage']['audit.log.gz']['uncompressed_bytes']
    rows = {tag: [] for tag in ['PUBLIC', 'CONTRACT', 'AXIOMS', 'ORIGIN', 'TOTAL']}
    for line in raw_audit.decode().splitlines():
        match = re.fullmatch(r'NATIVE_INTERIOR_D032_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (\{.*\})', line)
        assert match, ('unexpected or partial actual audit line', line[:120])
        rows[match[1]].append(js(match[2]))
    assert [len(rows[tag]) for tag in rows] == [48, 18, 252, 18, 1]
    assert rows['PUBLIC'] == js(raw_files['audit-public-types.json'])
    assert rows['CONTRACT'] == js(raw_files['audit-contract-bodies.json'])
    assert rows['AXIOMS'] == [js(line) for line in raw_files['audit-declarations.jsonl'].splitlines()]
    exported_origins = js(raw_files['audit-origins.json'])
    assert rows['ORIGIN'] == exported_origins['origins'] and rows['TOTAL'][0] == exported_origins['total']

    inventory_raw = source(PROOF, 'docs/validation/native-interior-charts-d032/audit-inventory-d032.json')
    assert sha(inventory_raw) == INVENTORY_SHA
    inventory = js(inventory_raw)
    expected = {row['name']: row for row in inventory['required_public_heads']}
    declarations = {row['name']: row for row in rows['AXIOMS']}
    public = {row['name']: row for row in rows['PUBLIC']}
    bodies = {row['name']: row for row in rows['CONTRACT']}
    origins = {row['module']: row for row in rows['ORIGIN']}
    assert len(declarations) == 252 and len(public) == 48 and len(bodies) == 18 and len(origins) == 18
    assert set(public) == set(expected)
    assert set(bodies) == set(inventory['expanded_contract_bodies'])
    assert set(origins) == set(inventory['implementation_origins'])
    instances = set(inventory['expanded_instance_proof_bodies'])
    assert instances == {PREFIX + tail for tail in ['baseLocalFullnessManifold', 'baseLocalFullnessExponent', 'bo4BridgeFour']}
    type_bindings, body_bindings = {}, {}
    for name, row in public.items():
        declaration, wanted = declarations[name], expected[name]
        assert row['module'] == declaration['module'] == wanted['module']
        assert row['kind'] == declaration['kind'] == wanted['kind']
        assert row['type_fingerprint'] == declaration['type_fingerprint']
        assert declaration['required_public'] is True and declaration['exported'] is True and declaration['private'] is False
        assert row['type'].strip() and '⋯' not in row['type']
        type_bindings[name] = {'module': row['module'], 'kind': row['kind'],
                               'bytes': len(row['type'].encode()), 'sha256': sha(row['type'].encode()),
                               'type_fingerprint': row['type_fingerprint']}
    for name, row in bodies.items():
        assert row['module'] == expected[name]['module']
        assert row['kind'] == ('theorem' if name in instances else 'definition')
        assert row['body_kind'] == ('instance_proof' if name in instances else 'definition')
        assert row['body'].strip() and '⋯' not in row['body']
        body_bindings[name] = {'module': row['module'], 'kind': row['kind'], 'body_kind': row['body_kind'],
                               'bytes': len(row['body'].encode()), 'sha256': sha(row['body'].encode()),
                               'body_fingerprint': row['body_fingerprint']}
    for row in declarations.values():
        assert row['module'] in origins
        assert row['required_public'] == (row['name'] in expected)
        assert len(row['axioms']) == len(set(row['axioms'])) and set(row['axioms']) <= STD3

    def counts(selected):
        required = [row for row in selected if row['required_public']]
        kinds = Counter(row['kind'] for row in required)
        return {'declarations': len(selected), 'private': sum(row['private'] for row in selected),
                'exported': sum(row['exported'] for row in selected), 'required_public': len(required),
                'required_theorems': kinds['theorem'], 'required_definitions': kinds['definition'],
                'required_inductives': kinds['inductive'], 'required_constructors': kinds['constructor'],
                'distinct_axioms': sorted(set().union(*(set(row['axioms']) for row in selected)))}

    per_origin = {}
    for origin, row in origins.items():
        observed = counts([entry for entry in declarations.values() if entry['module'] == origin])
        assert {key: sorted(row[key]) if key == 'distinct_axioms' else row[key] for key in observed} == observed
        per_origin[origin] = observed
    total = counts(list(declarations.values()))
    final = rows['TOTAL'][0]
    assert {key: sorted(final[key]) if key == 'distinct_axioms' else final[key] for key in total} == total
    assert total == report['exhaustive_audit']['totals'] == exported_origins['independently_counted']
    assert (total['declarations'], total['private'], total['exported'], total['required_public'],
            total['required_theorems'], total['required_definitions'], total['required_inductives'], total['required_constructors']) == (252,157,95,48,31,15,1,1)
    assert final['expanded_contract_bodies'] == 18 and final['expanded_definition_bodies'] == 15 and final['expanded_instance_proof_bodies'] == 3
    assert set(final['allowed_axioms']) == STD3

    head = git('rev-parse', 'HEAD').decode().strip()
    def node(commit):
        return next(row for row in js(source(commit, 'blueprint/milestones.json'))['nodes'] if row['id'] == ACTION)
    original, compiled, current = node(ORIGINAL), node(INTEGRATION), node(head)
    fields = ['id', 'statement', 'assumptions', 'needs']
    assert all(original[key] == compiled[key] == current[key] for key in fields)
    paper = source(PROOF, PAPER)
    assert sha(paper) == PAPER_SHA and source(INTEGRATION, PAPER) == paper and source(head, PAPER) == paper
    current_nodes = {row['id']: row for row in js(source(head, 'blueprint/milestones.json'))['nodes']}
    result = {'schema': 'native-interior-d032-actual-audit-independent-recount/v1',
              'status': 'actual-audit-data-verified', 'automatic_mathematical_acceptance': False,
              'human_mathematical_review': 'actual-mathematical-review-d032.md',
              'reviewer': 'math_scout; no mathematical implementation or AuditD032 authorship',
              'script_sha256': sha(Path(__file__).read_bytes()), 'review_checkout': head,
              'producer': {'run': 48373133683, 'attempt': 1, 'artifact': 16327771620,
                           'proof_head': PROOF, 'integration': INTEGRATION, 'integration_base': BASE,
                           'zip_bytes': archive.stat().st_size, 'zip_sha256': actual_zip_sha,
                           'manifest_sha256': sha(manifest_raw), 'checker_report_sha256': REPORT_SHA},
              'actual_files': files, 'complete_original_audit_log': raw_binding,
              'original_audit_member': member, 'actual_raw_row_counts': {key: len(value) for key,value in rows.items()},
              'public_inventory_sha256': INVENTORY_SHA, 'independent_totals': total,
              'independent_origins': per_origin, 'public_type_bindings': type_bindings,
              'contract_body_bindings': body_bindings, 'actual_kernel_kinds': dict(sorted(Counter(row['kind'] for row in declarations.values()).items())),
              'raw_audit_equals_all_readable_exports': True, 'all_required_types_and_bodies_complete': True,
              'all_recursive_axioms_within_std3': True, 'all_original_contract_fields_preserved': True,
              'original_action': {key: original[key] for key in fields},
              'original_prerequisite_statuses_at_review': {key: current_nodes[key]['status'] for key in original['needs']},
              'manuscript': {'path': PAPER, 'sha256': PAPER_SHA, 'proof_integration_and_review_checkout_equal': True},
              'scope': 'Actual authenticated emitted audit data and original contract binding. The independent human mathematical assessment of all 48 complete types and 18 complete bodies is recorded separately; this script never invokes Lean or automatically accepts mathematics.'}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'output': str(args.output), 'sha256': sha(args.output.read_bytes()), 'bytes': args.output.stat().st_size,
                      'actual_origins': len(origins), 'actual_declarations': len(declarations), 'actual_public_heads': len(public), 'actual_contract_bodies': len(bodies)}))


if __name__ == '__main__':
    main()
