#!/usr/bin/env python3
"""Compare the actual final blueprint with the immutable current-main baseline.

Read-only integration review: no Lean, builder, network request, Git mutation,
status edit or mathematical acceptance. Only an independently pinned target
metadata delta is admitted. The complete page and complete SVG are compared.
"""
from __future__ import annotations

import argparse
from collections import Counter
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import xml.etree.ElementTree as ET

BASELINE = '9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec'
BLUEPRINT_TREE = 'a1e545c4f80eb74580b91b370fd9194ecf1659c3'
PROOF = '464dd537240853d278e3bb76c383ebbff0ecc14e'
TARGET = 'continuation-maps--breaking-injectivity'
ORIGINAL_NODE_SHA = '3f633d823754d9264ac91f4702e0b83522634e514f43b3d04d8ab0d59e3842c1'
OWN_KEY = 'continuationInjectivityEa06'
APPROVED_DELTA_SHA = '12c84557e50813dcf20903a3bedc05e6c6730ea511a182f84f41cc35727d23d4'
ACCEPTANCE_MD = 'docs/validation/continuation-injectivity-ea06/hosted-48474703915-attempt-2/original-contract-acceptance.md'
ACCEPTANCE_MD_SHA = '50ae7a4334787477a8fec3422bf2f2ac183ab1bdc55460c20d9bb214882902f1'
CONDITIONS = [
    'continuation-maps--breaking-coherent-corrections',
    'continuation-maps--breaking-phase-slice',
]
NEEDS = CONDITIONS + [
    'continuation-maps--breaking-smooth-recovery',
    'continuation-maps--breaking-physical-jets',
]
ALLOWED_NODE_FIELDS = {'status', 'conditionalOn', 'files', 'evidence'}
OWN_PREFIX = 'JainFirst/Unconditional/ContinuationInjectivity/'
OWN_SOURCES = {
    'Alignment': '8e23f9d121d65ff8327c67fddc9ff0f0262569ff2940f4925999481c80c23bf5',
    'RetainedAlignment': '181ba8774fb0fcbea70b26ff825bb46aaacce0071e17ac23c0c7586065b00c49',
    'PhysicalMaps': 'da27456867d135c455ee289cc36234e637c61fb303e5488f734b137bdf737fd2',
    'Injectivity': '4849ee3f85b33bb68613632cda8f180786a7232d3776a09da81c1b278526d933',
    'ManifoldShiftIntegral': '38a72f3d8cf7b0658addfa1af2befa6bfb59b954d9ac36a3b8ce34010adc24b8',
    'PhaseKernel': '7e9be697692cc50c417ba56de535cb049b56ec2a0fc748840e282c3af43f0ebe',
    'ReferenceDerivative': 'b0362bcef2c7cfde5cc8003863ee0af826a10ef6ed6d7d15a068f5e1575ef6e1',
    'KernelPhase': '0d7b2f314b689e7c44796aa79e639fef2799f63a98497e6bff4de44ee8e9f5fb',
    'SameReference': '7d8b8c30ceaa5a49eaba537abfb29f8a96a55448238583e9edcf44c8e9ae0a5e',
    'RetainedInjectivity': '50aaf84bb4798b0590a03653eed4395994954a18e0f52e9ef8ada46b0a924186',
    'RetainedFamilies': '96edf03684c5728e7172c61bb9cd1b6526aa8c9481eba7ef53df703f215afeb2',
    'Paper': '11823fc90d85d7f14b3fa43d5895917c13181f101c8eefe879787b377d82fe75',
    'Audit': '4d5293df3690dceea2fb50740698407f7fffd64c0e9f6307c57edefd38a3fd70',
}
OWN_SOURCES = {OWN_PREFIX + name + '.lean': value for name, value in OWN_SOURCES.items()}
CONTROLS = (
    'AGENTS.md', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
    'tools/lean/ci.py', 'tools/lean/lean_gate.py', 'tools/lean/local_ci.py',
    'blueprint/build.py', 'blueprint/template.html', 'blueprint/archive_template.html',
    'blueprint/organized_layout.py', 'blueprint/math-references.json',
    'blueprint/archived.json', 'blueprint/frozen.json', 'blueprint/frozen.lock.json',
    'blueprint/frozen_layout.json', 'blueprint/layout_areas.json',
    'blueprint/atomic/manifest.json', 'blueprint/atomic/coverage.json',
    'blueprint/atomic/decisions.json', 'blueprint/atomic/before-milestones.json',
    'blueprint/atomic/before-math-references.json',
    'blueprint/pruning/manifest.json', 'blueprint/pruning/catalogue.json',
    'blueprint/pruning/decisions.json', 'blueprint/pruning/before-milestones.json',
    'blueprint/archived.html', 'blueprint/bundled.html',
    'paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex',
    'paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf',
)
SVG_NS = 'http://www.w3.org/2000/svg'
XLINK_NS = 'http://www.w3.org/1999/xlink'
ET.register_namespace('', SVG_NS)
ET.register_namespace('xlink', XLINK_NS)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True).encode('utf-8')


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'Duplicate JSON key: ' + key)
        result[key] = value
    return result


def parse(data):
    return json.loads(data, object_pairs_hook=unique_object)


def git(repository, *args):
    environment = dict(os.environ, GIT_OPTIONAL_LOCKS='0',
                       GIT_NO_REPLACE_OBJECTS='1', GIT_NO_LAZY_FETCH='1')
    return subprocess.check_output(
        ['git', '--no-replace-objects', '-C', str(repository), *args],
        env=environment, stderr=subprocess.PIPE)


def safe_relative(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and '..' not in p.parts and str(p) == name,
            'Noncanonical repository path: ' + name)
    return p


def read_working(repository, name):
    safe_relative(name)
    p = repository / name
    require(p.is_file() and not p.is_symlink(), 'Missing/nonregular input: ' + name)
    require(p.resolve().is_relative_to(repository), 'Input leaves checkout: ' + name)
    return p.read_bytes()


def nodes_by_id(data):
    nodes = data['nodes']
    require(isinstance(nodes, list), 'Expected node array')
    result = {node['id']: node for node in nodes}
    require(len(result) == len(nodes) and TARGET in result, 'Duplicate/missing node')
    return result


def node_digest(node):
    generated = {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
    return sha(canonical({k: v for k, v in node.items() if k not in generated}))


def replace_target(data, target):
    result = copy.deepcopy(data)
    indexes = [i for i, n in enumerate(result['nodes']) if n['id'] == TARGET]
    require(len(indexes) == 1, 'Target not unique')
    result['nodes'][indexes[0]] = copy.deepcopy(target)
    return result


def payload(page):
    text = page.decode('utf-8')
    marker = 'const data = '
    require(text.count(marker) == 1, 'Expected one embedded payload')
    start = text.index(marker) + len(marker)
    data, used = json.JSONDecoder(object_pairs_hook=unique_object).raw_decode(text[start:])
    require(text[start + used:].startswith(';\nconst nodes = '), 'Unexpected payload boundary')
    instant = data['meta']['generated']
    require(isinstance(instant, str), 'Missing generated timestamp')
    parsed = datetime.datetime.fromisoformat(instant)
    require(parsed.tzinfo is not None and parsed.utcoffset() == datetime.timedelta(0),
            'Expected explicit UTC generated timestamp')
    return data


def legend(data):
    labels = {'proved': 'Formalized', 'partial': 'Partial',
              'open': 'Open', 'conditional': 'Conditional'}
    counts = Counter(node['status'] for node in data['nodes'])
    text = '\n'.join(
        f'    <span><i class="key {status}"></i>{label} ({counts[status]})</span>'
        for status, label in labels.items() if counts[status])
    by_id = nodes_by_id(data)
    eligible = sum(node['status'] == 'open' and
                   all(by_id[d]['status'] == 'proved' for d in node['needs'])
                   for node in data['nodes'])
    if eligible:
        text += ('\n    <span><i class="key inputs-formalized"></i>'
                 f'Open with formalized inputs ({eligible})</span>')
    return text


def render_expected(template, data, svg):
    for marker in ['/*BLUEPRINT_DATA*/', '<!--BLUEPRINT_DAG-->', '<!--BLUEPRINT_LEGEND-->']:
        require(template.count(marker) == 1, 'Ambiguous template marker: ' + marker)
    result = template.replace('/*BLUEPRINT_DATA*/',
                              json.dumps(data, ensure_ascii=False).replace('<', '\\u003c'))
    result = result.replace('<!--BLUEPRINT_DAG-->', svg)
    return result.replace('<!--BLUEPRINT_LEGEND-->', legend(data)).encode('utf-8')


def expected_svg(old_svg, target):
    root = ET.fromstring(old_svg)
    require((ET.tostring(root, encoding='unicode') + '\n').encode() == old_svg,
            'Baseline SVG does not have the pinned renderer serialization')
    groups = [n for n in root.iter('{' + SVG_NS + '}g')
              if n.get('id') == 'node-' + TARGET]
    require(len(groups) == 1, 'Target SVG group not unique')
    group = groups[0]
    require(group.get('class') == 'node' and group.get('data-inputs-formalized') == 'false',
            'Unexpected original target SVG state')
    shapes = [n for n in group.iter()
              if n.tag in {'{' + SVG_NS + '}' + t for t in ['ellipse', 'polygon', 'path']}]
    require(shapes, 'Target SVG has no shape')
    for shape in shapes:
        require(shape.get('fill') == '#ffffff' and shape.get('stroke') == '#777777'
                and shape.get('stroke-width') == '1', 'Unexpected original target style')
        shape.set('fill', '#e5d9f2')
        shape.set('stroke', '#8a6ba6')
    links = list(group.iter('{' + SVG_NS + '}a'))
    require(links, 'Target SVG has no link')
    before = f"{target['title']} — Open · {target['paperLabel']}"
    after = f"{target['title']} — Conditional · {target['paperLabel']}"
    for link in links:
        require(link.get('{' + XLINK_NS + '}title') == before, 'Unexpected target tooltip')
        link.set('{' + XLINK_NS + '}title', after)
    return (ET.tostring(root, encoding='unicode') + '\n').encode('utf-8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--git-objects', type=Path, required=True)
    parser.add_argument('--approved-delta', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    repository = args.repository.resolve()
    objects = args.git_objects.resolve()
    output = args.output.resolve()
    require(not output.exists() and not output.is_relative_to(repository)
            and not output.is_relative_to(objects), 'Receipt must be new and outside compared stores')
    approved_path = args.approved_delta.resolve()
    require(approved_path.is_file() and not approved_path.is_symlink(), 'Missing approved delta')
    approved_raw = approved_path.read_bytes()
    require(len(APPROVED_DELTA_SHA) == 64 and sha(approved_raw) == APPROVED_DELTA_SHA,
            'Approved metadata delta is not independently pinned')
    approved = parse(approved_raw)
    require(set(approved) == {'target', 'targetReview', 'catalogueEvidence',
                              'auditEvidence', 'evidenceFiles'}, 'Unexpected approved delta fields')
    script = Path(__file__).resolve()
    script_sha = sha(script.read_bytes())
    require(git(objects, 'rev-parse', BASELINE + ':blueprint').decode().strip() == BLUEPRINT_TREE,
            'Wrong immutable current-main blueprint')
    original_head = git(repository, 'rev-parse', 'HEAD').decode().strip()
    read_hashes = {}
    files = {}

    def read(name):
        data = read_working(repository, name)
        value = sha(data)
        require(name not in read_hashes or read_hashes[name] == value,
                'Input changed between reads: ' + name)
        read_hashes[name] = value
        return data

    def old(name):
        return git(objects, 'show', BASELINE + ':' + name)

    for name in CONTROLS:
        before, after = old(name), read(name)
        require(before == after, 'Peer control, source, history, page or manuscript changed: ' + name)
        files[name] = {'bytes': len(after), 'sha256': sha(after), 'comparison': 'exact bytes'}
    require(sha(read(ACCEPTANCE_MD)) == ACCEPTANCE_MD_SHA, 'Independent semantic acceptance note changed')
    for name, expected in OWN_SOURCES.items():
        require(sha(read(name)) == expected and
                sha(git(objects, 'show', PROOF + ':' + name)) == expected,
                'Accepted owned proof source changed: ' + name)

    milestones_name = 'blueprint/milestones.json'
    before_raw, after_raw = old(milestones_name), read(milestones_name)
    before, after = parse(before_raw), parse(after_raw)
    before_nodes, after_nodes = nodes_by_id(before), nodes_by_id(after)
    original, target = before_nodes[TARGET], approved['target']
    require(node_digest(original) == ORIGINAL_NODE_SHA and original['status'] == 'open'
            and original['needs'] == NEEDS, 'Original action changed or was pruned')
    require(set(target) - set(original) == {'conditionalOn'}
            and not (set(original) - set(target)), 'Unexpected target field addition/deletion')
    require({k: v for k, v in target.items() if k not in ALLOWED_NODE_FIELDS}
            == {k: v for k, v in original.items() if k not in ALLOWED_NODE_FIELDS},
            'Original statement, assumptions, witnesses or needs changed')
    require(target['status'] == 'conditional', 'Target is not Conditional')
    require([x['node'] for x in target['conditionalOn']] == CONDITIONS
            and all(set(x) == {'node', 'hypothesis'} and x['hypothesis'].strip()
                    for x in target['conditionalOn']), 'Wrong original conditional premises')
    require(target['files'][:len(original['files'])] == original['files']
            and len(target['files']) == len(original['files']) + 13
            and len(set(target['files'])) == len(target['files'])
            and set(target['files'][len(original['files']):]) == set(OWN_SOURCES),
            'Original citations or exact thirteen owned sources changed')
    require(isinstance(target['evidence'], str) and target['evidence'].strip(), 'Missing target evidence')
    require(after == replace_target(before, target), 'Other raw action or metadata changed')
    counts_before = Counter(n['status'] for n in before['nodes'])
    counts_after = Counter(n['status'] for n in after['nodes'])
    expected_counts = counts_before.copy()
    expected_counts['open'] -= 1
    expected_counts['conditional'] += 1
    require(counts_after == expected_counts, 'Unexpected status count delta')
    require(len(after['nodes']) == 751 and sum(len(n['needs']) for n in after['nodes']) == 2008,
            'Frozen current-main graph count changed')

    catalogue_name = 'blueprint/atomic/catalogue.json'
    old_catalogue, catalogue = parse(old(catalogue_name)), parse(read(catalogue_name))
    require(nodes_by_id(old_catalogue)[TARGET] == original, 'Catalogue original target differs')
    expected_catalogue = replace_target(old_catalogue, target)
    require(OWN_KEY not in expected_catalogue['sourceEvidence'], 'Owned catalogue key already exists')
    expected_catalogue['sourceEvidence'][OWN_KEY] = approved['catalogueEvidence']
    require(catalogue == expected_catalogue, 'Unrelated catalogue record or source evidence changed')

    audit_name = 'blueprint/evidence/complete-source-audit.json'
    old_audit, audit = parse(old(audit_name)), parse(read(audit_name))
    old_review, target_review = old_audit['activeContracts'][TARGET], approved['targetReview']
    require(set(target_review) == set(old_review), 'Unexpected target-review schema change')
    require(target_review['nodeSha256'] == node_digest(target), 'Target-review digest does not bind exact contract')
    require(target_review['reviewBasis'][:len(old_review['reviewBasis'])] == old_review['reviewBasis']
            and len(target_review['reviewBasis']) > len(old_review['reviewBasis']), 'Original review basis not preserved')
    old_checks = old_review['sourceChecks']
    checks = target_review['sourceChecks']
    require(checks[:len(old_checks)] == old_checks and len(checks) > len(old_checks),
            'Original target source checks not preserved')
    require(all(c['path'] in OWN_SOURCES and c.get('declaration') and c.get('materialHypotheses')
                for c in checks[len(old_checks):]), 'New target source check leaves exact accepted scope')
    expected_audit = copy.deepcopy(old_audit)
    expected_audit['activeContracts'][TARGET] = target_review
    require(not (set(OWN_SOURCES) & set(old_audit['sourceSha256'])), 'Owned source already has baseline audit entry')
    expected_audit['sourceSha256'].update(OWN_SOURCES)
    expected_audit['statusCounts'] = dict(counts_after)
    require(OWN_KEY not in expected_audit, 'Owned audit key already exists')
    expected_audit[OWN_KEY] = approved['auditEvidence']
    require(audit == expected_audit, 'Unrelated source-audit record, source hash or metadata changed')
    require(set(audit['activeContracts']) == set(after_nodes), 'Audit active inventory changed')
    for name, expected in audit['sourceSha256'].items():
        require(sha(read(name)) == expected, 'Actual source differs from retained audit: ' + name)
    for name, expected in approved['evidenceFiles'].items():
        require(name.startswith('blueprint/evidence/continuation-injectivity-ea06')
                or name.startswith('blueprint/atomic/history/continuation-injectivity-ea06'),
                'New evidence path leaves owned scope')
        require(sha(read(name)) == expected, 'Approved owned evidence file changed: ' + name)

    old_svg = old('blueprint/dependency_graph.svg')
    svg = read('blueprint/dependency_graph.svg')
    require(svg == expected_svg(old_svg, target),
            'Complete SVG differs beyond target fill, stroke and tooltip')
    old_page, new_page = old('blueprint/index.html'), read('blueprint/index.html')
    old_payload, new_payload = payload(old_page), payload(new_page)
    require(old_payload['meta']['source_digest'] == sha(before_raw), 'Stale baseline rendered source digest')
    old_generated_target = nodes_by_id(old_payload)[TARGET]
    require(node_digest(old_generated_target) == ORIGINAL_NODE_SHA, 'Baseline rendered target differs')
    # Preserve the actual, already independently validated raw target's key
    # order. The builder appends generated fields after raw fields, so the new
    # conditionalOn key must precede them in the full serialized payload.
    expected_generated_target = copy.deepcopy(after_nodes[TARGET])
    generated_keys = [key for key in old_generated_target if key not in original]
    require(set(generated_keys) == {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'},
            'Unexpected baseline generated target fields')
    for key in generated_keys:
        expected_generated_target[key] = copy.deepcopy(old_generated_target[key])
    expected_generated_target['sources'] = [
        {'path': name, 'sha256': sha(read(name))} for name in target['files']]
    expected_payload = replace_target(old_payload, expected_generated_target)
    expected_payload['meta']['source_digest'] = sha(after_raw)
    expected_payload['meta']['generated'] = new_payload['meta']['generated']
    require(new_payload == expected_payload, 'Complete generated payload contains an unrelated change')
    template = read('blueprint/template.html').decode('utf-8')
    require(old_page == render_expected(template, old_payload, old_svg.decode('utf-8')),
            'Immutable baseline page differs from its exact template, payload, SVG or legend')
    require(new_page == render_expected(template, expected_payload, svg.decode('utf-8')),
            'Complete generated HTML/header differs beyond validated payload, target SVG and legend')
    require(new_page.count(b'<header>') == new_page.count(b'</header>') == 1, 'Header not unique')
    old_header = old_page[old_page.index(b'<header>'):old_page.index(b'</header>') + 9]
    new_header = new_page[new_page.index(b'<header>'):new_page.index(b'</header>') + 9]
    require(old_header.count(legend(old_payload).encode()) == 1, 'Original header legend not unique')
    require(new_header == old_header.replace(legend(old_payload).encode(), legend(expected_payload).encode(), 1),
            'Header contains a change beyond exact status counts')

    for name, expected in read_hashes.items():
        require(sha(read_working(repository, name)) == expected, 'Input changed during comparison: ' + name)
    require(git(repository, 'rev-parse', 'HEAD').decode().strip() == original_head,
            'Comparison checkout HEAD changed')
    require(sha(approved_path.read_bytes()) == APPROVED_DELTA_SHA and
            sha(script.read_bytes()) == script_sha, 'Comparator or approved delta changed during comparison')
    record = {
        'schema': 'ea06-independent-final-blueprint-delta-review/v2',
        'repository': 'gexahedron/unit-vector-flows-lean',
        'result': 'accepted_target_only_metadata_and_complete_rendered_delta',
        'baseline_commit': BASELINE, 'baseline_blueprint_tree': BLUEPRINT_TREE,
        'compared_checkout_commit': original_head, 'proof_commit': PROOF,
        'comparison_source_sha256': script_sha, 'approved_delta_sha256': APPROVED_DELTA_SHA,
        'mathematical_acceptance_note_sha256': ACCEPTANCE_MD_SHA,
        'original_node_sha256': ORIGINAL_NODE_SHA, 'accepted_target_sha256': node_digest(target),
        'nodes': len(after['nodes']), 'arrows': sum(len(n['needs']) for n in after['nodes']),
        'status_counts_before': dict(counts_before), 'status_counts_after': dict(counts_after),
        'all_four_original_needs_unchanged': True, 'conditionalOn': CONDITIONS,
        'all_non_target_records_and_metadata_equal': True,
        'all_prior_source_audit_hashes_and_reviews_retained': True,
        'all_current_source_audit_bytes_checked': len(audit['sourceSha256']),
        'owned_proof_sources_unchanged': 13,
        'complete_generated_payload_compared': True, 'complete_html_compared': True,
        'complete_svg_geometry_and_routes_preserved': True,
        'header_change': 'Only exact derived status legend counts.',
        'manuscript_and_frozen_controls_preserved': True,
        'baseline_page_sha256': sha(old_page), 'candidate_page_sha256': sha(new_page),
        'baseline_svg_sha256': sha(old_svg), 'candidate_svg_sha256': sha(svg),
        'candidate_payload_sha256': sha(canonical(new_payload)),
        'checked_working_file_count': len(read_hashes),
        'checked_working_file_hash_map_sha256': sha(canonical(read_hashes)),
        'exact_controls': files,
        'build_or_lean_execution_claimed': False,
        'blueprint_mutation_performed': False,
        'remote_git_publication_or_merge_claimed': False,
        'scope': 'Read-only final integration comparison. The separate actual compiler and independent mathematical acceptance are not re-created by this comparator.',
    }
    encoded = (json.dumps(record, indent=2, ensure_ascii=False) + '\n').encode()
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open('xb') as f:
        f.write(encoded)
    print(json.dumps({'result': record['result'], 'receipt_sha256': sha(encoded), 'bytes': len(encoded)}))


if __name__ == '__main__':
    main()
