#!/usr/bin/env python3
"""Read-only review of the prepared collared-class blueprint transition."""
import collections
import hashlib
import html
import json
import re
import subprocess
import xml.etree.ElementTree as ET
from pathlib import Path

REPO = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap')
STATE = Path('/home/agent/jain-c70e-final-fresh-b14a17d1')
BASE = 'd31d618272f1cad7bf1ef60c5e58c12829799c2e'
PROOF = 'b14a17d1d2d8d0c93267080b0a2d1d783ad6c969'
ACTION = 'cylindrical-continuation-energy--class-identification'
META = 'actualCollaredClassC70e20261208'
PREFIX = 'blueprint/evidence/collared-class-c70e/'
HISTORY = 'blueprint/atomic/history/collared-class-c70e-before.json'
FILES = ['README.md', 'blueprint/coordination.md', 'blueprint/milestones.json',
         'blueprint/atomic/catalogue.json', 'blueprint/atomic/decisions.json',
         'blueprint/atomic/manifest.json', 'blueprint/evidence/complete-source-audit.json',
         'blueprint/index.html', 'blueprint/dependency_graph.svg', HISTORY,
         'blueprint/evidence/collared-class-c70e.md', PREFIX + 'verification.json',
         PREFIX + 'hosted-ci-observation.json']


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(name):
    return json.loads((REPO / name).read_text())


def old_bytes(name, commit=BASE):
    return subprocess.check_output(['git', 'show', commit + ':' + name], cwd=REPO)


def old(name):
    return json.loads(old_bytes(name))


def without(data, keys):
    return {k: v for k, v in data.items() if k not in keys}


def node_map(data):
    nodes = data['nodes']
    return nodes if isinstance(nodes, dict) else {node['id']: node for node in nodes}


def main():
    fingerprints = {p: sha(REPO / p) for p in FILES}
    milestones, previous = read('blueprint/milestones.json'), old('blueprint/milestones.json')
    live, baseline = node_map(milestones), node_map(previous)
    require(list(live) == list(baseline) and len(live) == 791, 'Active action inventory changed')
    require([k for k in live if live[k] != baseline[k]] == [ACTION], 'An unrelated action changed')
    target, former = live[ACTION], baseline[ACTION]
    require(former['status'] == 'open' and target['status'] == 'conditional', 'Wrong action status transition')
    require(without(target, {'status', 'files', 'evidence', 'conditionalOn'})
            == without(former, {'status', 'files', 'evidence', 'conditionalOn'}),
            'Original statement, dependencies, selected-witness fields, or presentation changed')
    condition = live['cylindrical-continuation-energy--endpoint-caps']['conditionalOn']
    require(target['conditionalOn'] == condition, 'Same-producer premise was not copied verbatim')
    require(all(x['node'] in target['needs'] for x in condition), 'Conditional premise lost its original arrow')
    verdict = read(PREFIX + 'original-contract-verdict.json')
    require(verdict['status'] == 'accepted-conditional' and verdict['source_commit'] == PROOF
            and verdict['conditionalOn'] == condition, 'Prepared status differs from independent mathematical verdict')
    plan = json.loads((STATE / 'plan.json').read_text())
    own = {m.replace('.', '/') + '.lean': h for m, h in plan['source_sha256'].items()}
    require(target['files'] == former['files'] + sorted(own), 'Old citations or exact implementation inventory changed')
    before_counts = dict(collections.Counter(n['status'] for n in baseline.values()))
    after_counts = dict(collections.Counter(n['status'] for n in live.values()))
    require(before_counts == {'proved': 594, 'open': 194, 'conditional': 3}
            and after_counts == {'proved': 594, 'open': 193, 'conditional': 4}, 'Status counts differ')
    require(sum(len(n['needs']) for n in live.values()) == 2321, 'Dependency graph changed')
    require(without(milestones['meta'], {META}) == previous['meta'], 'Prior metadata was rewritten')
    meta = milestones['meta'][META]
    require(meta['proofSourceCommit'] == PROOF and meta['metadataBaseCommit'] == BASE
            and meta['statusChanges'] == {ACTION: 'open -> conditional'} and meta['actions'] == [ACTION]
            and meta['conditionalOn'] == condition and meta['sourceSha256'] == own
            and meta['statusCountsBefore'] == before_counts and meta['statusCountsAfter'] == after_counts
            and meta['activeActions'] == 791 and meta['dependencyArrows'] == 2321
            and meta['addedActions'] == meta['retiredActions'] == []
            and meta['arrowsAdded'] == meta['arrowsRemoved'] == 0, 'Transition metadata does not describe actual change')
    require(meta['evidenceSha256'] == fingerprints[PREFIX + 'verification.json']
            and meta['previousRecordsSha256'] == fingerprints[HISTORY], 'Evidence/history metadata binding differs')

    catalogue, old_catalogue = read('blueprint/atomic/catalogue.json'), old('blueprint/atomic/catalogue.json')
    ca, cb = node_map(catalogue), node_map(old_catalogue)
    require(list(ca) == list(cb) and ca[ACTION] == target
            and without(ca, {ACTION}) == without(cb, {ACTION}), 'Catalogue changed an unrelated original record')
    require(without(catalogue['sourceEvidence'], {META}) == old_catalogue['sourceEvidence'],
            'Prior source-evidence catalogue changed')
    source_entry = catalogue['sourceEvidence'][META]
    require(source_entry['actions'] == [ACTION] and source_entry['current']
            and {r['path']: r['sourceSha256'] for r in source_entry['records']} == own
            and all(r['activeSupport'] == [ACTION] for r in source_entry['records'])
            and source_entry['evidenceSha256'] == meta['evidenceSha256'], 'New catalogue support scope differs')
    decisions, old_decisions = read('blueprint/atomic/decisions.json'), old('blueprint/atomic/decisions.json')
    require(without(decisions, {'nodes'}) == without(old_decisions, {'nodes'})
            and without(decisions['nodes'], {ACTION}) == without(old_decisions['nodes'], {ACTION})
            and decisions['nodes'][ACTION]['action'] == old_decisions['nodes'][ACTION]['action'] == 'keep',
            'Pruning decisions or peer history changed')
    manifest, old_manifest = read('blueprint/atomic/manifest.json'), old('blueprint/atomic/manifest.json')
    history_key = HISTORY.removeprefix('blueprint/')
    require(without(manifest, {'preserved', META}) == without(old_manifest, {'preserved'})
            and without(manifest['preserved'], {history_key}) == old_manifest['preserved']
            and manifest['preserved'][history_key] == fingerprints[HISTORY] and manifest[META] == meta,
            'Atomic manifest changed old history or misstates transition')
    audit, old_audit = read('blueprint/evidence/complete-source-audit.json'), old('blueprint/evidence/complete-source-audit.json')
    changed = {'activeContracts', 'statusCounts', 'reviewFiles', 'sourceSha256', META}
    require(without(audit, changed) == without(old_audit, changed)
            and without(audit['activeContracts'], {ACTION}) == without(old_audit['activeContracts'], {ACTION})
            and audit['statusCounts'] == after_counts and audit[META] == meta,
            'Source audit changed an unrelated contract')
    old_contract, contract = old_audit['activeContracts'][ACTION], audit['activeContracts'][ACTION]
    require(contract['sourceChecks'][:len(old_contract['sourceChecks'])] == old_contract['sourceChecks']
            and contract['reviewBasis'][:len(old_contract['reviewBasis'])] == old_contract['reviewBasis'],
            'Original source/hypothesis review was discarded')
    digest = hashlib.sha256(json.dumps(target, ensure_ascii=False, sort_keys=True).encode()).hexdigest()
    require(contract['nodeSha256'] == digest, 'Actual action contract does not match source-audit binding')
    for row in contract['sourceChecks'][len(old_contract['sourceChecks']):]:
        line = (REPO / row['path']).read_text().splitlines()[row['line'] - 1]
        require(row['declaration'].rsplit('.', 1)[-1] in line, 'New source-check line reference differs')
    require(without(audit['sourceSha256'], set(own)) == old_audit['sourceSha256']
            and {p: audit['sourceSha256'][p] for p in own} == own, 'Source-audit predecessor fingerprints changed')
    new_reviews = set(audit['reviewFiles']) - set(old_audit['reviewFiles'])
    require(all(p.startswith('evidence/collared-class-c70e/') for p in new_reviews)
            and without(audit['reviewFiles'], new_reviews) == old_audit['reviewFiles'],
            'Unrelated source-audit review fingerprints changed')
    for p in new_reviews:
        require(sha(REPO / 'blueprint' / p) == audit['reviewFiles'][p], 'New source-audit report fingerprint differs')
    history = read(HISTORY)
    require(history['metadataBaseCommit'] == BASE and history['proofSourceCommit'] == PROOF
            and history['action'] == former and history['catalogueAction'] == cb[ACTION]
            and history['sourceReview'] == old_contract and history['decision'] == old_decisions['nodes'][ACTION]
            and history['conditionalPrerequisiteCopiedFromEndpointCaps'] == condition
            and history['statusCounts'] == before_counts, 'Preserved original records differ from actual baseline')

    # Independently recheck every source in the accepted compiled closure after
    # integration of the peer main, including the frozen common gate/configs.
    binding = json.loads((STATE / 'git-source-binding.json').read_text())
    method = json.loads((STATE / 'method.json').read_text())
    require(binding['source_commit'] == PROOF and binding['source_count'] == 2902, 'Wrong original compiled closure')
    for p, digest in {**binding['project_sources'], **method['frozen_files']}.items():
        require(sha(REPO / p) == digest, 'Accepted source/config/tool bytes changed after parallel integration: ' + p)
    for p in ['blueprint/frozen.json', 'blueprint/frozen_layout.json', 'blueprint/frozen.lock.json',
              'blueprint/layout_areas.json', 'blueprint/build.py', 'blueprint/organized_layout.py',
              'tools/lean/ci.py', 'tools/lean/lean_gate.py', '.github/workflows/lean-ci.yml']:
        require((REPO / p).read_bytes() == old_bytes(p), 'Frozen layout or existing validation gate changed: ' + p)

    v = read(PREFIX + 'verification.json')
    require(v['status'] == 'accepted-conditional-class-identification' and v['proofSourceCommit'] == PROOF
            and v['action'] == ACTION and v['conditionalOn'] == condition and v['ownedSourceSha256'] == own
            and v['audit'] == verdict['audit_totals'], 'Outer verification scope differs from accepted evidence')
    def check_references(value):
        if isinstance(value, dict):
            if isinstance(value.get('path'), str) and isinstance(value.get('sha256'), str):
                require(sha(REPO / value['path']) == value['sha256'], 'Verification reference changed: ' + value['path'])
            for item in value.values():
                check_references(item)
        elif isinstance(value, list):
            for item in value:
                check_references(item)
    check_references(v)
    ex = read(PREFIX + 'fresh-executable-review.json')
    packet = read(PREFIX + 'certificate-extraction-review.json')
    require(v['freshBuild']['commonStrictReceipts']['sha256'] == ex['common_receipts_sha256']
            and v['freshBuild']['auditLog']['sha256'] == ex['audit_log_sha256']
            and v['certificate']['payload'] == packet['payload']
            and v['certificate']['regularFiles'] == packet['all_extracted_regular_files'] == 5958
            and v['certificate']['independentlyComparedOwnedBodies'] == packet['owned_output_bodies_compared_to_originals'] == 102,
            'Outer evidence facts differ from independent raw/extraction reviews')
    hosted = read(PREFIX + 'hosted-ci-observation.json')
    require(hosted['source_commit'] == hosted['run']['head_sha'] == PROOF
            and hosted['run']['id'] == v['hostedCI']['run'] == 48140773657
            and hosted['run']['run_attempt'] == v['hostedCI']['attempt'] == 1
            and hosted['run']['status'] == 'completed' and hosted['run']['conclusion'] == 'success'
            and any(step['name'] == 'Incremental build and scoped fresh checks' and step['conclusion'] == 'success'
                    for job in hosted['jobs'] for step in job['steps']),
            'Hosted observation does not concern a successful scoped check at the proof freeze')

    # Check generated data and actual geometry, without regenerating the layout.
    rendered = (REPO / 'blueprint/index.html').read_text()
    generated = json.loads(rendered.split('const data = ', 1)[1].split(';\nconst nodes =', 1)[0])
    rendered_nodes = node_map(generated)
    require(list(rendered_nodes) == list(live)
            and all(all(rendered_nodes[k].get(p) == value for p, value in n.items()) for k, n in live.items()),
            'Actual published HTML data do not contain the accepted metadata')
    header = rendered.split('<header>', 1)[1].split('</header>', 1)[0]
    visible_header = ' '.join(html.unescape(re.sub(r'<[^>]*>', ' ', header)).split())
    require(not any(term in visible_header.casefold() for term in
                    ['verification', 'producer', 'platform', 'replay', 'integration', 'archived routes', 'revision']),
            'Main blueprint header gained prohibited operational or archive prose')
    geometry_keys = {'x', 'y', 'x1', 'x2', 'y1', 'y2', 'cx', 'cy', 'rx', 'ry', 'r', 'width', 'height',
                     'points', 'd', 'transform', 'viewBox', 'font-size', 'text-anchor'}
    def geometry(data):
        root = ET.fromstring(data)
        return [(e.tag, {k: val for k, val in e.attrib.items() if k in geometry_keys}) for e in root.iter()]
    require(geometry((REPO / 'blueprint/dependency_graph.svg').read_bytes())
            == geometry(old_bytes('blueprint/dependency_graph.svg')), 'Actual diagram geometry moved')
    coordination = (REPO / 'blueprint/coordination.md').read_text().splitlines()
    old_coordination = old_bytes('blueprint/coordination.md').decode().splitlines()
    marker = 'session `c70ead4e90cf`'
    current_claim = [s for s in coordination if marker in s]
    old_claim = [s for s in old_coordination if marker in s]
    require(len(current_claim) == len(old_claim) == 1 and 'RELEASED exactly' in current_claim[0]
            and '**Conditional**' in current_claim[0]
            and [s for s in coordination if marker not in s] == [s for s in old_coordination if marker not in s],
            'Peer coordination claims were altered')
    readme = (REPO / 'README.md').read_text()
    require(re.sub(r'<!-- BEGIN actual-collared-class-c70e -->.*?<!-- END actual-collared-class-c70e -->\n\n',
                   '', readme, flags=re.S) == old_bytes('README.md').decode(), 'Unrelated README text changed')
    require(all(sha(REPO / p) == digest for p, digest in fingerprints.items()), 'Reviewed metadata changed during checks')
    result = {'schema': 'collared-class-independent-blueprint-transition-review/v1',
        'status': 'passed-actual-prepared-transition-review', 'action': ACTION,
        'proof_source_commit': PROOF, 'metadata_base_commit': BASE,
        'reviewed_local_merged_head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=REPO, text=True).strip(),
        'reviewer': 'coordination_audit agent; implementation coauthor, independent of metadata updater and original-contract reviewer',
        'scope': 'Actual metadata/contract preservation, copied premise, source and raw-evidence bindings, peer preservation, generated HTML/layout and header checks; relies on the separately authored independent mathematical verdict and does not independently accept own proofs.',
        'reviewer_program_sha256': sha(__file__), 'changed_active_nodes': [ACTION],
        'status_transition': 'open -> conditional', 'condition_copied_verbatim': condition,
        'original_statement_all_three_needs_and_old_citations_preserved': True,
        'all_other_active_and_catalogued_nodes_unchanged': True,
        'all_other_coordination_claims_and_readme_text_unchanged': True,
        'old_source_reviews_and_original_history_preserved': True,
        'all_2902_frozen_project_sources_and_frozen_configs_tools_rehashed_equal': True,
        'existing_gate_workflow_blueprint_builder_and_frozen_layout_unchanged': True,
        'generated_html_matches_metadata_and_actual_diagram_geometry_unchanged': True,
        'header_visible_text': visible_header,
        'counts_before': before_counts, 'counts_after': after_counts, 'active_nodes': 791, 'dependency_arrows': 2321,
        'hosted_ci_observation_scope': 'Stored GitHub API observation is internally consistent and confined to proof source b14a17d1, attempt 1; this review does not independently extract the hosted artifact or assert CI for later integration commits.',
        'reviewed_files_sha256': fingerprints,
        'publication_boundary': 'Prepared source/metadata accepted for publication. Remote immutable-object/readback verification and actual PR merge preservation are separate root-owned steps; this report remains outside the immutable certificate.'}
    destination = REPO / PREFIX / 'blueprint-transition-review.json'
    with destination.open('x') as stream:
        json.dump(result, stream, indent=2, sort_keys=True)
        stream.write('\n')
    print(json.dumps({k: val for k, val in result.items() if k not in {'reviewed_files_sha256', 'condition_copied_verbatim'}}, indent=2))


if __name__ == '__main__':
    main()
