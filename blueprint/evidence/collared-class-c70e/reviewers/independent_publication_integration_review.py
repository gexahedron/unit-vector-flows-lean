#!/usr/bin/env python3
"""Review the latest peer-main integration without modifying prior evidence."""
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
BASE = '6b8f70efdd35c1aeb3dc5dd040afeeb8a3804a47'
HISTORICAL_BASE = 'd31d618272f1cad7bf1ef60c5e58c12829799c2e'
PROOF = 'b14a17d1d2d8d0c93267080b0a2d1d783ad6c969'
ACTION = 'cylindrical-continuation-energy--class-identification'
META = 'actualCollaredClassC70e20261208'
EVIDENCE = 'blueprint/evidence/collared-class-c70e/'
HISTORY = 'atomic/history/collared-class-c70e-before.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def raw(path, commit=BASE):
    return subprocess.check_output(['git', 'show', commit + ':' + path], cwd=REPO)


def read(path, commit=None):
    return json.loads(raw(path, commit) if commit else (REPO / path).read_bytes())


def drop(obj, keys):
    return {k: v for k, v in obj.items() if k not in keys}


def nodes(data):
    rows = data['nodes']
    return rows if isinstance(rows, dict) else {n['id']: n for n in rows}


def main():
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=REPO, text=True).strip()
    require(not subprocess.check_output(['git', 'ls-files', '-u'], cwd=REPO), 'Unresolved Git merge stages remain')
    subprocess.run(['git', 'diff', '--check'], cwd=REPO, check=True)
    immutable = {
        'verification.json': '943abb88f9d4ec88ff9e65f880c0bf9eca940b13d0978dbf62f8962aa9f36b0e',
        'fresh-executable-review.json': 'baac18b412b053171a49288741b138cb4fdc3818c61e54a4b9718344cfeeba32',
        'certificate-extraction-review.json': '282c4ea6e2a9a7cf9a55176205fcce1308703cf708a0e49d4fb337c188895320',
        'blueprint-transition-review.json': 'abb4a5636d450b80958f6d9715334e0f4748bdfc7f929a4e5750d4a19d2a629d',
        'original-contract-verdict.json': '8ea34a695d2db26538d960707d97c84a7ba75b1b34e5f7a9d813188266ad485f',
        'build-certificate/manifest.json': '540df0d260de76774b22302337dd6126f0e67a6a0cfde6122c5fff7ea660d78a',
        'build-certificate/index.json': 'c2b033adc0da6f6f02d5beb6b6e583e4b8922badde3f8084d77b00db52cd732b',
        'build-certificate/preserve_fresh_evidence.py': 'a8d87bc3fcc2865a31cdd6b8efff08cfd9c0cfd37aea5901e11309f344d6e3cd'}
    for path, digest in immutable.items():
        require(sha(REPO / EVIDENCE / path) == digest, 'Previously accepted immutable evidence changed: ' + path)
    previous_review = read(EVIDENCE + 'blueprint-transition-review.json')
    v = read(EVIDENCE + 'verification.json')
    for row in v['reviews'].values():
        require(sha(REPO / row['path']) == row['sha256'], 'An included original review changed')
    before = read('blueprint/milestones.json', BASE)
    after = read('blueprint/milestones.json')
    old, live = nodes(before), nodes(after)
    approved_bytes = raw('blueprint/milestones.json', head)
    require(hashlib.sha256(approved_bytes).hexdigest()
            == previous_review['reviewed_files_sha256']['blueprint/milestones.json'],
            'Local pre-merge publication metadata differs from previously reviewed bytes')
    approved = json.loads(approved_bytes)
    require(list(old) == list(live) and len(live) == len(after['nodes']) == 791
            and [k for k in old if old[k] != live[k]] == [ACTION], 'Peer active action changed or disappeared')
    require(live[ACTION] == nodes(approved)[ACTION] and live[ACTION]['status'] == 'conditional'
            and drop(live[ACTION], {'status', 'files', 'evidence', 'conditionalOn'})
                == drop(old[ACTION], {'status', 'files', 'evidence', 'conditionalOn'}),
            'Accepted original class action or its original statement/arrows changed')
    condition = live['cylindrical-continuation-energy--endpoint-caps']['conditionalOn']
    require(live[ACTION]['conditionalOn'] == v['conditionalOn'] == condition,
            'Exact same-producer prerequisite changed')
    require(drop(after['meta'], {META}) == before['meta']
            and after['meta'][META] == approved['meta'][META], 'Peer metadata or historical transition was rewritten')
    counts_before = dict(collections.Counter(n['status'] for n in old.values()))
    counts_after = dict(collections.Counter(n['status'] for n in live.values()))
    require(counts_before == {'proved': 595, 'open': 193, 'conditional': 3}
            and counts_after == {'proved': 595, 'open': 192, 'conditional': 4}
            and sum(len(n['needs']) for n in live.values()) == 2325, 'Latest counts/arrows differ')

    names = ['blueprint/atomic/catalogue.json', 'blueprint/atomic/decisions.json',
             'blueprint/atomic/manifest.json', 'blueprint/evidence/complete-source-audit.json']
    docs = {p: (read(p, BASE), read(p)) for p in names}
    b, a = docs[names[0]]
    require(list(nodes(a)) == list(nodes(b)) and drop(nodes(a), {ACTION}) == drop(nodes(b), {ACTION})
            and nodes(a)[ACTION] == live[ACTION]
            and drop(a['sourceEvidence'], {META}) == b['sourceEvidence'], 'Peer catalogue/history changed')
    b, a = docs[names[1]]
    require(drop(a, {'nodes'}) == drop(b, {'nodes'}) and drop(a['nodes'], {ACTION}) == drop(b['nodes'], {ACTION})
            and a['nodes'][ACTION] == read(names[1], head)['nodes'][ACTION], 'Peer pruning decisions changed')
    b, a = docs[names[2]]
    require(drop(a, {'preserved', META}) == drop(b, {'preserved'})
            and drop(a['preserved'], {HISTORY}) == b['preserved']
            and a['preserved'][HISTORY] == sha(REPO / 'blueprint' / HISTORY)
            and a[META] == approved['meta'][META], 'Three-way manifest merge lost peer or original history')
    b, a = docs[names[3]]
    own = set(v['ownedSourceSha256'])
    special = {'activeContracts', 'statusCounts', 'reviewFiles', 'sourceSha256', META}
    require(drop(a, special) == drop(b, special)
            and drop(a['activeContracts'], {ACTION}) == drop(b['activeContracts'], {ACTION})
            and a['activeContracts'][ACTION] == read(names[3], head)['activeContracts'][ACTION]
            and a['statusCounts'] == counts_after and a[META] == approved['meta'][META]
            and drop(a['sourceSha256'], own) == b['sourceSha256']
            and {p: a['sourceSha256'][p] for p in own} == v['ownedSourceSha256'],
            'Three-way source-audit merge lost peer or accepted class evidence')
    owned_reviews = {p for p in a['reviewFiles'] if p.startswith('evidence/collared-class-c70e/')}
    require(drop(a['reviewFiles'], owned_reviews) == b['reviewFiles'], 'Peer source-review bindings changed')
    for p in owned_reviews:
        require(sha(REPO / 'blueprint' / p) == a['reviewFiles'][p], 'Accepted source-review binding changed')

    binding = json.loads((STATE / 'git-source-binding.json').read_text())
    method = json.loads((STATE / 'method.json').read_text())
    require(binding['source_commit'] == PROOF and binding['source_count'] == 2902, 'Unexpected proof source closure')
    for p, digest in {**binding['project_sources'], **method['frozen_files']}.items():
        require(sha(REPO / p) == digest, 'Latest integration changed an accepted compilation input: ' + p)
    layout_files = ['blueprint/frozen.json', 'blueprint/frozen_layout.json', 'blueprint/frozen.lock.json',
                    'blueprint/layout_areas.json', 'blueprint/build.py', 'blueprint/organized_layout.py']
    for p in layout_files:
        require((REPO / p).read_bytes() == raw(p), 'Latest peer layout/builder was replaced: ' + p)
    geometry_keys = {'x', 'y', 'x1', 'x2', 'y1', 'y2', 'cx', 'cy', 'rx', 'ry', 'r', 'width', 'height',
                     'points', 'd', 'transform', 'viewBox', 'font-size', 'text-anchor'}
    def geometry(data):
        return [(e.tag, {k: val for k, val in e.attrib.items() if k in geometry_keys}) for e in ET.fromstring(data).iter()]
    require(geometry((REPO / 'blueprint/dependency_graph.svg').read_bytes())
            == geometry(raw('blueprint/dependency_graph.svg')), 'Latest peer diagram geometry changed')
    rendered = (REPO / 'blueprint/index.html').read_text()
    embedded = json.loads(rendered.split('const data = ', 1)[1].split(';\nconst nodes =', 1)[0])
    require(list(nodes(embedded)) == list(live)
            and all(all(nodes(embedded)[k].get(p) == value for p, value in n.items()) for k, n in live.items()),
            'Regenerated HTML does not represent actual integrated metadata')
    header = rendered.split('<header>', 1)[1].split('</header>', 1)[0]
    visible_header = ' '.join(html.unescape(re.sub(r'<[^>]*>', ' ', header)).split())
    require(not any(term in visible_header.casefold() for term in
                    ['verification', 'producer', 'platform', 'replay', 'integration', 'archived routes', 'revision']),
            'Operational prose entered the blueprint header')
    marker = 'session `c70ead4e90cf`'
    claims = (REPO / 'blueprint/coordination.md').read_text().splitlines()
    baseline_claims = raw('blueprint/coordination.md').decode().splitlines()
    require([x for x in claims if marker not in x] == [x for x in baseline_claims if marker not in x]
            and [x for x in claims if marker in x] == [x for x in raw('blueprint/coordination.md', head).decode().splitlines() if marker in x],
            'Latest peer claims or our accepted release marker changed')
    readme = (REPO / 'README.md').read_text()
    require(re.sub(r'<!-- BEGIN actual-collared-class-c70e -->.*?<!-- END actual-collared-class-c70e -->\n\n',
                   '', readme, flags=re.S) == raw('README.md').decode(), 'Latest peer README material changed')

    allowed_modified = {'README.md', 'blueprint/coordination.md', 'blueprint/milestones.json', *names,
                        'blueprint/index.html', 'blueprint/dependency_graph.svg'}
    prefixes = ('JainFirst/Unconditional/ContinuationCollaredClass/', EVIDENCE)
    allowed_added = {'ci/lean/contributions/collared-class-20261208-c70e.json',
                     'blueprint/evidence/collared-class-c70e.md', 'blueprint/' + HISTORY}
    diff = subprocess.check_output(['git', 'diff', '--name-status', BASE], cwd=REPO, text=True).splitlines()
    for line in diff:
        status, path = line.split('\t', 1)
        require(status in {'A', 'M'} and (path in allowed_modified or path in allowed_added or path.startswith(prefixes)),
                'Unexpected peer-path change/deletion: ' + line)
    historical = nodes(read('blueprint/milestones.json', HISTORICAL_BASE))
    peer_status = {k: {'from': historical[k]['status'], 'to': old[k]['status']}
                   for k in old if historical[k]['status'] != old[k]['status']}
    def edges(table):
        return {(p, k) for k, n in table.items() for p in n['needs']}
    peer_added_edges = sorted(edges(old) - edges(historical))
    peer_removed_edges = sorted(edges(historical) - edges(old))
    checked_files = sorted(allowed_modified | {'blueprint/' + HISTORY} | set(layout_files)
                           | {EVIDENCE + p for p in immutable})
    result = {'schema': 'collared-class-publication-integration-review/v1',
        'status': 'passed-latest-peer-integration-review', 'action': ACTION,
        'proof_source_commit': PROOF, 'latest_peer_main': BASE, 'local_pre_merge_head': head,
        'prior_transition_review_sha256': immutable['blueprint-transition-review.json'],
        'historical_transition_base': HISTORICAL_BASE,
        'historical_transition_and_all_immutable_reviews_preserved': True,
        'only_active_difference_from_latest_main': ACTION,
        'original_statement_all_three_needs_and_verbatim_condition_preserved': True,
        'peer_nodes_metadata_catalogue_decisions_history_source_audit_claims_and_readme_preserved': True,
        'all_2902_frozen_project_sources_and_frozen_configs_tools_rehashed_equal': True,
        'latest_peer_frozen_layout_and_actual_geometry_preserved': True,
        'generated_html_matches_actual_integrated_metadata': True,
        'counts_on_latest_main': counts_before, 'counts_after_our_conditional_action': counts_after,
        'active_nodes': 791, 'dependency_arrows': 2325,
        'preserved_peer_status_changes_since_previous_review': peer_status,
        'preserved_peer_added_arrows_since_previous_review': peer_added_edges,
        'preserved_peer_removed_arrows_since_previous_review': peer_removed_edges,
        'header_visible_text': visible_header,
        'merge_stages_resolved_and_diff_check_passed': True,
        'tracked_diff_paths_checked_against_latest_main': len(diff),
        'reviewer': 'coordination_audit agent; implementation coauthor, independent of final metadata merge author',
        'scope': 'Supplemental read-only preservation review of the concrete latest-main merge. Relies on the prior accepted mathematical, fresh executable and full certificate reviews; does not repeat those checks or claim CI for the new integration commit.',
        'reviewer_program_sha256': sha(__file__),
        'reviewed_files_sha256': {p: sha(REPO / p) for p in checked_files},
        'publication_boundary': 'Ready for root-owned merge commit and publication. Remote object/readback and actual PR merge preservation remain separate steps. This supplement does not edit the older accepted packet, reviews or historical counts.'}
    path = REPO / EVIDENCE / 'publication-integration-review.json'
    with path.open('x') as stream:
        json.dump(result, stream, indent=2, sort_keys=True)
        stream.write('\n')
    print(json.dumps({k: val for k, val in result.items() if k != 'reviewed_files_sha256'}, indent=2))


if __name__ == '__main__':
    main()
