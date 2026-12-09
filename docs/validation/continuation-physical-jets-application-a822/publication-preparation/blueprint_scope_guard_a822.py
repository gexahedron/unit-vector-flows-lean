#!/usr/bin/env python3
"""Read-only commit comparison for one future blueprint metadata publication.

This verifies publication scope and generated output. It does not certify Lean
compilation, the axiom audit, the original contract, or mathematical acceptance.
It never changes the repository or contacts GitHub. Invoke after the unchanged
blueprint builder has run in a separate integration checkout and a local
candidate commit has been made; publish only after independent evidence review.
"""

import argparse
from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

ACTION = 'continuation-maps--breaking-physical-jets'
RECORD = 'continuationPhysicalJetsApplicationA822'
MANIFEST = 'ci/lean/contributions/continuation-physical-jets-application-a822.json'
ORIGINAL = 'docs/validation/continuation-physical-jets-application-a822/original-action.json'
IMPLEMENTATIONS = ['JainFirst.Unconditional.ContinuationJets.' + name for name in (
    'CentralRecovery', 'CentralFixed', 'CentralMoving', 'CentralPaperGeometry',
    'CoherentFamilies', 'CompactApplication', 'EndpointEquation', 'EndpointJets',
    'EndpointPaperGeometry', 'Paper', 'PaperClosedLabels', 'RetainedFamilies')]
AUDITS = ['JainFirst.Unconditional.ContinuationJets.ApplicationAudit']
NEEDS = ['continuation-maps--breaking-' + name for name in (
    'coherent-corrections', 'smooth-recovery', 'physical-equation', 'finite-energy')]
STORES = ('blueprint/milestones.json', 'blueprint/atomic/catalogue.json')
RECEIPT = 'blueprint/evidence/complete-source-audit.json'
ALLOWED_EXISTING = set(STORES) | {RECEIPT, 'blueprint/index.html', 'blueprint/dependency_graph.svg'}
EVIDENCE_PREFIX = 'blueprint/evidence/continuation-physical-jets-application-a822/'
MUTABLE = {'status', 'files', 'evidence', 'conditionalOn'}
GENERATED = {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
SVG_NS = 'http://www.w3.org/2000/svg'
XLINK_NS = 'http://www.w3.org/1999/xlink'
COLORS = {'proved': ('#c8e9ae', '#60953b'), 'partial': ('#c4e2f3', '#507e9a'),
          'open': ('#ffffff', '#777777'), 'conditional': ('#e5d9f2', '#8a6ba6')}
NAMES = {'proved': 'Formalized', 'partial': 'Partial', 'open': 'Open', 'conditional': 'Conditional'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def main(args):
    repo = Path(args.repo).resolve()

    def git(*words):
        return subprocess.check_output(['git', *words], cwd=repo)

    for rev in (args.base, args.candidate):
        require(re.fullmatch(r'[0-9a-f]{40}', rev), 'Use exact 40-character commit SHAs')
        require(git('rev-parse', rev + '^{commit}').decode().strip() == rev, 'Commit resolution changed')
    git('merge-base', '--is-ancestor', args.base, args.candidate)

    @lru_cache(maxsize=32)
    def blob(rev, path):
        return git('show', rev + ':' + path)

    @lru_cache(maxsize=None)
    def source_hash(rev, path):
        return digest(blob(rev, path))

    def data(rev, path):
        return json.loads(blob(rev, path))

    def tree(rev):
        entries = git('ls-tree', '-r', '-z', rev, '--', 'blueprint').decode().split('\0')
        return {entry.split('\t', 1)[1]: entry.split('\t', 1)[0] for entry in entries if entry}

    before_paths, after_paths = tree(args.base), tree(args.candidate)
    require(before_paths.keys() <= after_paths.keys(), 'A pre-existing blueprint file was deleted')
    added = sorted(after_paths.keys() - before_paths.keys())
    require(all(p.startswith(EVIDENCE_PREFIX) for p in added), 'Unowned blueprint file added')
    changed = sorted(p for p in before_paths if before_paths[p] != after_paths[p])
    require(set(changed) <= ALLOWED_EXISTING, 'Unexpected changed blueprint files: ' +
            repr(sorted(set(changed) - ALLOWED_EXISTING)))

    original = data(args.candidate, ORIGINAL)
    manifest = data(args.candidate, MANIFEST)
    require(manifest['action'] == ACTION, 'Wrong contribution action')
    require(manifest['roots'] == IMPLEMENTATIONS and manifest['audits'] == AUDITS,
            'Contribution must name the exact twelve implementation roots and application audit in order')
    owned = {m.replace('.', '/') + '.lean' for m in manifest['roots'] + manifest['audits']}
    require(len(owned) == 13, 'Duplicate owned roots')
    nodes_before, nodes_after = {}, {}
    for path in STORES:
        old, new = data(args.base, path), data(args.candidate, path)
        require({k: v for k, v in old.items() if k != 'nodes'} ==
                {k: v for k, v in new.items() if k != 'nodes'}, path + ': non-node data changed')
        require([n['id'] for n in old['nodes']] == [n['id'] for n in new['nodes']], path + ': node inventory/order changed')
        ob = {n['id']: n for n in old['nodes']}
        nb = {n['id']: n for n in new['nodes']}
        require(len(ob) == len(old['nodes']) and len(nb) == len(new['nodes']), path + ': duplicate nodes')
        require(ACTION in ob, path + ': action missing')
        for key in ob:
            if key != ACTION:
                require(ob[key] == nb[key], path + ': peer node changed: ' + key)
        immutable = lambda n: {k: v for k, v in n.items() if k not in MUTABLE}
        require(immutable(ob[ACTION]) == immutable(nb[ACTION]) == immutable(original),
                path + ': original action contract changed')
        require(ob[ACTION]['status'] == 'open', path + ': base action is no longer Open; re-coordinate')
        require(nb[ACTION]['status'] == args.expected_status, path + ': unexpected target status')
        old_files, new_files = ob[ACTION]['files'], nb[ACTION]['files']
        require(new_files[:len(old_files)] == old_files, path + ': original citations changed/reordered')
        require(len(new_files) == len(set(new_files)), path + ': duplicate source citation')
        require(set(new_files) - set(old_files) <= owned, path + ': non-owned source citation added')
        if path == STORES[0]:
            nodes_before, nodes_after = ob, nb
        else:
            require(ob[ACTION] == nodes_before[ACTION] and nb[ACTION] == nodes_after[ACTION],
                    'Active catalogue and milestones target disagree')

    target = nodes_after[ACTION]
    require(target['needs'] == NEEDS, 'The four original prerequisite IDs/order changed')
    if args.expected_status == 'conditional':
        require(owned <= set(target['files']), 'Every owned implementation and audit must be cited')
        conditions = target.get('conditionalOn', [])
        require([c['node'] for c in conditions] == target['needs'], 'Preserve all four original input nodes in order')
        require(all(c.get('hypothesis', '').strip() for c in conditions), 'Empty conditional premise')
        require(any(nodes_after[n]['status'] != 'proved' for n in target['needs']), 'No unfinished input remains')
        require(target['evidence'].strip() and target['evidence'] != nodes_before[ACTION]['evidence'], 'Missing new evidence explanation')

    old, new = data(args.base, RECEIPT), data(args.candidate, RECEIPT)
    allowed_receipt = {'activeContracts', 'sourceSha256', 'statusCounts', RECORD}
    require({k: v for k, v in old.items() if k not in allowed_receipt} ==
            {k: v for k, v in new.items() if k not in allowed_receipt}, 'Unrelated source-audit receipt metadata changed')
    require(old['activeContracts'].keys() == new['activeContracts'].keys() == nodes_after.keys(), 'Receipt action inventory changed')
    for key in old['activeContracts']:
        if key != ACTION:
            require(old['activeContracts'][key] == new['activeContracts'][key], 'Peer source review changed: ' + key)
    for path, sha in old['sourceSha256'].items():
        require(new['sourceSha256'].get(path) == sha, 'Existing source fingerprint changed: ' + path)
    added_sources = set(new['sourceSha256']) - set(old['sourceSha256'])
    require(added_sources <= owned | set(args.allow_new_source), 'Unapproved source fingerprint additions: ' +
            repr(sorted(added_sources - owned - set(args.allow_new_source))))
    for path, sha in new['sourceSha256'].items():
        require(source_hash(args.candidate, path) == sha,
                'Recorded source fingerprint differs from candidate Git blob: ' + path)
    required_sources = set()
    for key, node in nodes_after.items():
        required_sources.update(node['files'])
        required_sources.update(check['path'] for check in new['activeContracts'][key]['sourceChecks'])
    require(required_sources <= new['sourceSha256'].keys(),
            'Source audit omitted an active citation or checked-source fingerprint')
    review = new['activeContracts'][ACTION]
    old_basis = old['activeContracts'][ACTION]['reviewBasis']
    new_basis = review['reviewBasis']
    require(isinstance(new_basis, list) and new_basis[:len(old_basis)] == old_basis,
            'Prior target reviewBasis history changed or was dropped')
    require(len(new_basis) == len(set(new_basis)), 'Duplicate target reviewBasis entry')
    node_digest = digest(json.dumps({k: v for k, v in target.items() if k not in GENERATED},
                                    ensure_ascii=False, sort_keys=True).encode())
    require(review['nodeSha256'] == node_digest, 'Target source review digest mismatch')
    require(review['reviewBasis'] and review['sourceChecks'], 'Missing target source-review details')
    require(new['statusCounts'] == dict(Counter(n['status'] for n in nodes_after.values())), 'Wrong status counts')
    if args.expected_status == 'conditional':
        require(RECORD in new and RECORD in review['reviewBasis'], 'Missing uniquely scoped acceptance record/basis')
        require(owned <= new['sourceSha256'].keys(), 'Own source inventory is not fully fingerprinted')

    def svg_geometry(raw, nodes):
        root = ET.fromstring(raw)
        groups = [g for g in root.iter('{' + SVG_NS + '}g') if g.get('class') == 'node']
        require({g.get('id', '').removeprefix('node-') for g in groups} == nodes.keys(), 'SVG node inventory differs')
        for group in groups:
            key = group.attrib['id'].removeprefix('node-')
            node = nodes[key]
            ready = node['status'] == 'open' and all(nodes[n]['status'] == 'proved' for n in node['needs'])
            require(group.get('data-inputs-formalized') == str(ready).lower(), 'Wrong readiness border: ' + key)
            group.attrib.pop('data-inputs-formalized')
            for shape in group.iter():
                if shape.tag in {'{' + SVG_NS + '}' + tag for tag in ('ellipse', 'polygon', 'path')}:
                    fill, stroke = COLORS[node['status']]
                    expect = {'fill': fill, 'stroke': '#263341' if ready else stroke,
                              'stroke-width': '3' if ready else '2' if key == 'target' else '1'}
                    for attr, value in expect.items():
                        require(shape.get(attr) == value, 'Wrong status styling: ' + key + '/' + attr)
                        shape.attrib.pop(attr)
                    require('vector-effect' not in shape.attrib, 'Unexpected vector-effect override')
                if shape.tag == '{' + SVG_NS + '}a':
                    attr = '{' + XLINK_NS + '}title'
                    expected = f"{node['title']} — {NAMES[node['status']]} · {node['paperLabel']}" + (' · All inputs Formalized' if ready else '')
                    require(shape.get(attr) == expected, 'Wrong SVG status tooltip: ' + key)
                    shape.attrib.pop(attr)
        def canonical(e):
            return (e.tag, sorted(e.attrib.items()), e.text, e.tail, tuple(canonical(c) for c in e))
        return canonical(root)

    base_svg = blob(args.base, 'blueprint/dependency_graph.svg').decode()
    candidate_svg = blob(args.candidate, 'blueprint/dependency_graph.svg').decode()
    require(svg_geometry(base_svg, nodes_before) == svg_geometry(candidate_svg, nodes_after),
            'SVG geometry, labels, or edges changed')

    def page(rev, svg, nodes):
        raw = blob(rev, 'blueprint/index.html').decode()
        start = raw.index('const data = ') + len('const data = ')
        payload, end = json.JSONDecoder().raw_decode(raw[start:])
        require([node['id'] for node in payload['nodes']] == list(nodes),
                'Published node inventory/order differs or contains duplicates')
        embedded = {n['id']: n for n in payload['nodes']}
        require(embedded.keys() == nodes.keys(), 'Published node inventory differs')
        for key, node in embedded.items():
            require({k: v for k, v in node.items() if k not in GENERATED} == nodes[key], 'Published action differs: ' + key)
            expected_sources = [{'path': path, 'sha256': source_hash(rev, path)}
                                for path in nodes[key]['files']]
            require(node.get('sources') == expected_sources,
                    'Published source inventory/order/fingerprint differs from Git blobs: ' + key)
        require(payload['meta']['source_digest'] == digest(blob(rev, STORES[0])), 'Published milestones digest differs')
        raw = raw[:start] + '/*BLUEPRINT_DATA*/' + raw[start + end:]
        require(raw.count(svg) == 1, 'Published graph is not the generated SVG')
        raw = raw.replace(svg, '<!--BLUEPRINT_DAG-->', 1)
        pattern = r'(<div class="legend" aria-label="Node status">)\n(.*?)\n  </div>'
        match = re.search(pattern, raw, flags=re.S)
        require(match is not None, 'Published legend/header changed')
        counts = Counter(n['status'] for n in nodes.values())
        legend = '\n'.join(f'    <span><i class="key {s}"></i>{label} ({counts[s]})</span>'
                           for s, label in NAMES.items() if counts[s])
        ready_count = sum(n['status'] == 'open' and all(nodes[d]['status'] == 'proved' for d in n['needs'])
                          for n in nodes.values())
        if ready_count:
            legend += f'\n    <span><i class="key inputs-formalized"></i>Open with formalized inputs ({ready_count})</span>'
        require(match.group(2) == legend, 'Published legend counts differ')
        raw = raw[:match.start(2)] + '<!--BLUEPRINT_LEGEND-->' + raw[match.end(2):]
        require(raw == blob(rev, 'blueprint/template.html').decode(), 'Published page differs from the frozen template')
        return payload, embedded

    old_page, old_embedded = page(args.base, base_svg, nodes_before)
    new_page, new_embedded = page(args.candidate, candidate_svg, nodes_after)
    for key in nodes_after:
        if key != ACTION:
            require(old_embedded[key] == new_embedded[key], 'Peer published node/generated source record changed: ' + key)
    math_fields = GENERATED - {'sources'}
    require({k: v for k, v in old_embedded[ACTION].items() if k in math_fields} ==
            {k: v for k, v in new_embedded[ACTION].items() if k in math_fields},
            'Target published mathematical reference fields changed or were omitted')
    for key in ('generated', 'source_digest'):
        old_page['meta'].pop(key, None)
        new_page['meta'].pop(key, None)
    require({k: v for k, v in old_page.items() if k != 'nodes'} ==
            {k: v for k, v in new_page.items() if k != 'nodes'}, 'Unrelated published metadata changed')

    result = {'schema': 1, 'scope_check_passed': True, 'mathematical_acceptance': False,
              'compiler_acceptance': False, 'action': ACTION, 'base_commit': args.base,
              'candidate_commit': args.candidate, 'expected_status': args.expected_status,
              'preserved_peer_active_nodes': len(nodes_after) - 1,
              'preserved_peer_catalogue_nodes': len(data(args.candidate, STORES[1])['nodes']) - 1,
              'changed_existing_blueprint_files': changed, 'new_owned_evidence_files': added,
              'new_source_fingerprints': sorted(added_sources), 'target_node_sha256': node_digest,
              'checks': ['original immutable contract', 'all peer records and their order',
                         'exact contribution roots and original prerequisite IDs',
                         'frozen blueprint files and templates', 'all peer source-review records',
                         'preserved target reviewBasis history', 'all candidate source fingerprints',
                         'SVG geometry and exact status styling',
                         'actual index payload, legend and unchanged template']}
    output = json.dumps(result, indent=2) + '\n'
    if args.report:
        report = Path(args.report).resolve()
        require(not report.is_relative_to(repo), 'Write this preparation report outside the repository')
        report.parent.mkdir(parents=True, exist_ok=True)
        report.write_text(output)
    print(output, end='')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', required=True)
    parser.add_argument('--base', required=True, help='Exact freshly observed main SHA, already fetched into local Git')
    parser.add_argument('--candidate', required=True, help='Exact local integration commit after running the unchanged builder')
    parser.add_argument('--expected-status', choices=('open', 'conditional'), required=True,
                        help='Use conditional for publication; open only for a no-change preparation self-check')
    parser.add_argument('--allow-new-source', action='append', default=[],
                        help='Explicitly reviewed dependency path needing a new source fingerprint; never alters an existing fingerprint')
    parser.add_argument('--report')
    main(parser.parse_args())
