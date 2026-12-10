#!/usr/bin/env python3
"""Compose the reviewed reduction with the independent identity-face promotion.

Both input commits are immutable. Original migration/history/review files remain
unchanged. This script preserves the complete peer contract and acceptance while
replaying only the nine retirements and four reviewed consumer substitutions.
It uses the original validators and router, and makes no Lean acceptance claim.
"""
import copy
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from collections import Counter
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[3]
D = Path('blueprint/evidence/proof-reduction-920f')
BASE = 'c20e46f64a5e43459fbe78bf68847610b2a07e14'
OURS = '0728b3f004e803e652ab53c2cfdbc38f043357b3'
PEER = '26720ddbff1c713fca17d8acbcf3a3062cc92008'
NS = '{http://www.w3.org/2000/svg}'
MISSING = object()

def raw(ref, path):
    return subprocess.check_output(['git', 'show', ref + ':' + path], cwd=ROOT)

def read(ref, path):
    return json.loads(raw(ref, path))

def sha(b):
    return hashlib.sha256(b).hexdigest()

def encoded(x):
    return (json.dumps(x, ensure_ascii=False, indent=2) + '\n').encode()

def clone(x):
    return x if x is MISSING else copy.deepcopy(x)

def combine(base, ours, peer, path=()):
    if ours == base:
        return clone(peer)
    if peer == base or ours == peer:
        return clone(ours)
    if all(isinstance(x, dict) for x in (base, ours, peer)):
        out = {}
        for key in dict.fromkeys([*ours, *peer]):
            value = combine(base.get(key, MISSING), ours.get(key, MISSING),
                            peer.get(key, MISSING), path + (key,))
            if value is not MISSING:
                out[key] = value
        return out
    # These are derived totals, not mathematical contract fields.
    if path == ('activeEdgeCount',):
        return 1697
    if path == ('statusCounts', 'open'):
        return 79
    raise AssertionError(('unreviewed merge conflict', path))

def merged(path):
    return combine(read(BASE, path), read(OURS, path), read(PEER, path))

sys.path.insert(0, str(ROOT / 'blueprint'))
import build as builder
from geometry import assert_geometry
from route_layout import route_edges
sys.path.insert(0, str(ROOT / D))
from migrate import ancestor_sets, counts, edges, node_groups

spec = read(OURS, str(D / 'spec.json'))
retired = set(spec['retirements'])
changed = set(spec['consumers'])
old = read(PEER, 'blueprint/milestones.json')
own = read(OURS, 'blueprint/milestones.json')
baseline = read(BASE, 'blueprint/milestones.json')
peer_nodes = {n['id']: n for n in old['nodes']}
own_nodes = {n['id']: n for n in own['nodes']}
after = {k: copy.deepcopy(n) for k, n in peer_nodes.items() if k not in retired}
for key in changed:
    for field in set(peer_nodes[key]) | set(own_nodes[key]):
        if field not in {'needs', 'evidence'}:
            assert peer_nodes[key].get(field) == own_nodes[key].get(field), (key, field)
    after[key] = copy.deepcopy(own_nodes[key])
assert counts(peer_nodes) == {'nodes': 697, 'proved': 605, 'open': 81, 'conditional': 11}
assert counts(after) == {'nodes': 688, 'proved': 605, 'open': 79, 'conditional': 4}
assert len(edges(after)) == 1697
peer_ancestors, ancestors = ancestor_sets(peer_nodes), ancestor_sets(after)
assert all(ancestors[k] == peer_ancestors[k] - retired for k in after)
assert ancestors['target'] | {'target'} == after.keys()
assert {k for k in after if after[k] != peer_nodes[k]} == changed
identity = 'continuation-homotopies--identity-face-count'
assert after[identity] == peer_nodes[identity]
assert after['continuation-maps--breaking-recovered-index-one']['status'] == 'open'

data = copy.deepcopy(old)
data['meta'] = combine(baseline['meta'], own['meta'], old['meta'])
data['nodes'] = [after[n['id']] for n in old['nodes'] if n['id'] in after]
entry = {'reviewedCheckpoint': OURS, 'freshMain': PEER,
         'before': counts(peer_nodes), 'after': counts(after),
         'peerPromotionCreditedTo': 'PR #278', 'newLeanAcceptance': False,
         'report': str(D / 'reconciliation.json')}
data['meta']['freshMainReconciliation920f'] = entry
builder.validate_action_inputs(data)

catalogue = read(PEER, 'blueprint/atomic/catalogue.json')
for node in catalogue['nodes']:
    if node['id'] in changed:
        node.update(copy.deepcopy(after[node['id']]))
for key in set(catalogue) - {'nodes'}:
    catalogue[key] = combine(read(BASE, 'blueprint/atomic/catalogue.json').get(key, MISSING),
                             read(OURS, 'blueprint/atomic/catalogue.json').get(key, MISSING),
                             catalogue[key], (key,))
audit_name = 'blueprint/' + data['meta']['sourceAudit']
audit = merged(audit_name)
assert audit['activeContracts'][identity] == read(PEER, audit_name)['activeContracts'][identity]
assert set(audit['activeContracts']) == after.keys()
audit.update(activeNodeCount=len(after), activeEdgeCount=len(edges(after)),
             statusCounts=dict(Counter(n['status'] for n in after.values())))
audit['freshMainReconciliation920f'] = entry
for key, node in after.items():
    assert audit['activeContracts'][key]['nodeSha256'] == builder.reviewed_action_digest(node), key
decisions = merged('blueprint/atomic/decisions.json')
manifest = merged('blueprint/atomic/manifest.json')
manifest['freshMainReconciliation920f'] = entry

areas = read(OURS, 'blueprint/layout_areas.json')
svg = builder.layout_element(read(OURS, 'blueprint/frozen_layout.json'))
peer_svg = builder.layout_element(read(PEER, 'blueprint/frozen_layout.json'))
assert node_groups(svg) == {k: v for k, v in node_groups(peer_svg).items() if k in after}
graph = svg.find(NS + 'g')
frames = [ET.tostring(g) for g in graph if g.get('class') in ('proof-area', 'proof-panel')]
for parent in list(svg.iter()):
    for child in list(parent):
        if child.get('class') == 'edge':
            parent.remove(child)
insert_at = next((i for i, g in enumerate(graph) if g.get('class') == 'node'), len(graph))
for source, target in sorted(edges(after)):
    group = ET.Element(NS + 'g', {'id': 'edge-920f-' + sha((source+'->'+target).encode())[:20], 'class': 'edge'})
    ET.SubElement(group, NS + 'title').text = source + '->' + target
    ET.SubElement(group, NS + 'path', {'fill': 'none', 'stroke': '#8c98a2', 'stroke-width': '0.7', 'd': 'M 0 0 L 1 1'})
    ET.SubElement(group, NS + 'polygon', {'fill': '#8c98a2', 'stroke': '#8c98a2', 'stroke-width': '0.7', 'points': '0,0 1,1 0,1'})
    graph.insert(insert_at, group)
    insert_at += 1
height = float(re.fullmatch(r'translate\(0 ([\d.]+)\)', graph.get('transform')).group(1))
routing = route_edges(graph, areas['areas'], float(svg.get('viewBox').split()[2]), height)
assert node_groups(svg) == {k: v for k, v in node_groups(peer_svg).items() if k in after}
assert frames == [ET.tostring(g) for g in graph if g.get('class') in ('proof-area', 'proof-panel')]
geometry = assert_geometry(svg, data, areas)

outputs = {'blueprint/milestones.json': encoded(data),
           'blueprint/atomic/catalogue.json': encoded(catalogue),
           'blueprint/atomic/decisions.json': encoded(decisions),
           'blueprint/atomic/manifest.json': encoded(manifest),
           audit_name: encoded(audit),
           'blueprint/frozen.json': encoded(builder.structure(data)),
           'blueprint/frozen_layout.json': encoded(builder.layout_data(svg)),
           'blueprint/layout_areas.json': encoded(areas)}
lock = read(OURS, 'blueprint/frozen.lock.json')
lock.update(nodes=688, edges=1697)
lock['reason'] = 'Compose reviewed nine-action reduction with peer identity-face promotion; preserve all surviving raw node, panel and area geometry, and route the exact combined dependency graph with the original router.'
for name in ('frozen.json', 'frozen_layout.json', 'layout_areas.json'):
    lock['files'][name] = sha(outputs['blueprint/' + name])
outputs['blueprint/frozen.lock.json'] = encoded(lock)
protected = {}
for path in ('blueprint/build.py', 'blueprint/template.html', 'blueprint/organized_layout.py',
             'blueprint/route_layout.py', 'blueprint/arrow_geometry.py', 'blueprint/geometry.py',
             'tools/lean/ci.py', 'tools/lean/lean_gate.py'):
    assert raw(OURS, path) == raw(PEER, path) == (ROOT / path).read_bytes(), path
    protected[path] = sha((ROOT / path).read_bytes())
history = 'blueprint/atomic/history/proof-reduction-920f-before.json'
assert (ROOT / history).read_bytes() == raw(OURS, history)
report = {**entry, 'beforeEdges': 1742, 'afterEdges': 1697,
          'retired': sorted(retired), 'changedConsumers': sorted(changed),
          'allOtherSurvivingNodesExactlyFreshMain': True,
          'allSurvivingAncestorsEqualFreshMainExceptNineRetirements': True,
          'identityNodeAndAuditContractExactlyFreshMain': True,
          'originalMigrationAndHistoryUnchanged': True,
          'geometry': geometry, 'routing': routing, 'protectedFiles': protected,
          'outputSha256': {p: sha(b) for p, b in outputs.items()}}
outputs[str(D / 'reconciliation.json')] = encoded(report)
for path, value in outputs.items():
    (ROOT / path).parent.mkdir(parents=True, exist_ok=True)
    (ROOT / path).write_bytes(value)
print(json.dumps({'before': counts(peer_nodes), 'after': counts(after),
                  'edges': [1742, 1697], 'geometryIssues': geometry.get('issue_counts')}, indent=2))
