#!/usr/bin/env python3
"""Independent read-only review of the exact one-action metadata migration."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET

p = argparse.ArgumentParser()
p.add_argument('--repo', required=True, type=Path)
p.add_argument('--main', required=True)
p.add_argument('--acceptance', required=True, type=Path)
p.add_argument('--output', required=True, type=Path)
a = p.parse_args()
R, MAIN = a.repo, a.main
ID = 'continuation-homotopies--identity-face-count'
NEEDS = ['cylindrical-test-curves--all-strip-regularity',
         'cylindrical-test-curves--selected-comparison-endpoints',
         'continuation-analysis--parameter-data', 'continuation-analysis--common-weight',
         'capped-weights--continuation-moving-track-labels',
         'cylindrical-comparison--autonomous-continuation-weights']

def git(*args):
    return subprocess.check_output(['git', *args], cwd=R)

def raw_before(path):
    return git('show', MAIN + ':' + path)

def before(path):
    return json.loads(raw_before(path))

def after(path):
    return json.loads((R / path).read_bytes())

def changed(x, y):
    return sorted(k for k in set(x) | set(y) if x.get(k) != y.get(k))

old, new = before('blueprint/milestones.json'), after('blueprint/milestones.json')
on = {n['id']:n for n in old['nodes']}
nn = {n['id']:n for n in new['nodes']}
assert len(old['nodes']) == len(new['nodes']) == len(on) == len(nn) == 697
assert set(on) == set(nn) and changed(on, nn) == [ID]
assert changed(on[ID], nn[ID]) == ['evidence', 'files', 'needs', 'status']
assert on[ID]['status'] == 'open' and nn[ID]['status'] == 'proved'
assert nn[ID]['needs'] == NEEDS and all(nn[n]['status'] == 'proved' for n in NEEDS)
assert (nn[ID]['statement'], nn[ID]['assumptions']) == (on[ID]['statement'], on[ID]['assumptions'])
assert changed(old['meta'], new['meta']) == ['derivedWitnessBindings']
ob = old['meta']['derivedWitnessBindings']; nb = new['meta']['derivedWitnessBindings']
assert changed(ob, nb) == ['canonicalContinuationOperator']
ob, nb = ob['canonicalContinuationOperator'], nb['canonicalContinuationOperator']
assert changed(ob, nb) == ['construction', 'consumers']
assert nb['consumers'] == [x for x in ob['consumers'] if x != ID]
assert nb['construction'] == ob['construction'].replace('all nine consumers', 'all eight consumers')
seen, active = set(), set()
def visit(name):
    assert name in nn and name not in active
    if name in seen:
        return
    active.add(name)
    for dep in nn[name]['needs']:
        visit(dep)
    active.remove(name)
    seen.add(name)
visit(new['meta']['proofRoot'])
assert seen == set(nn)

oc = before('blueprint/atomic/catalogue.json'); nc = after('blueprint/atomic/catalogue.json')
ocn = {n['id']:n for n in oc['nodes']}; ncn = {n['id']:n for n in nc['nodes']}
assert set(ocn) == set(ncn) and changed(ocn, ncn) == [ID] and ncn[ID] == nn[ID]
assert all(nc['sourceEvidence'][k] == v for k,v in oc['sourceEvidence'].items())
assert set(nc['sourceEvidence']) - set(oc['sourceEvidence']) == {'identityFaceCount969b'}
od = before('blueprint/atomic/decisions.json'); nd = after('blueprint/atomic/decisions.json')
assert changed(od['nodes'], nd['nodes']) == [ID]
om = before('blueprint/atomic/manifest.json'); nm = after('blueprint/atomic/manifest.json')
assert all(nm[k] == v for k,v in om.items()) and set(nm)-set(om) == {'identityFaceCount969b'}
oa = before('blueprint/evidence/complete-source-audit.json'); na = after('blueprint/evidence/complete-source-audit.json')
assert changed(oa['activeContracts'], na['activeContracts']) == [ID]
assert all(na['sourceSha256'].get(k) == v for k,v in oa['sourceSha256'].items())
assert len(set(na['sourceSha256']) - set(oa['sourceSha256'])) == 13
digest = hashlib.sha256(json.dumps(nn[ID], ensure_ascii=False, sort_keys=True).encode()).hexdigest()
assert na['activeContracts'][ID]['nodeSha256'] == digest

def walk(node):
    yield node
    for c in node.get('children', []):
        yield from walk(c)

def groups(layout, kind):
    result = {}
    for node in walk(layout):
        if node.get('attributes', {}).get('class') != kind:
            continue
        title = next(c['text'] for c in node['children'] if c['tag'].split('}')[-1] == 'title')
        assert title not in result
        result[title] = node
    return result

ol, nl = before('blueprint/frozen_layout.json'), after('blueprint/frozen_layout.json')
os, ns = groups(ol, 'node'), groups(nl, 'node')
oe, ne = groups(ol, 'edge'), groups(nl, 'edge')
assert set(os) == set(ns) == set(nn) and changed(os, ns) == []
removed, added = sorted(set(oe)-set(ne)), sorted(set(ne)-set(oe))
assert removed == sorted(x+'->'+ID for x in on[ID]['needs'])
assert added == sorted(x+'->'+ID for x in NEEDS)
changed_edges = sorted(k for k in set(oe)&set(ne) if oe[k] != ne[k])
assert changed_edges == []

def shape(node, kind):
    return [c['attributes'] for c in walk(node) if c['tag'].split('}')[-1] == kind]

assert os == ns
assert len(set(oe) & set(ne)) == 1736
assert oe[ID+'->continuation-homotopies--weighted-boundary'] == ne[ID+'->continuation-homotopies--weighted-boundary']
# Full saved objects, not just bounding boxes, must retain the current UI work.
def without_edges(node):
    return {**node, 'children':[without_edges(c) for c in node.get('children', [])
                               if c.get('attributes', {}).get('class') != 'edge']}
assert without_edges(ol) == without_edges(nl)

def bounds(node):
    ell = shape(node, 'ellipse')
    if ell:
        return {k:float(ell[0][k]) for k in ('cx','cy','rx','ry')}
    points = [tuple(map(float,p.split(','))) for p in shape(node, 'polygon')[0]['points'].split()]
    xs, ys = [p[0] for p in points], [p[1] for p in points]
    return {'cx':(min(xs)+max(xs))/2,'cy':(min(ys)+max(ys))/2,'rx':(max(xs)-min(xs))/2,'ry':(max(ys)-min(ys))/2}

geometries = {k:bounds(v) for k,v in ns.items()}
g = geometries[ID]
overlaps = [k for k,h in geometries.items() if k != ID and
            abs(g['cx']-h['cx']) < g['rx']+h['rx'] and abs(g['cy']-h['cy']) < g['ry']+h['ry']]
assert not overlaps
areas = after('blueprint/layout_areas.json')['areas']
panels = {k:p['id'] for area in areas for p in area['panels'] for k in p['nodeIds']}
assert set(panels) == set(nn)
for edge in ne:
    s,t = edge.split('->')
    assert panels[s] != panels[t] or geometries[s]['cy'] < geometries[t]['cy'], edge

unchanged = ['blueprint/build.py','blueprint/organized_layout.py','blueprint/template.html',
             'blueprint/archive_template.html','blueprint/layout_areas.json','blueprint/math-references.json',
             'AGENTS.md', 'blueprint/geometry.py', 'blueprint/arrow_geometry.py', 'blueprint/route_layout.py',
             'blueprint/arrow-style-fixtures.json', 'blueprint/test_geometry.py',
             'blueprint/test_layout.py', 'blueprint/test_smooth_gate.py']
for path in unchanged:
    assert (R/path).read_bytes() == raw_before(path), path
accepted = json.loads(a.acceptance.read_bytes())
assert accepted['compiled_source'] == 'd986ec3fb394e3b036dbe4626cebcf8cc6808ec0'
for module, rec in accepted['owned_sources'].items():
    raw = (R/rec['path']).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == rec['sha256']
    assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest() == rec['git_blob']
assert not git('diff','--name-only',MAIN,'--','JainFirst','JainFirst.lean','paper','tools','ci','lean-toolchain','lakefile.toml','lake-manifest.json').strip()

html = (R/'blueprint/index.html').read_text()
start = html.index('const data = ') + len('const data = ')
rendered, _ = json.JSONDecoder().raw_decode(html[start:])
rn = {n['id']:n for n in rendered['nodes']}
assert set(rn) == set(nn)
for name, node in nn.items():
    assert all(rn[name][k] == v for k,v in node.items()), name
assert rendered['meta']['source_digest'] == hashlib.sha256((R/'blueprint/milestones.json').read_bytes()).hexdigest()
svg = ET.parse(R/'blueprint/dependency_graph.svg').getroot()
svg_ns = '{http://www.w3.org/2000/svg}'
links = [n for n in svg.iter(svg_ns+'g') if n.get('id') == 'node-'+ID]
assert len(links) == 1
title = next(n.get('{http://www.w3.org/1999/xlink}title') for n in links[0].iter(svg_ns+'a'))
assert 'Formalized' in title and 'Open' not in title
# Preserve current main's paint-order fix on the actual generated SVG.
svg_graph = svg.find(svg_ns+'g')
assert svg_graph is not None
def paint_layer(child):
    roles=child.get('class','').split()
    return 2 if 'node' in roles else 1 if 'edge' in roles else 0
layers=[paint_layer(child) for child in svg_graph]
assert layers == sorted(layers), 'Current paint order must remain backgrounds/arrows/nodes'


paths = git('diff','--name-only',MAIN,'--','blueprint').decode().splitlines()
allowed = ['blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
           'blueprint/atomic/decisions.json', 'blueprint/atomic/manifest.json',
           'blueprint/evidence/complete-source-audit.json', 'blueprint/frozen.json',
           'blueprint/frozen.lock.json', 'blueprint/frozen_layout.json',
           'blueprint/index.html', 'blueprint/dependency_graph.svg', 'blueprint/layout-audit.json']
assert set(paths) == set(allowed), paths
geometry_audit = after('blueprint/layout-audit.json')
assert geometry_audit['issues'] == {} and geometry_audit['issue_counts'] == {}
assert geometry_audit['counts'] == {'nodes':697, 'edges':1742, 'panels':34, 'areas':7,
                                    'crossing_edges':0, 'crossing_pairs':0, 'own_node_excursions':0}
assert all(geometry_audit['direction_checks'][key] == 1742 for key in
           ['bottom_exits','top_entries','downward_departures','downward_arrivals'])
assert geometry_audit['arrow_geometry']['style'] == 'atlas-quadratic-v1'
assert geometry_audit['arrow_geometry']['edges'] == 1742
assert geometry_audit['arrow_geometry']['joins_checked'] == 27540
assert all(geometry_audit['route_sharing'][key] == 0 for key in
           ['opposing_straight_overlaps','opposing_curve_overlaps','opposing_edge_pairs'])
for name, value in geometry_audit['files'].items():
    assert hashlib.sha256((R/'blueprint'/name).read_bytes()).hexdigest() == value, name
receipt_path = 'docs/validation/identity-face-count-969b/blueprint-promotion-c20/accepted-migration.json'
receipt = after(receipt_path)
assert receipt['baseline'] == MAIN == 'c20e46f64a5e43459fbe78bf68847610b2a07e14'
assert receipt['sourceCommit'] == accepted['compiled_source']
assert receipt['completeBuilderStillRequired'] is False
assert receipt['normalBuilder']['command'] == ['python3','-B','blueprint/build.py']
assert receipt['normalBuilder']['exitCode'] == 0 and not receipt['normalBuilder']['stderr']
assert receipt['normalBuilder']['stdout']
assert receipt['allNodeObjectsUnchanged'] is True and receipt['unchangedNodeObjects'] == 697
assert receipt['unchangedSurvivingEdgeObjects'] == 1736 and receipt['changedSurvivingArrow'] is None
assert receipt['targetBefore'] == receipt['targetAfter']
assert receipt['routing']['baselinePathAndArrowheadEquality'] is True
assert receipt['routing']['reservedUnchangedRoutes'] == 1736
assert receipt['routing']['reroutedEdges'] == added
assert receipt['routing']['commonRoutingCodeModified'] is False
assert receipt['routing']['geometryGateStillRequired'] is False
assert receipt['geometryAuditSha256'] == hashlib.sha256((R/'blueprint/layout-audit.json').read_bytes()).hexdigest()
assert collections.Counter(n['status'] for n in old['nodes']) == {'proved':604,'open':82,'conditional':11}
assert collections.Counter(n['status'] for n in new['nodes']) == {'proved':605,'open':81,'conditional':11}
assert len(oe) == 1740 and len(ne) == 1742

report = {'decision':'accept-exact-one-action-metadata-and-rendered-update',
          'baseline':MAIN,'compiled_source':accepted['compiled_source'],'action':ID,
          'active_nodes':len(nn),'catalogue_nodes':len(ncn),'peer_node_records_unchanged':len(nn)-1,
          'before_status_counts':dict(collections.Counter(n['status'] for n in old['nodes'])),
          'after_status_counts':dict(collections.Counter(n['status'] for n in new['nodes'])),
          'original_statement_and_assumptions_verbatim':True,'peer_removals_preserved':True,
          'exact_six_proved_dependencies':NEEDS,'acyclic_full_proof_closure_preserved':True,
          'before_edges':len(oe),'after_edges':len(ne),
          'unrelated_surviving_edge_objects_unchanged':sum(oe[k] == ne[k] for k in set(oe)&set(ne)),
          'all_node_objects_unchanged':len(ns),'target_vertical_shift':0,'outgoing_route_unchanged':True,
          'new_node_overlaps':overlaps,'within_panel_ordering_passed':True,
          'owned_d986_sources_unchanged':len(accepted['owned_sources']),
          'lean_paper_controllers_and_configs_unchanged':True,
          'normal_builder_templates_areas_and_references_unchanged':unchanged,
          'actual_rendered_html_and_svg_reconciled':True,
          'current_svg_paint_order_backgrounds_arrows_nodes_preserved':True,
          'unchanged_current_full_builder_exit_code':receipt['normalBuilder']['exitCode'],
          'all_current_geometry_checks_passed':True,
          'actual_geometry_counts':geometry_audit['counts'],
          'actual_direction_checks':geometry_audit['direction_checks'],
          'actual_arrow_geometry':geometry_audit['arrow_geometry'],
          'actual_opposing_route_pairs':geometry_audit['route_sharing']['opposing_edge_pairs'],
          'migration_receipt_sha256':hashlib.sha256((R/receipt_path).read_bytes()).hexdigest(),
          'geometry_audit_sha256':hashlib.sha256((R/'blueprint/layout-audit.json').read_bytes()).hexdigest(),
          'modified_blueprint_files':{path:hashlib.sha256((R/path).read_bytes()).hexdigest() for path in paths}}
a.output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps(report,indent=2))
