#!/usr/bin/env python3
"""Apply one accepted mathematical status/dependency update to exact current main.

No Lean source, compiler/controller, other action, or broad layout change occurs.
Read baseline metadata from the explicit Git commit, not a historical snapshot.
Run the unchanged complete blueprint builder and write a receipt only on success.
"""
import argparse
import copy
from collections import Counter
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import re
import subprocess
import sys

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo', required=True, type=Path)
p.add_argument('--main', required=True)
p.add_argument('--acceptance', required=True, type=Path)
p.add_argument('--qualification', required=True, type=Path)
p.add_argument('--receipt', required=True, type=Path)
a = p.parse_args()
REPO = a.repo.resolve()
MAIN = a.main
SOURCE = 'd986ec3fb394e3b036dbe4626cebcf8cc6808ec0'
ID = 'continuation-homotopies--identity-face-count'
PREFIX = 'JainFirst/Unconditional/ContinuationIdentityFace/'
MODULES = ['Index', 'Stationary', 'Weights', 'Count', 'Selected', 'FrameGauge',
    'ExactConjugacy', 'PrescribedNormalizer', 'SameCompactTube', 'RetainedComparison',
    'NativeWeight', 'NativeCount', 'Audit']
NEEDS = ['cylindrical-test-curves--all-strip-regularity',
    'cylindrical-test-curves--selected-comparison-endpoints',
    'continuation-analysis--parameter-data', 'continuation-analysis--common-weight',
    'capped-weights--continuation-moving-track-labels',
    'cylindrical-comparison--autonomous-continuation-weights']
EVIDENCE = 'docs/validation/identity-face-count-969b/merge-validation-20261210/'
NEW_EVIDENCE = 'docs/validation/identity-face-count-969b/blueprint-promotion-d0/'
NS = '{http://www.w3.org/2000/svg}'
CORE = ['milestones.json', 'atomic/catalogue.json', 'atomic/decisions.json',
    'atomic/manifest.json', 'math-references.json', 'evidence/complete-source-audit.json',
    'frozen.json', 'frozen.lock.json', 'frozen_layout.json', 'layout_areas.json',
    'template.html', 'build.py', 'geometry.py', 'arrow_geometry.py', 'route_layout.py',
    'organized_layout.py', 'arrow-style-fixtures.json']


def sha(b):
    return hashlib.sha256(b).hexdigest()


def blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()


def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO)


def original(name):
    return git('show', MAIN + ':blueprint/' + name)


def read(name):
    return json.loads(original(name))


def dump(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + '\n')


def write(name, obj):
    dump(REPO / 'blueprint' / name, obj)


def walk(node):
    yield node
    for child in node['children']:
        yield from walk(child)


def shapes(layout):
    return {n['attributes']['id'].removeprefix('node-'): n
        for n in walk(layout) if n['attributes'].get('class') == 'node'}


def title(edge):
    return next(c['text'] for c in edge['children'] if c['tag'] == NS + 'title')


def edges(layout):
    return {title(n): n for n in walk(layout) if n['attributes'].get('class') == 'edge'}


def geometry(node):
    attrs = next(c['attributes'] for c in walk(node) if c['tag'] == NS + 'ellipse')
    return {k: float(attrs[k]) for k in ('cx', 'cy', 'rx', 'ry')}


def element(tag, attributes=None, text=None):
    return {'tag': NS + tag, 'attributes': attributes or {}, 'text': text,
        'tail': '\n', 'children': []}


def arrow(source, target, nodes, panel, area):
    x, y = geometry(nodes[source]), geometry(nodes[target])
    dx, dy = y['cx'] - x['cx'], y['cy'] - x['cy']
    start_t = 1 / math.sqrt((dx/x['rx'])**2 + (dy/x['ry'])**2)
    end_t = 1 / math.sqrt((dx/y['rx'])**2 + (dy/y['ry'])**2)
    start = x['cx'] + start_t*dx, x['cy'] + start_t*dy
    tip = y['cx'] - end_t*dx, y['cy'] - end_t*dy
    ux, uy = dx/math.hypot(dx, dy), dy/math.hypot(dx, dy)
    end = tip[0] - 5.5*ux, tip[1] - 5.5*uy
    wings = (end[0]-1.925*uy, end[1]+1.925*ux), (end[0]+1.925*uy, end[1]-1.925*ux)
    local = panel[source] == panel[target]
    stroke, width = ('#8c98a2', '0.7') if local else ('#aebbc6', '0.6')
    label = source + '->' + target
    edge = element('g', {'id': 'edge-identity-count-'+sha(label.encode())[:20],
        'class': 'edge', 'opacity': '.72' if local else '.28',
        'data-cross-area': str(area[source] != area[target]).lower(),
        'data-cross-panel': str(not local).lower()})
    edge['children'] = [element('title', text=label), element('path', {'fill': 'none',
        'stroke': stroke, 'stroke-width': width,
        'd': f'M {start[0]:.6f},{start[1]:.6f} L {end[0]:.6f},{end[1]:.6f}'}),
        element('polygon', {'fill': stroke, 'stroke': stroke, 'stroke-width': width,
        'points': ' '.join(f'{a:.6f},{b:.6f}' for a, b in (tip, *wings, tip))})]
    return edge


def action_digest(node):
    generated = {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
    return sha(json.dumps({k:v for k,v in node.items() if k not in generated},
        ensure_ascii=False, sort_keys=True).encode())


assert git('rev-parse', 'HEAD').decode().strip() == MAIN
assert MAIN == 'd0eb4194ef0ad38fbeefc694eb0502cbf4e5ef9c', 'Review a new main before rebinding'
assert all((REPO/'blueprint'/name).read_bytes() == original(name) for name in CORE), 'Baseline metadata drift'
accepted = json.loads(a.acceptance.read_bytes())
qualification = json.loads(a.qualification.read_bytes())
assert accepted['status'] == 'accepted-source-and-original-contract'
assert accepted['compiled_source'] == SOURCE and accepted['run'] == 48574458136
assert accepted['attempt'] == 1 and accepted['successful_round'] == 3
assert (accepted['fresh_roots'], accepted['implementation_roots'], accepted['public_heads'],
    accepted['expanded_definitions'], accepted['actual_origin_declarations'],
    accepted['private_declarations'], accepted['exported_declarations']) == (13, 12, 70, 6, 473, 331, 142)
assert qualification['current_main'] == MAIN and qualification['accepted_compiled_source'] == SOURCE
assert qualification['owned_sources_match_accepted_d986'] is True
qtrees = qualification['tree_equality']
assert qtrees['all_tree_responses_complete_and_not_truncated'] is True
assert qtrees['root_lean_aggregator']['unchanged'] is True
assert qtrees['unconditional']['all_121_existing_entries_modes_types_and_oids_identical'] is True
assert qtrees['tools']['existing_blob_changes'] == qtrees['ci']['existing_blob_changes'] == []
for path, pin in qualification['configuration'].items():
    assert git('rev-parse', MAIN+':'+path).decode().strip() == pin['git_blob'], path
pin = qualification['contribution']
assert git('rev-parse', MAIN+':'+pin['path']).decode().strip() == pin['git_blob']
for path, key in [('JainFirst','jainfirst'),('JainFirst/Unconditional','unconditional'),('tools','tools'),('ci','ci')]:
    assert git('rev-parse', MAIN+':'+path).decode().strip() == qtrees[key]['after_tree'], path
records = []
for module in MODULES:
    path = PREFIX + module + '.lean'
    raw = (REPO/path).read_bytes()
    tested = accepted['owned_sources']['JainFirst.Unconditional.ContinuationIdentityFace.'+module]
    assert tested['path'] == path and tested['git_blob'] == blob(raw) and tested['sha256'] == sha(raw), path
    records.append({'path':path, 'gitBlob':blob(raw), 'sourceSha256':sha(raw), 'activeSupport':[ID]})

data = read('milestones.json')
before = copy.deepcopy(data)
node = next(n for n in data['nodes'] if n['id'] == ID)
old_node = copy.deepcopy(node)
assert action_digest(node) == 'f46b44f09305bb3c41ab657273455029f38e644673a370dc90ee67099ff60456'
assert len(data['nodes']) == 697 and Counter(n['status'] for n in data['nodes']) == {'proved':604, 'open':82, 'conditional':11}
assert all(next(n for n in data['nodes'] if n['id'] == key)['status'] == 'proved' for key in NEEDS)
node.update(status='proved', needs=NEEDS,
    files=list(dict.fromkeys(node['files']+[PREFIX+m+'.lean' for m in MODULES])),
    evidence='Formalized with the original statement and assumptions. In NativeCount.lean, selectedNativeIdentity_index_zero_iff_stationary, '
    'selectedNativeIdentity_fibre_subsingleton, selectedNativeIdentity_fibre_isEmpty_of_ne and '
    'selectedNativeIdentity_existsUnique_with_weight use the literal existing select_retainedStageSection '
    'at the original common weight for every complete chord pair, every proper stage including the empty '
    'stage, both retained profiles/comparison members and every relative parameter. RetainedComparison '
    'derives the Fredholm property and index of the originally supplied packet stateDerivative from its '
    'actual physical readout and ordinary certificate. The bounded full first-jet frame gauge, prescribed '
    'normalizer and same-compact-tube derivative comparison add no target index/Fredholm premise or '
    'replacement selector. Ordinary all-strip regularity excludes nonstationary index zero; retained '
    'stationary strips have index zero, and NativeWeight evaluates the original installed coefficient on '
    'their zero class to one. The chosen proof uses the six displayed Formalized inputs and does not '
    'need construction of a finite continuation operator or general parameter-Fredholm realization. '
    'Exact merged source d986ec3fb394e3b036dbe4626cebcf8cc6808ec0 passed run 48574458136, attempt 1, round 3: '
    'all 12 implementation roots and all 13 fresh strict roots including Audit; 473 actual-origin '
    'declarations (331 private, 142 exported), 70 full public types and six expanded bodies, with only '
    'propext, Classical.choice, Quot.sound. Original-contract and complete evidence reviews are in '
    + EVIDENCE + 'acceptance.json. The current-main source/configuration equivalence and target-only '
    'metadata migration are recorded in ' + NEW_EVIDENCE + 'accepted-migration.json.')
binding = data['meta']['derivedWitnessBindings']['canonicalContinuationOperator']
assert binding['consumers'].count(ID) == 1
binding['consumers'].remove(ID)
binding['construction'] = binding['construction'].replace('all nine consumers', 'all eight consumers')
write('milestones.json', data)

summary = {'runtimeAcceptance':'accepted-source-and-original-contract', 'baseline':MAIN,
    'sourceCommit':SOURCE, 'action':ID, 'originalStatementAndAssumptionsUnchanged':True,
    'peerStatusAndEvidencePreserved':True, 'beforeCounts':dict(Counter(n['status'] for n in before['nodes'])),
    'afterCounts':dict(Counter(n['status'] for n in data['nodes'])), 'nodes':len(data['nodes']),
    'beforeEdges':sum(len(n['needs']) for n in before['nodes']),
    'afterEdges':sum(len(n['needs']) for n in data['nodes']), 'run':48574458136, 'attempt':1,
    'successfulRound':3, 'artifact':16421193508,
    'artifactSha256':'56e8d9f77ebe953970b700a667cf0b9bd1848168f78e67df7415fdc29129cf84',
    'rawAuditSha256':'69a89ccb287bf8d8cd40b6ca9bd6bd85ab92c0c43d020b03f9dc3340c7ea914b',
    'inputQualificationSha256':sha(a.qualification.read_bytes()),
    'acceptanceRecord':EVIDENCE+'acceptance.json'}
catalogue = read('atomic/catalogue.json')
assert sum(n['id'] == ID for n in catalogue['nodes']) == 1
catalogue['nodes'] = [copy.deepcopy(node) if n['id'] == ID else n for n in catalogue['nodes']]
assert 'identityFaceCount969b' not in catalogue['sourceEvidence']
catalogue['sourceEvidence']['identityFaceCount969b'] = {**summary, 'current':True, 'records':records}
write('atomic/catalogue.json', catalogue)
decisions = read('atomic/decisions.json')
decisions['nodes'][ID]['reason'] += (' Original-selector count completion accepted at '+SOURCE+
    '; original statement and assumptions preserved verbatim. The six actual proved prerequisites '
    'replace the former finite-count route. See '+EVIDENCE+'acceptance.json and '+NEW_EVIDENCE+'accepted-migration.json.')
write('atomic/decisions.json', decisions)

audit = read('evidence/complete-source-audit.json')
review = audit['activeContracts'][ID]
review['nodeSha256'] = action_digest(node)
review['reviewBasis'] += [EVIDENCE+'contract-referee/actual-final-original-contract-acceptance.md',
    EVIDENCE+'evidence-referee/final-mechanical-acceptance.md', NEW_EVIDENCE+'accepted-migration.json']
checks = [('RetainedComparison','retainedNativeSection_fredholm_index','Any original supplied native packet; exact physical readout and ordinary regularity, without a supplied target index or Fredholm premise.'),
    ('FrameGauge','fredholm_index_of_exact_fibreGauge','Explicit inverse bounded maps on full weighted raw first jets; only original ordinary Fredholmness.'),
    ('ExactConjugacy','linearizations_fredholm_index_eq_of_same_normalization','Same physical zero-H strip and prescribed normalizer; exact coefficient conjugacy.'),
    ('SameCompactTube','identity_fderiv_eq_certifiedLinearization_of_same_compactTube_planes','Literal identity readout and continuity on the same compact tube; original completed planes retained.'),
    ('NativeWeight','nativeZero_stationary_installedWeight_eq_one','Same-square labelled-class equality and unchanged installed character; stationary class zero gives one.'),
    ('NativeCount','selectedNativeIdentity_index_zero_iff_stationary','Literal existing selector and original packet S/hStage/hIncoming, unchanged weight and both-profile rates.'),
    ('NativeCount','selectedNativeIdentity_fibre_subsingleton','Entire original native fixed-endpoint fibre, without selecting a component or representative.'),
    ('NativeCount','selectedNativeIdentity_fibre_isEmpty_of_ne','Every ordered pair of distinct complete original chords.'),
    ('NativeCount','selectedNativeIdentity_existsUnique_with_weight','Every original complete chord, both original profiles, unchanged comparison and relative parameters, original selector and coefficient; unique stationary strip with weight one.')]
for module, declaration, hypotheses in checks:
    path = PREFIX+module+'.lean'
    line = next(i for i,t in enumerate((REPO/path).read_text().splitlines(),1)
        if re.match(r'(?:theorem|def) '+re.escape(declaration)+r'\b',t))
    review['sourceChecks'].append({'path':path,'declaration':declaration,'line':line,
        'materialHypotheses':hypotheses,'role':'proof'})
for record in records:
    prior = audit['sourceSha256'].get(record['path'])
    assert prior is None or prior == record['sourceSha256']
    audit['sourceSha256'][record['path']] = record['sourceSha256']
audit['activeEdgeCount'] = summary['afterEdges']
audit['statusCounts'] = summary['afterCounts']
assert audit['activeNodeCount'] == summary['nodes']
audit['identityFaceCount969b'] = summary
write('evidence/complete-source-audit.json', audit)
manifest = read('atomic/manifest.json')
manifest['identityFaceCount969b'] = summary
write('atomic/manifest.json', manifest)

layout = read('frozen_layout.json')
old_layout = copy.deepcopy(layout)
nodes = shapes(layout)
areas = read('layout_areas.json')['areas']
panel = {key:p['id'] for area in areas for p in area['panels'] for key in p['nodeIds']}
area = {key:area['id'] for area in areas for p in area['panels'] for key in p['nodeIds']}
target_before = geometry(nodes[ID])
conflicts = [key for key in NEEDS if panel[key] == panel[ID]
    and geometry(nodes[key])['cy'] >= target_before['cy']]
assert conflicts == [], 'Current baseline needs an explicitly reviewed position adjustment'
removed = {key+'->'+ID for key in old_node['needs']}
for item in walk(layout):
    item['children'] = [c for c in item['children']
        if not(c['attributes'].get('class') == 'edge' and title(c) in removed)]
outgoing = [(key,e) for key,e in edges(layout).items() if key.startswith(ID+'->')]
assert len(outgoing) == 1 and outgoing[0][0] == ID+'->continuation-homotopies--weighted-boundary'
outgoing_name, outgoing = outgoing[0]
container = next(e for e in walk(layout) if outgoing in e['children'])
at = next(i for i,c in enumerate(container['children']) if c['attributes'].get('class') == 'node')
container['children'][at:at] = [arrow(key,ID,nodes,panel,area) for key in NEEDS]
from selective_identity_routes import reroute
layout, routing_report = reroute(layout,old_layout,read('layout_areas.json'),
    [key+'->'+ID for key in NEEDS],REPO/'blueprint')
nodes = shapes(layout)
write('frozen_layout.json',layout)
write('frozen.json',{'groups':data['meta']['groups'],
    'nodes':[{k:n[k] for k in ('id','title','group','needs')} for n in data['nodes']]})
lock = read('frozen.lock.json')
lock['reason'] += (' Accepted identity-face-count completion under the user authorization to formalize '
    'the largest paper-close gaps, reduce to established prerequisites and publish repository progress. '
    'Only this action replaces its four old inputs with six actual proved prerequisites. The current '
    'layout already orders every new prerequisite above this target, so every node position, size and '
    'text object remains exact. Only the six new incoming arrows use the unchanged shared atlas router, '
    'with every unaffected original raw spine reserved after byte-exact baseline route replay. '
    'All node and surviving edge objects, panels, areas, viewport and the current page template '
    'remain exact. The current bottom-exit/top-entry, smooth shared geometry, obstacle and opposing-lane '
    'gates remain unchanged. No broad relayout or builder exception is used. See '
    +NEW_EVIDENCE+'accepted-migration.json.')
lock['edges'] = summary['afterEdges']
lock['files'] = {name:sha((REPO/'blueprint'/name).read_bytes()) for name in lock['files']}
write('frozen.lock.json',lock)

spec = importlib.util.spec_from_file_location('identity_count_builder',REPO/'blueprint/build.py')
builder = importlib.util.module_from_spec(spec)
spec.loader.exec_module(builder)
builder.validate_action_inputs(data)
builder.fixed_graph(data)
routing_report['geometryGateStillRequired'] = False
live = {n['id']:n for n in data['nodes']}
assert all(n == live[n['id']] for n in before['nodes'] if n['id'] != ID)
assert node['statement'] == old_node['statement'] and node['assumptions'] == old_node['assumptions']
assert all(n == nodes[key] for key,n in shapes(old_layout).items())
old_edges, new_edges = edges(old_layout), edges(layout)
assert all(e == new_edges[key] for key,e in old_edges.items()
    if key not in removed)
g = geometry(nodes[ID])
overlaps = []
for key,n in nodes.items():
    if key == ID or not any(c['tag'] == NS+'ellipse' for c in walk(n)):
        continue
    h = geometry(n)
    if abs(g['cx']-h['cx']) < g['rx']+h['rx'] and abs(g['cy']-h['cy']) < g['ry']+h['ry']:
        overlaps.append(key)
assert not overlaps
successor = geometry(nodes['continuation-homotopies--weighted-boundary'])
gap = successor['cy']-successor['ry']-(g['cy']+g['ry'])
assert gap > 30
for name in ['math-references.json','layout_areas.json','template.html','build.py',
        'geometry.py','arrow_geometry.py','route_layout.py','organized_layout.py','arrow-style-fixtures.json']:
    assert (REPO/'blueprint'/name).read_bytes() == original(name)
assert all(blob((REPO/r['path']).read_bytes()) == r['gitBlob'] for r in records)
build = subprocess.run([sys.executable, '-B', str(REPO/'blueprint/build.py')],
    cwd=REPO, capture_output=True, text=True, check=True)
assert not build.stderr, build.stderr
receipt = {**summary, 'kind':'accepted-original-action-metadata-migration', 'sourceFiles':records,
    'oldNode':old_node, 'acceptedNode':node, 'oldActionDigest':action_digest(old_node),
    'newActionDigest':action_digest(node), 'targetBefore':target_before, 'targetAfter':g,
    'samePanelOrderingConflictsBefore':conflicts, 'allNodeObjectsUnchanged':True, 'unchangedNodeObjects':len(nodes),
    'unchangedSurvivingEdgeObjects':len(old_edges)-len(removed),
    'removedArrows':sorted(removed), 'addedArrows':sorted(set(new_edges)-set(old_edges)),
    'changedSurvivingArrow':None, 'overlaps':overlaps, 'successorBoundingBoxGap':round(gap,6),
    'historicalGraphReplayed':False, 'peerRemovalsPreserved':True, 'leanSourcesChanged':False,
    'normalBuilderAndHeaderTemplateUnchanged':True, 'routing':routing_report,
    'completeBuilderStillRequired':False,
    'normalBuilder':{'command':['python3','-B','blueprint/build.py'], 'exitCode':0,
        'stdout':build.stdout, 'stderr':build.stderr},
    'geometryAuditSha256':sha((REPO/'blueprint/layout-audit.json').read_bytes()),
    'baselineCoreSha256':{name:sha(original(name)) for name in CORE},
    'candidateCoreSha256':{name:sha((REPO/'blueprint'/name).read_bytes()) for name in CORE}}
dump(a.receipt,receipt)
print(json.dumps({k:receipt[k] for k in ['baseline','sourceCommit','nodes','beforeCounts','afterCounts',
    'beforeEdges','afterEdges','targetBefore','targetAfter','unchangedNodeObjects',
    'unchangedSurvivingEdgeObjects','successorBoundingBoxGap']},indent=2))
