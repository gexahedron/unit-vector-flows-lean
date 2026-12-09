#!/usr/bin/env python3
"""Read-only verification of the approved isolated blueprint candidate/build."""
import collections
import hashlib
import json
import os
import re
from pathlib import Path
import xml.etree.ElementTree as ET

R = Path('/home/agent/jain-830f/review')
S = R / 'blueprint-stage-1e896e8'
B = R / 'blueprint-before-1e896e8'
C = R / 'blueprint-candidates-1e896e8'
ACTION = 'continuation-maps--breaking-equation-continuity'
RECORD = 'continuationEquationContinuity830f'
META = ['blueprint/milestones.json', 'blueprint/evidence/complete-source-audit.json',
        'blueprint/atomic/catalogue.json']
GENERATED = ['blueprint/index.html', 'blueprint/dependency_graph.svg',
             'blueprint/archived.html', 'blueprint/bundled.html']

def sha(b):
    return hashlib.sha256(b).hexdigest()

def read(p):
    return json.loads(p.read_bytes())

def bind(p):
    b = p.read_bytes()
    return {'path': str(p), 'bytes': len(b), 'sha256': sha(b)}

envelope = read(R / 'blueprint-acceptance-input-b7e3f-830f.approved.json')
assert sha((R / 'blueprint-acceptance-input-b7e3f-830f.approved.json').read_bytes()) == 'e832a397a1972a9a645ba6976e165097fe787df07c510bcd6fd66e6807c34947'
assert sha((R / 'prepare-blueprint-acceptance-830f.py').read_bytes()) == 'c28d7372ac53d372c75e2f77f544ac26ab71051612ec0cb3e93da7051e5b7e43'
candidate = read(C / 'candidate-report.json')
contribution = read(S / 'ci/lean/contributions/continuation-equation-continuity-20261209-830f.json')
owned_order = [x.replace('.', '/') + '.lean' for x in contribution['roots'] + contribution['audits']]
assert set(owned_order) == set(envelope['ownedSourceSha256'])
original = {n: read(B / n) for n in META}
current = {n: read(S / n) for n in META}
for n in META:
    assert sha((B / n).read_bytes()) == envelope['base_snapshot']['metadata'][n]['sha256']
    assert (S / n).read_bytes() == (C / n).read_bytes()
    assert sha((S / n).read_bytes()) == candidate['outputs'][n]

old_nodes = original[META[0]]['nodes']
new_nodes = current[META[0]]['nodes']
assert len(old_nodes) == len(new_nodes) == 791
assert {k:v for k,v in original[META[0]].items() if k != 'nodes'} == {k:v for k,v in current[META[0]].items() if k != 'nodes'}
for old, new in zip(old_nodes, new_nodes):
    assert old['id'] == new['id']
    if old['id'] == ACTION:
        assert old['status'] == 'open' and new['status'] == 'proved'
        assert {k:v for k,v in old.items() if k not in {'status','files','evidence'}} == {k:v for k,v in new.items() if k not in {'status','files','evidence'}}
        assert new['files'] == list(dict.fromkeys(old['files'] + owned_order))
    else:
        assert old == new
own = next(n for n in new_nodes if n['id'] == ACTION)
old_catalogue, new_catalogue = original[META[2]], current[META[2]]
assert len(old_catalogue['nodes']) == len(new_catalogue['nodes']) == 1293
assert {k:v for k,v in old_catalogue.items() if k != 'nodes'} == {k:v for k,v in new_catalogue.items() if k != 'nodes'}
for old, new in zip(old_catalogue['nodes'], new_catalogue['nodes']):
    assert new == (own if old['id'] == ACTION else old)

old_audit, new_audit = original[META[1]], current[META[1]]
assert set(new_audit) == set(old_audit) | {RECORD}
for key, value in old_audit.items():
    if key not in {'activeContracts','sourceSha256','reviewFiles','statusCounts'}:
        assert new_audit[key] == value
for key, value in old_audit['activeContracts'].items():
    if key != ACTION:
        assert new_audit['activeContracts'][key] == value
old_contract = old_audit['activeContracts'][ACTION]
new_contract = new_audit['activeContracts'][ACTION]
assert set(old_contract) == set(new_contract)
for key, value in old_contract.items():
    if key not in {'nodeSha256','reviewBasis','sourceChecks'}:
        assert new_contract[key] == value
assert new_contract['reviewBasis'] == old_contract['reviewBasis'] + [RECORD]
assert new_contract['sourceChecks'][:len(old_contract['sourceChecks'])] == old_contract['sourceChecks']
assert len(new_contract['sourceChecks']) == len(old_contract['sourceChecks']) + 12
for key in ('sourceSha256','reviewFiles'):
    assert all(new_audit[key][name] == value for name,value in old_audit[key].items())
expected_counts = collections.Counter(n['status'] for n in old_nodes)
expected_counts.update({'proved':1,'open':-1})
assert new_audit['statusCounts'] == dict(collections.Counter(n['status'] for n in new_nodes)) == dict(expected_counts)
assert sum(len(n['needs']) for n in new_nodes) == 2340

inputs = read(R / 'blueprint-stage-1e896e8-inputs.json')
copy_report = read(R / 'blueprint-stage-1e896e8-evidence-copy.json')
for name, row in inputs.items():
    assert sha((S / name).read_bytes()) == (candidate['outputs'][name] if name in META else row['sha256']), name
for row in copy_report['files']:
    assert sha((S / row['path']).read_bytes()) == row['sha256'], row['path']
actual = {str((Path(d)/n).relative_to(S)) for d,_,ns in os.walk(S) for n in ns}
expected = set(inputs) | {row['path'] for row in copy_report['files']} | set(GENERATED)
assert actual == expected, {'unexpected':sorted(actual-expected),'missing':sorted(expected-actual)}
for name, digest in envelope['ownedSourceSha256'].items():
    assert sha((S / name).read_bytes()) == digest
    assert sha((R.parent / 'repo' / name).read_bytes()) == digest

page = (S / 'blueprint/index.html').read_text()
rendered = json.loads(re.search(r'^const data = (.+);$', page, re.M).group(1))
assert len(rendered['nodes']) == len(new_nodes)
for source, emitted in zip(new_nodes, rendered['nodes']):
    assert all(emitted[key] == value for key,value in source.items())
    assert [x['path'] for x in emitted['sources']] == source['files']
    assert all(sha((S / x['path']).read_bytes()) == x['sha256'] for x in emitted['sources'])
assert rendered['meta']['source_digest'] == candidate['outputs'][META[0]]
template = (S / 'blueprint/template.html').read_text()
template_header = re.search(r'<header>.*?</header>', template, re.S).group(0)
page_header = re.search(r'<header>.*?</header>', page, re.S).group(0)
pre, post = template_header.split('<!--BLUEPRINT_LEGEND-->')
assert page_header.startswith(pre) and page_header.endswith(post)
assert all(x not in page_header.lower() for x in ['revision','verification','producer','platform','replay','integration','archived routes'])

def from_layout(data):
    element = ET.Element(data['tag'], data['attributes'])
    element.text, element.tail = data['text'], data['tail']
    element.extend(from_layout(child) for child in data['children'])
    return element

def geometry(element, within_node=False):
    attrs = dict(element.attrib)
    within_node = within_node or attrs.get('class') == 'node'
    if attrs.get('class') == 'node':
        attrs.pop('data-inputs-formalized', None)
    if attrs.get('class') == 'edge':
        attrs.pop('data-cross-area', None)
        attrs.pop('data-cross-panel', None)
    local_tag = element.tag.rsplit('}',1)[-1]
    if within_node and local_tag in {'ellipse','polygon','path'}:
        for key in ('fill','stroke','stroke-width','vector-effect'):
            attrs.pop(key, None)
    if within_node and local_tag == 'a':
        attrs.pop('{http://www.w3.org/1999/xlink}title', None)
    return [element.tag, attrs, element.text, element.tail,
            [geometry(child, within_node) for child in element]]

svg = ET.parse(S / 'blueprint/dependency_graph.svg').getroot()
assert geometry(svg) == geometry(from_layout(read(S / 'blueprint/frozen_layout.json')))
svg_nodes = {e.attrib['id'].removeprefix('node-'):e for e in svg.iter() if e.get('class') == 'node'}
live = {n['id']:n for n in new_nodes}
assert set(svg_nodes) == set(live)
for key, element in svg_nodes.items():
    node = live[key]
    ready = node['status'] == 'open' and all(live[x]['status'] == 'proved' for x in node['needs'])
    assert element.get('data-inputs-formalized') == str(ready).lower(), key

report = {
    'schema':'continuation-equation-continuity.local-blueprint-build-review.830f/v1',
    'verificationScript':bind(Path(__file__)),
    'stage':str(S), 'baseSnapshot':envelope['base_snapshot'],
    'acceptanceInput':bind(R/'blueprint-acceptance-input-b7e3f-830f.approved.json'),
    'rootOriginalActionAcceptance':bind(R/'original-action-acceptance-830f.json'),
    'helper':bind(R/'prepare-blueprint-acceptance-830f.py'),
    'candidateReport':bind(C/'candidate-report.json'),
    'independentCatalogueMirrorReview':bind(R/'checkpoint20-independent-catalogue-mirror-review-830f.json'),
    'ordinaryBuilder':bind(S/'blueprint/build.py'),
    'ordinaryCommand':['python3','blueprint/build.py'], 'ordinaryExitCode':0,
    'ordinaryLog':bind(R/'blueprint-build-1e896e8.log'),
    'changedInputFiles':{n:bind(S/n) for n in META},
    'generatedFiles':{n:bind(S/n) for n in GENERATED},
    'unchangedImmutableInputFiles':len(inputs)-3,
    'unchangedApprovedEvidenceFiles':len(copy_report['files']),
    'onlyOwnNodeStatusFilesEvidenceChanged':True,
    'sameOwnCatalogueRecord':True,'unchangedPeerActiveNodes':790,
    'unchangedOtherCatalogueNodes':1292,
    'allPriorPeerAuditRecordsAndHashBindingsPreserved':True,
    'newSourceChecks':12, 'newSourceHashes':len(new_audit['sourceSha256'])-len(old_audit['sourceSha256']),
    'newReviewHashes':len(new_audit['reviewFiles'])-len(old_audit['reviewFiles']),
    'nodeCount':791,'edgeCount':2340,'statusCounts':new_audit['statusCounts'],
    'all57OwnedProofSourcesUnchangedInStageAndCheckout':True,
    'generatedNodeDataMatchesCandidate':True,
    'headerMatchesPinnedTemplateExceptStatusLegend':True,
    'frozenGeometryAndTextPreserved':True,
    'allOpenReadyBordersRecomputedFromActualInputs':True,
    'freezeOrRelayoutUsed':False,'leanInvoked':False,'remoteWrites':False,
    'publicationGuard':'Local candidate/build only. Durable authorized evidence publication and exact final-main reconciliation/CAS remain required by the root acceptance report.'
}
out = R / 'blueprint-local-build-review-1e896e8-830f.json'
out.write_text(json.dumps(report,indent=2,sort_keys=True,ensure_ascii=False)+'\n')
print(json.dumps({'report':bind(out),'status':'all local bounded-candidate/build checks passed'}))
