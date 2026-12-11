#!/usr/bin/env python3
"""Apply the independently accepted original proper-ray status update."""
import copy
import hashlib
import json
from pathlib import Path
import sys
from collections import Counter

ROOT=Path(__file__).resolve().parents[3]
D=ROOT/'blueprint/evidence/proof-reduction-6309'
sys.path.insert(0,str(ROOT/'blueprint'))
import build as builder

def encoded(x): return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return json.loads((ROOT/p).read_text())
def counts(d): return dict(Counter(n['status'] for n in d['nodes']))

verification=json.loads((D/'proper-ray-verification.json').read_text())
assert verification['decision']=='PASS'
assert verification['action']=='generic-topology--proper-ray'
assert (D/'proper-ray-acceptance.md').is_file()
binding=json.loads((D/'proper-ray-source-bindings.json').read_text())
artifact=json.loads((D/'proper-ray-artifact.json').read_text())['artifacts'][0]
assert sha((D/'proper-ray-evidence.zip').read_bytes())==artifact['digest'].removeprefix('sha256:')
for source in binding['sources']:
    assert sha((ROOT/source['path']).read_bytes())==source['sha256'],source['path']

names=['blueprint/milestones.json','blueprint/atomic/catalogue.json',
       'blueprint/atomic/decisions.json','blueprint/atomic/manifest.json',
       'blueprint/evidence/complete-source-audit.json']
before={p:(ROOT/p).read_bytes() for p in names}
data=json.loads(before[names[0]]);old=copy.deepcopy(data)
node=next(n for n in data['nodes'] if n['id']==binding['action'])
assert node['status']=='open'
for field in ('id','title','statement','assumptions','needs','group'):
    assert node[field]==binding['original_node'][field],field
assert all(next(n for n in data['nodes'] if n['id']==k)['status']=='proved' for k in node['needs'])
node['status']='proved'
new_sources=[s['path'] for s in binding['sources'] if s['path'].startswith('JainFirst/Topology/ProperRay')]
node['files']=list(dict.fromkeys(node['files']+new_sources))
node['evidence']=(
 'Formalized by JainFirst.Topology.ProperRay.exists_exactProperRay with the literal original ExactProperRay contract: continuous injective proper ray, open positive ray, exact strict old/new tail images, step-separated original times, and one pointwise original-time selector with integer values, unit old-time slab bound, bounded-prefix control and the arbitrary-sequence escape equivalence. '
 'Only the stated Hausdorff locally-real target and original continuous compact-escaping curve are assumed. The old curve need not be eventually injective and the selector need not be continuous. '
 'Quadradot implementation, claim #270, unchanged at source commit87902d293203e075fdf8d377aa7db3c0acc51da7. All six implementation roots and ProperRayAudit passed the unchanged local_ci.py --fresh gate in GitHub run48751392686, job149867760961, local run1796980286623303204. '
 'The complete actual-origin audit covers117 declarations, including67 required public heads,14 literal guards and18 expanded definition bodies, with only propext, Classical.choice and Quot.sound. '
 'Independent full-contract and downloaded-evidence acceptance, source/configuration identities, strict import/output linkage, compiler receipts and the durable artifact are in blueprint/evidence/proof-reduction-6309/proper-ray-acceptance.md and proper-ray-verification.json. '
 'The exact artifact SHA256 is5869e6cf1c1f69c70c628ff1ae655195eeba92183008c6233b80ed369c039dca. This is scoped fresh acceptance; no fresh whole-project build is claimed. Native collar coverage, class addition and decay in a new parameter remain separate mathematical conclusions.')
node['evidence']=node['evidence'].replace('commit879','commit 879').replace('run487','run 487').replace('job149','job 149').replace('run179','run 179').replace('covers117','covers 117').replace('including67','including 67').replace('heads,14','heads, 14').replace('and18','and 18').replace('is5869','is 5869')
assert builder.structure(data)==builder.structure(old)
for a,b in zip(old['nodes'],data['nodes']):
    if a['id']!=node['id']: assert a==b
builder.validate_action_inputs(data)

history='blueprint/atomic/history/proper-ray-6309-before.json'
assert not (ROOT/history).exists()
archive={'schema':1,'node':binding['original_node'],
         'sourceReview':read('blueprint/evidence/complete-source-audit.json')['activeContracts'][node['id']],
         'inputSha256':{p:sha(raw) for p,raw in before.items()}}
entry={'action':node['id'],'ownerIssue':270,'sourceCommit':binding['reviewed_commit'],
       'runId':48751392686,'jobId':149867760961,'artifactId':16504570173,
       'artifactSha256':artifact['digest'].removeprefix('sha256:'),
       'verification':'blueprint/evidence/proof-reduction-6309/proper-ray-verification.json',
       'acceptance':'blueprint/evidence/proof-reduction-6309/proper-ray-acceptance.md',
       'beforeCounts':counts(old),'afterCounts':counts(data),'unchangedStructure':True}
data['meta']['properRay6309Acceptance']=entry
catalogue=json.loads(before[names[1]])
catalogue['nodes']=[copy.deepcopy(node) if n['id']==node['id'] else n for n in catalogue['nodes']]
catalogue.setdefault('sourceEvidence',{})['properRay6309']={
    'current':True,'records':[{'path':s['path'],'sourceSha256':s['sha256'],
    'activeSupport':[node['id']]} for s in binding['sources'] if s['path'] in new_sources]}
decisions=json.loads(before[names[2]])
decisions['nodes'][node['id']]['reason']='Keep the exact original proper-ray theorem, independently source-reviewed and accepted after fresh scoped compilation and exhaustive actual-origin audit; see '+entry['acceptance']+'.'
audit=json.loads(before[names[4]])
record=audit['activeContracts'][node['id']]
record['nodeSha256']=builder.reviewed_action_digest(node)
record['reviewBasis']+=['blueprint/evidence/proof-reduction-6309/proper-ray-review.md',entry['acceptance'],entry['verification']]
record['scope']='Complete original-contract compiler and independent mathematical/evidence acceptance; no extra hypothesis.'
record['sourceChecks']=[
    {'path':'JainFirst/Topology/ProperRay.lean','declaration':'JainFirst.Topology.ProperRay.exists_exactProperRay','line':221,'role':'accepted original theorem','materialHypotheses':'Original continuous curve in a Hausdorff locally-real target; eventual escape from every compact. Exact strict tail and selector conclusions; no injectivity premise.'},
    {'path':'JainFirst/Topology/ProperRay.lean','declaration':'JainFirst.Topology.ProperRay.ExactProperRay','line':199,'role':'literal full contract expanded and checked','materialHypotheses':'Same original curve throughout all fields, including unit old-time slabs and arbitrary-sequence equivalence.'},
    {'path':'JainFirst/Topology/ProperRayAudit.lean','declaration':'actual-origin exhaustive audit','line':348,'role':'fresh checked exhaustive audit','materialHypotheses':'All6 implementation origins,117 declarations,67 required public heads,14 literal guards and18 expanded definition bodies; only standard three axioms.'}]
for s in binding['sources']:
    if s['path'].endswith('.lean'): audit['sourceSha256'][s['path']]=s['sha256']
audit['statusCounts']={s:counts(data).get(s,0) for s in ('proved','open','conditional')}
audit['properRay6309Acceptance']=entry
manifest=json.loads(before[names[3]])
manifest['preserved'][history.removeprefix('blueprint/')]=sha(encoded(archive))
manifest['properRay6309Acceptance']=entry
outputs={names[0]:data,names[1]:catalogue,names[2]:decisions,names[3]:manifest,names[4]:audit,history:archive,
         'blueprint/evidence/proof-reduction-6309/proper-ray-promotion.json':entry}
for p,raw in before.items(): assert (ROOT/p).read_bytes()==raw,p
for p,v in outputs.items(): (ROOT/p).write_bytes(encoded(v))
print(json.dumps(entry,indent=2))
