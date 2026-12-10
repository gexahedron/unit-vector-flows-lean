#!/usr/bin/env python3
# Read-only packet/applied preservation check; no builder, Git, Lean or network.
import argparse,hashlib,json,xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path
OWNER_ROOT=Path(__file__).resolve().parents[5];ROOT=OWNER_ROOT;HERE=Path(__file__).resolve().parent
AUDIT='blueprint/evidence/complete-source-audit.json'
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(j):return (json.dumps(j,ensure_ascii=False,indent=2)+'\n').encode()
ap=argparse.ArgumentParser(description='Check the emitted packet, or separately applied canonical metadata without rebuilding.')
ap.add_argument('--repo',type=Path,help='Input/applied checkout; defaults to recorded input repository');ap.add_argument('--before-apply',action='store_true');ap.add_argument('--applied',action='store_true');ap.add_argument('--rendered',action='store_true',help='Also inspect actual blueprint/dependency_graph.svg after root rebuilds.')
args=ap.parse_args();assert not args.rendered or args.applied;assert not(args.before_apply and (args.applied or args.rendered))
S=json.loads((HERE/'summary.json').read_bytes());B=json.loads((HERE/'baseline-preservation.json').read_bytes());target=B['action'];campaign=B['campaignKey'];ROOT=(args.repo or Path(B['inputRepository'])).resolve();base=ROOT if args.applied else HERE/'packet'
for p,h in S['ownArtifactSha256'].items():assert sha((HERE/p).read_bytes())==h,('owned artifact drift',p)
if args.before_apply:
 for p,h in B['inputSha256'].items():assert sha((ROOT/p).read_bytes())==h,('Newer unrelated metadata detected; regenerate packet before applying',p)
 print(json.dumps({'result':'PASS_LATEST_INPUT_GUARD','inputRepository':str(ROOT),'canonicalChanges':False},indent=2));raise SystemExit
for p,h in S['outputSha256'].items():assert sha((base/p).read_bytes())==h,('packet/applied file mismatch',p)
def read(p):return json.loads((base/p).read_bytes())
D=read('blueprint/milestones.json');N={n['id']:n for n in D['nodes']};assert len(N)==B['expectedNodeCount'] and set(N)==set(B['nodeSha256'])
assert dict(Counter(n['status'] for n in N.values()))==B['expectedStatusCounts']
assert sum(len(n['needs']) for n in N.values())==B['expectedEdgeCount'] and N[target]==B['expectedNode']
assert all(sha(enc(n))==B['nodeSha256'][k] for k,n in N.items() if k!=target)
A=read(AUDIT);assert set(A['activeContracts'])==set(N)
assert all(sha(enc(e))==B['auditEntrySha256'][k] for k,e in A['activeContracts'].items() if k!=target)
assert all(A['sourceSha256'][p]==h for p,h in B['sourcePins'].items())
new_sources={p:h for p,h in B['expectedSourceSha256'].items() if p.endswith('.lean') and p not in B['sourcePins']}
assert set(A['sourceSha256'])-set(B['sourcePins'])==set(new_sources)
assert all(A['sourceSha256'][p]==h for p,h in new_sources.items())
assert all(A['reviewFiles'][p]==h for p,h in B['reviewFiles'].items())
assert [k for k in A if k in B['auditOldKeyOrder']]==B['auditOldKeyOrder']
assert all(sha(enc(A[k]))==h for k,h in B['auditUntouchedFieldsSha256'].items())
for p,h in B['expectedEvidenceSha256'].items():assert sha((ROOT/p).read_bytes())==h
for p,h in B['expectedSourceSha256'].items():assert sha((ROOT/p).read_bytes())==h
C=read('blueprint/atomic/catalogue.json');CN={n['id']:n for n in C['nodes']};assert CN[target]==N[target]
assert set(CN)==set(B['catalogueNodeSha256'])
assert all(sha(enc(n))==B['catalogueNodeSha256'][k] for k,n in CN.items() if k!=target)
assert all(sha(enc(C['sourceEvidence'][k]))==h for k,h in B['sourceEvidenceSha256'].items())
Dec=read('blueprint/atomic/decisions.json')['nodes'];assert all(sha(enc(v))==B['decisionSha256'][k] for k,v in Dec.items() if k!=target)
Refs=read('blueprint/math-references.json')['nodes'];assert all(sha(enc(v))==B['mathReferenceSha256'][k] for k,v in Refs.items() if k!=target)
M=read('blueprint/atomic/manifest.json');M.pop(campaign);assert sha(enc(M))==B['manifestBeforeCanonicalSHA256']
for p,h in B['frozenSha256'].items():assert sha((ROOT/p).read_bytes())==h,('frozen/layout/lock drift',p)
# The immutable frozen files bind the whole graph. Optional actual SVG checks
# compare numeric node geometry and every old edge path after root rebuilds.
if args.rendered:
 SVG='{http://www.w3.org/2000/svg}';layout=json.loads((ROOT/'blueprint/frozen_layout.json').read_bytes())
 def descendants(n):
  yield n
  for c in n.get('children',[]):yield from descendants(c)
 def title(n):return next(c['text'] for c in n['children'] if c['tag']==SVG+'title')
 shape_keys={'cx','cy','rx','ry','points','x','y','width','height','transform'}
 g=next(c for c in layout['children'] if c['attributes'].get('id')=='graph0')
 expected_nodes={c['attributes']['id']:[(s['tag'],{k:v for k,v in s['attributes'].items() if k in shape_keys}) for s in descendants(c) if s['tag'] in {SVG+'ellipse',SVG+'polygon'}] for c in g['children'] if c['attributes'].get('class')=='node'}
 expected_edges={title(c):[(s['tag'],{k:v for k,v in s['attributes'].items() if k in {'d','points','transform'}}) for s in descendants(c) if s['tag'] in {SVG+'path',SVG+'polygon'}] for c in g['children'] if c['attributes'].get('class')=='edge'}
 actual=ET.parse(ROOT/'blueprint/dependency_graph.svg').getroot();assert actual.attrib.get('viewBox')==layout['attributes'].get('viewBox')
 actual_nodes={c.attrib['id']:[(s.tag,{k:v for k,v in s.attrib.items() if k in shape_keys}) for s in c.iter() if s.tag in {SVG+'ellipse',SVG+'polygon'}] for c in actual.iter(SVG+'g') if c.attrib.get('class')=='node'}
 actual_edges={next(c.text for c in n if c.tag==SVG+'title'):[(s.tag,{k:v for k,v in s.attrib.items() if k in {'d','points','transform'}}) for s in n.iter() if s.tag in {SVG+'path',SVG+'polygon'}] for n in actual.iter(SVG+'g') if n.attrib.get('class')=='edge'}
 assert actual_nodes==expected_nodes and actual_edges==expected_edges
 node=next(c for c in actual.iter(SVG+'g') if c.attrib.get('id')=='node-'+target)
 assert any('Formalized' in str(value) for c in node.iter() for value in c.attrib.values())
print(json.dumps({'result':'PASS','mode':'applied+rendered' if args.rendered else 'applied' if args.applied else 'packet','nodes':B['expectedNodeCount'],'arrows':B['expectedEdgeCount'],'statusCounts':B['expectedStatusCounts'],'otherRecordsAndAuditsExact':B['expectedNodeCount']-1,'frozenLayoutAreasAndLocksByteExact':True,'peerEvidenceAndSourcePinsPreserved':True,'builderInvoked':False},indent=2))
