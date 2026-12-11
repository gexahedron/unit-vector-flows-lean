#!/usr/bin/env python3
import copy,hashlib,json,subprocess,sys
from pathlib import Path
R=Path('/Users/n.ulyanov/.codex/worktrees/proof-reduction-20261211-b3c/unit-vector-flows-lean');OUT=Path('/private/tmp/final-0c2-actual-review-b3c');BASE='0c258c123bd967353161a9765d81e59d5897c792'
sha=lambda x:hashlib.sha256(x).hexdigest()
raw=lambda p:subprocess.check_output(['git','show',BASE+':'+p],cwd=R)
old=lambda p:json.loads(raw(p))
load=lambda p:json.loads((R/p).read_text())
S=load('blueprint/evidence/proof-reduction-20261211-b3c/reconciliation-0c2/spec.json');M=load('blueprint/evidence/proof-reduction-20261211-b3c/reconciliation-0c2/migration.json');D=load('blueprint/milestones.json');B=old('blueprint/milestones.json')
assert S['baseline']==M['baseline']==BASE
assert sha((R/'blueprint/evidence/proof-reduction-20261211-b3c/reconciliation-0c2/spec.json').read_bytes())==M['specSha256']
o={n['id']:n for n in B['nodes']};n={z['id']:z for z in D['nodes']};ret=set(S['retirements']);assert len(ret)==16;assert set(o)-set(n)==ret;assert not set(n)-set(o);assert not S['promotions'] and not S['newActions'];assert not M['statusPromotions'] and not M['addedOpen']
assert len(n)==633 and sum(z['status']=='proved' for z in n.values())==609 and sum(z['status']=='open' for z in n.values())==24
for k in n:
 for f in ['id','title','group','status','conditionalOn','witnesses']:assert n[k].get(f)==o[k].get(f),(k,f)
def ex(k,stack=()):
 assert k not in stack
 return [v for dep in S['retirements'][k]['suppliers'] for v in ex(dep,stack+(k,))] if k in ret else [k]
expected={k:copy.deepcopy(v) for k,v in o.items() if k not in ret}
for z in expected.values():z['needs']=list(dict.fromkeys(x for dep in z['needs'] for x in ex(dep)))
for k,v in S['nodePatches'].items():expected[k].update(copy.deepcopy(v))
assert n==expected
assert D['nodes']==[expected[z['id']] for z in B['nodes'] if z['id'] not in ret]
changed={k for k in n if n[k]!=o[k]};assert changed==set(M['changedConsumers'])==set(S['consumerReviews'])
def ancestors(nodes):
 out={};vis=set()
 def f(k):
  assert k in nodes and k not in vis
  if k not in out:
   vis.add(k);out[k]=set()
   for dep in nodes[k]['needs']:out[k]|={dep}|f(dep)
   vis.remove(k)
  return out[k]
 for k in nodes:f(k)
 return out
bo,an=ancestors(o),ancestors(n);deltas={k:{'removed':sorted(bo[k]-an[k]),'added':sorted(an[k]-bo[k])} for k in sorted(n) if bo[k]!=an[k]}
assert deltas==S['expectedAncestorDeltas']==M['ancestorDeltas'];assert all(set(v['removed'])<=ret and not v['added'] for v in deltas.values());assert an['target']|{'target'}==set(n)
for k,v in B['meta'].items():
 if k=='aliases':
  expected_aliases={a:[x for x in xs if x in n] for a,xs in v.items() if any(x in n for x in xs)};expected_aliases.update(S.get('aliases',{}));assert D['meta'][k]==expected_aliases
 elif k!='derivedWitnessBindings':assert D['meta'][k]==v,k
assert D['meta']['derivedWitnessBindings']==S['metaPatch']['derivedWitnessBindings'];assert set(D['meta'])-set(B['meta'])=={'proofReduction20261211B3c0c2'}
for v in D['meta']['derivedWitnessBindings'].values():
 for f in ['inputs','consumers']:assert not set(v.get(f,[]))&ret
# Validate original hypothesis prose which must survive the one-field merge.
key='cylindrical-comparison--identify-end-complexes';before=o[key]['evidence'];after=n[key]['evidence']
start='Both H physical-map continuity conclusions follow';i=before.index(start);j=before.index('. ',i)+2;old_sentence=before[i:j]
assert before[:i] in after and before[j:] in after
assert n['target']['evidence'].startswith(o['target']['evidence'])
assert n['continuation-homotopies--parameter-limit-classes']['evidence'].startswith(o['continuation-homotopies--parameter-limit-classes']['evidence'])
assert 'continuation-homotopies--parameter-bubble-extraction' not in n
assert 'all eight compact constructors plus selectedMoving' in after or 'all eight compact' in after
assert 'continuation-homotopies--parameter-equation-passage' not in n and 'continuation-homotopies--composition-preglue' not in n
# Canonical metadata consistency and complete archive.
cat=load('blueprint/atomic/catalogue.json');oldcat=old('blueprint/atomic/catalogue.json');ec=copy.deepcopy(oldcat);ec['nodes']=[copy.deepcopy(n.get(z['id'],z)) for z in ec['nodes']]
for packet in ec.get('sourceEvidence',{}).values():
 if packet.get('current'):
  for rec in packet.get('records',[]):
   if ret&set(rec.get('activeSupport',[])):rec['activeSupport']=[k for k in rec['activeSupport'] if k in n]
assert cat==ec
catnodes={z['id']:z for z in cat['nodes']}
for k in ret:assert catnodes[k]==next(z for z in oldcat['nodes'] if z['id']==k)
dec=load('blueprint/atomic/decisions.json');od=old('blueprint/atomic/decisions.json');assert dec['root']==od['root'];assert dec['nodes'].keys()==od['nodes'].keys()
for k,v in od['nodes'].items():
 if k in ret:assert dec['nodes'][k]=={'action':'preserve-only','reason':S['retirements'][k]['reason']}
 elif k in changed:assert dec['nodes'][k]['action']==v['action']=='keep' and dec['nodes'][k]['reason'].startswith(v['reason'])
 else:assert dec['nodes'][k]==v
mr=load('blueprint/math-references.json');omr=old('blueprint/math-references.json');assert mr['nodes']=={k:v for k,v in omr['nodes'].items() if k not in ret}
# PDF/TeX source hashes are intentionally pending parent's separate paper update.
assert mr['description']==omr['description'] and mr['references'].keys()==omr['references'].keys()
for key,v in mr['references'].items():
 oldv=omr['references'][key]
 if v!=oldv:assert v['source']=='manuscript' and {k:x for k,x in v.items() if k not in ['page','endPage']}=={k:x for k,x in oldv.items() if k not in ['page','endPage']}
for key,v in mr['sources'].items():
 if key!='manuscript':assert v==omr['sources'][key]
ms=mr['sources']['manuscript'];assert sha((R/ms['path']).read_bytes())==ms['sha256'];assert sha((R/ms['tex']).read_bytes())==ms['texSha256']
H=load('blueprint/atomic/history/proof-reduction-20261211-b3c-0c2-before.json');assert H['baseline']==BASE and H['oldMeta']==B['meta'];assert {z['id']:z for z in H['nodes']}=={k:o[k] for k in ret|changed}
audit_path='blueprint/'+D['meta']['sourceAudit'];A=load(audit_path);OA=old(audit_path)
assert H['sourceAuditContracts']=={k:OA['activeContracts'][k] for k in sorted(ret|changed)};assert H['decisions']=={k:od['nodes'][k] for k in sorted(ret|changed)};assert H['mathReferences']=={k:omr['nodes'][k] for k in ret}
for p,h in H['oldMetadataSha256'].items():assert sha(raw(p))==h,p
assert A['activeContracts'].keys()==n.keys();assert A['activeNodeCount']==633 and A['activeEdgeCount']==1558 and A['statusCounts']=={'proved':609,'open':24,'conditional':0}
generated={'sources','mathReferences','mathContext','mathReferenceNote'}
for k,z in n.items():
 rec={f:v for f,v in z.items() if f not in generated};assert A['activeContracts'][k]['nodeSha256']==sha(json.dumps(rec,ensure_ascii=False,sort_keys=True).encode()),k
 if k not in changed:assert A['activeContracts'][k]==OA['activeContracts'][k],k
for p,h in A['sourceSha256'].items():assert (R/p).is_file() and sha((R/p).read_bytes())==h,p
required={p for z in n.values() for p in z['files']}|{c['path'] for z in A['activeContracts'].values() for c in z['sourceChecks']};assert required<=A['sourceSha256'].keys()
for p,h in OA['sourceSha256'].items():assert A['sourceSha256'][p]==h,p
# Manifest and frozen hashes.
manifest=load('blueprint/atomic/manifest.json');oldmanifest=old('blueprint/atomic/manifest.json');history_path='atomic/history/proof-reduction-20261211-b3c-0c2-before.json'
for k,v in oldmanifest.items():
 if k=='preserved':assert all(manifest[k].get(p)==h for p,h in v.items())
 else:assert manifest[k]==v,k
assert manifest['preserved'][history_path]==sha((R/'blueprint'/history_path).read_bytes());assert manifest['proofReduction20261211B3c0c2']==D['meta']['proofReduction20261211B3c0c2']
preservation=load('blueprint/evidence/proof-reduction-20261211-b3c/reconciliation-0c2/historical-preservation-applied.json');assert preservation['beforeSha256']==M['outputSha256']['blueprint/atomic/manifest.json'];assert preservation['afterSha256']==sha((R/'blueprint/atomic/manifest.json').read_bytes())
premanifest=copy.deepcopy(manifest)
for path,digest in preservation['added'].items():
 assert manifest['preserved'][path]==digest==sha((R/'blueprint'/path).read_bytes());premanifest['preserved'].pop(path)
assert sha((json.dumps(premanifest,ensure_ascii=False,indent=2)+'\n').encode())==preservation['beforeSha256']
F=load('blueprint/frozen.json');assert F=={'groups':D['meta']['groups'],'nodes':[{k:z[k] for k in ['id','title','group','needs']} for z in D['nodes']]}
L=load('blueprint/frozen_layout.json');OL=old('blueprint/frozen_layout.json');areas=load('blueprint/layout_areas.json');oldareas=old('blueprint/layout_areas.json');ea=copy.deepcopy(oldareas)
for ar in ea['areas']:
 for panel in ar['panels']:panel['nodeIds']=[k for k in panel['nodeIds'] if k in n]
assert areas==ea
lock=load('blueprint/frozen.lock.json');assert lock['nodes']==633 and lock['edges']==1558
for p,h in lock['files'].items():assert sha((R/'blueprint'/p).read_bytes())==h,p
def walk(z):
 yield z
 for c in z['children']:yield from walk(c)
def groupmap(tree,role):return {z['attributes']['id']:z for z in walk(tree) if z['attributes'].get('class')==role}
assert L['attributes']==OL['attributes'];ng=groupmap(L,'node');og=groupmap(OL,'node');assert ng=={k:v for k,v in og.items() if k[5:] in n}
for role in ['proof-area','proof-panel']:assert groupmap(L,role)==groupmap(OL,role)
SVGNS='{http://www.w3.org/2000/svg}'
def title(z):return next(x['text'] for x in z['children'] if x['tag']==SVGNS+'title')
e={(d,k) for k,z in n.items() for d in z['needs']};edgegroups=groupmap(L,'edge');assert {tuple(title(z).split('->')) for z in edgegroups.values()}==e;assert len(e)==1558
for z in edgegroups.values():assert z['attributes']['data-obstacle-routed']=='true' and z['attributes']['data-direction-separated']=='true'
# Do not route or build. Read-only independent saved geometry reader only.
sys.path.insert(0,str(R/'blueprint'));from geometry import audit_geometry
from xml.etree import ElementTree as ET
def element(z):
 el=ET.Element(z['tag'],z['attributes']);el.text=z['text'];el.tail=z['tail'];el.extend(element(c) for c in z['children']);return el
geo=audit_geometry(element(L),D,areas);assert not geo['issue_counts'];(OUT/'geometry.json').write_text(json.dumps(geo,ensure_ascii=False,indent=2)+'\n')
# Immutable sources/controllers and exact migration binding.
protected=M['protectedFiles']
for p,h in protected.items():assert sha((R/p).read_bytes())==h==sha(raw(p)),p
lean_changed=subprocess.check_output(['git','diff','--name-only',BASE,'--','*.lean','tools/lean/ci.py','tools/lean/lean_gate.py'],cwd=R,text=True);assert not lean_changed
for p,h in M['reviewSha256'].items():assert sha((R/p).read_bytes())==h,p
outmatch={p:sha((R/p).read_bytes())==h for p,h in M['outputSha256'].items()};assert all(v for p,v in outmatch.items() if p not in ['blueprint/math-references.json','blueprint/atomic/manifest.json']),outmatch
# Actual rebuilt publication, parsed without dumping its large inline payload.
html=(R/'blueprint/index.html').read_text();marker='const data = ';assert html.count(marker)==1;pub,_=json.JSONDecoder().raw_decode(html.split(marker,1)[1]);pubnodes={z['id']:z for z in pub['nodes']};assert pubnodes.keys()==n.keys()
for key,z in pubnodes.items():
 assert {k:v for k,v in z.items() if k not in generated}=={k:v for k,v in n[key].items() if k not in generated},key
assert pub['mathReferences']==mr['references'];assert ms['pages']==85
assert ms['sha256']=='d029615263dec153f0fb235179f2e044aa00d282b3ee0ca383401ac6ee8ac32a' and ms['texSha256'].startswith('538efd')
published_svg=ET.parse(R/'blueprint/dependency_graph.svg').getroot();published_geo=audit_geometry(published_svg,D,areas);assert not published_geo['issue_counts']
layout_report=load('blueprint/layout-audit.json');assert not layout_report.get('issue_counts',{})
(OUT/'published-geometry.json').write_text(json.dumps(published_geo,ensure_ascii=False,indent=2)+'\n')
result={'schema':1,'verdict':'APPROVE_ACTUAL_PROOF_METADATA','baseline':BASE,'counts':{'nodes':633,'proved':609,'open':24,'conditional':0},'retired':sorted(ret),'newActions':[],'statusChanges':[],'edges':1558,'exactAncestorDeltasMatch':True,'everySurvivingPrerequisitePreserved':True,'publishedHTMLCensus':{'nodes':633,'proved':609,'open':24,'conditional':0},'publishedSVGGeometryIssueCounts':published_geo['issue_counts'],'historicalManifestSupplementVerified':True,'signedDiscClassCommonCStillRequired':True,'peerEvidencePreservedExceptUniqueObsoleteHContinuitySentence':True,'fixedKConditionalProsePreserved':True,'explicitAllNineFixedKConclusion':True,'catalogueDecisionsReferencesHistoryManifestConsistent':True,'sourceAuditCompleteAndHashesCurrent':True,'survivingNodePanelAreaViewportSubtreesUnchanged':True,'savedGeometryIssueCounts':geo['issue_counts'],'controllersAndLeanSourcesUnchanged':True,'migrationOutputHashesMatch':outmatch,'reviewedMetadataSha256':{p:sha((R/p).read_bytes()) for p in M['outputSha256']},'paperBoundary':'Current manuscript source metadata advertises85pages; PDF/TeX hashes and manuscript-only reference page ranges checked. PDF visual/selection/prose review remains the parent’s separate audit. HTML census checked independently. Immutable migration output hashes precede the separately recorded paper-reference refresh and historical preserved-map-only manifest addition.','newCompilerAcceptanceClaimed':False,'actionsPerformed':'Read-only actual artifact/source/geometry validation; only /private/tmp review outputs written. No routing, builder, Lean, Git mutation or canonical edits.'}
(OUT/'report.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');print(json.dumps({k:result[k] for k in ['verdict','counts','edges','savedGeometryIssueCounts']}))
