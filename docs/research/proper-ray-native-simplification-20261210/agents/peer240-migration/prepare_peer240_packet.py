#!/usr/bin/env python3
# SHA-gated packet only. No canonical apply, Git mutation, Lean/build, network or cache operation; immutable Git reads only.
import argparse,ast,copy,hashlib,json,math,re,subprocess
from collections import Counter
from pathlib import Path
ROOT=Path(__file__).resolve().parents[5];HERE=Path(__file__).resolve().parent
BASE='9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec';BRANCH='codex/proper-ray-native-simplification-20261210'
OWN='docs/research/proper-ray-native-simplification-20261210/agents/peer240-migration'
PD='docs/research/proper-ray-native-simplification-20261210/agents/route-proposal'
RD='docs/research/proper-ray-native-simplification-20261210/agents/integration-referee'
PS='f24de774827ff4a8c4404e811ebe9b2d7bb1ae576adc4a375243e77d138cacaa'
LS='050136a8972fdfef5c447359a25d4fce552db4d97355b2db45f928595f14340f'
SS='560c43b71a77a1b812e553a611a117a6b1a59f9a957bf1ff8e63b2b77f8c4c4c'
VS='db6a0afce117234c1d09462c7c66c6198569c993ef518ecbf36406c5b4e17718'
RS='25bbf09922a361413441bf34f35293f714a5ed6ee6fea083ae6f5b7579d585a7'
GS='3f5426a896f09c212b4ffc02a1682513c58eaf399046307cccbc854c10dbc15d'
HELPER='blueprint/evidence/open-obligation-reduction-20261210/checkers/reconstruct.py'
WH='docs/research/boundary-weight-simplification-20261210/agents/weight-migration/prepare_weight_packet.py'
WB='docs/research/boundary-weight-simplification-20261210/agents/weight-migration/sourcebindings.json'
HISTORY='blueprint/atomic/history/proper-ray-native-simplification-20261210-before.json'
AUDIT='blueprint/evidence/complete-source-audit.json';CAMPAIGN='properRayNativeSimplification20261210'
CG='JainFirst/Unconditional/Gluing/CollarGluing.lean';CG_SHA='7b639bb714e131ae2e7c0a67d27875668a7b8f5b67e13267ba46e0d10e29b95b'
ARC='generic-topology--compact-path-arcs';ESC='generic-topology--escape-from-unique-limits';RAY='generic-topology--proper-ray';RAW='collar-coverage--disc-raw-full-convergence'
SLOTS={RAW:'collar-coverage--disc-injectivity',RAY:'collar-coverage--disc-local-fullness',ARC:'continuation-maps--breaking-injectivity',ESC:'continuation-homotopies--end-breaking-injectivity'}
LABELS={RAW:['Converge raw disc','recoveries'],RAY:['Extract a proper native','ray with exact','cofinal tails'],ARC:['Extract endpoint arcs','from compact','paths'],ESC:['Escape compacts from','excluded native','sequential limits']}
PINS={'blueprint/milestones.json': '47b5742d464ea8e9c49d048f1bd3688333e4213757728c83bb381d92eca952c8', 'blueprint/atomic/catalogue.json': 'c0c65c9ae972a485691b5211efde84caa63323d6ad8926abb0ab79f2355e1be2', 'blueprint/atomic/decisions.json': 'e3aecf93642e9b8ea29b7591e22d222ecc7864c602f08e5f30bb9dce0d338fff', 'blueprint/math-references.json': '9c96c7c489112dd48c52c67bdfb93facc75cbdebace20d6255d45ff3fcff9673', 'blueprint/evidence/complete-source-audit.json': 'a93401e59571b3602d1e46de626c887ca3142eb1c826f1f04deeac0c56c826b5', 'blueprint/frozen.json': '8c1fa9c3339a583e6ddd80415e39b8e568ee368b4f6078da53f6625360a9c37a', 'blueprint/frozen_layout.json': '2aa1827a192722c48c8968bbd057d8f24b9676cae537afe5aa805313d174fc9d', 'blueprint/layout_areas.json': '173c44516ee72bf0000b926305b6f5df811bff396eaa739a620a27c9b810febf', 'blueprint/atomic/manifest.json': 'bcf8cd2cb6bf2d3c65da2f731bd932d181be2047643542f78329553bfa1947bf', 'blueprint/frozen.lock.json': 'db7af124855bd1fc63d0a5b08859f70ed7cc18d6240821e4e589f5a70d2ed08c'}
PEER_REVIEW='docs/research/proper-ray-native-simplification-20261210/agents/peer240-contract-review/inventory.json'
PEER_REVIEW_SHA='104ae8bc62eb62331dc440cd8cee72fcce7c60817717a7363b20065b9a717a90'
SVG='{http://www.w3.org/2000/svg}'
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(j):return (json.dumps(j,ensure_ascii=False,indent=2)+'\n').encode()
_blob_cache={}
def git_raw(p):
 if p not in _blob_cache:_blob_cache[p]=subprocess.check_output(['git','show',BASE+':'+p],cwd=ROOT)
 return _blob_cache[p]
def raw(p):return git_raw(p) if p in PINS else (ROOT/p).read_bytes()
def read(p):return json.loads(raw(p))
def unique(rows):
 out=[]
 for row in rows:
  if row not in out:out.append(copy.deepcopy(row))
 return out

def closure(M):
 memo={};active=set()
 def f(k):
  assert k in M and k not in active,('cycle/dangling',k)
  if k in memo:return memo[k]
  active.add(k);v=set(M[k]['needs'])
  for x in M[k]['needs']:v.update(f(x))
  active.remove(k);memo[k]=v;return v
 for k in M:f(k)
 return memo
ap=argparse.ArgumentParser(description='SHA-gated owned packet only; no canonical apply mode.');ap.add_argument('--check-only',action='store_true');args=ap.parse_args()
assert str(HERE.relative_to(ROOT))==OWN
for p,h in PINS.items():
 assert sha(raw(p))==h,('immutable baseline drift',p)
 assert (ROOT/p).read_bytes()==git_raw(p),('materialized latest canonical input drift',p)
for p,h in {PD+'/proposal.json':PS,PD+'/ledger.json':LS,PD+'/source-provenance.json':SS,RD+'/review.json':VS,RD+'/report.md':RS,RD+'/graph-review.json':GS}.items():assert sha(raw(p))==h,('review drift',p)
assert PEER_REVIEW and PEER_REVIEW_SHA,'Peer240 independent delta review not pinned; packet emission forbidden'
assert sha((ROOT/PEER_REVIEW).read_bytes())==PEER_REVIEW_SHA
peer_review=json.loads((ROOT/PEER_REVIEW).read_bytes())
assert peer_review['verdict'].startswith('APPROVED_EXACT_CONCURRENT_DELTA')
assert peer_review['peer_merge']==BASE and peer_review['final_active_nodes_unchanged_by_peer_delta'] is True
assert peer_review['new_compilation_or_status_credit'] is False
assert peer_review['peer_diff_file_counts']=={'M':7,'A':45}
assert peer_review['final_nodes']==748 and peer_review['final_edges']==2022
assert peer_review['retired_counts']=={'open':6,'conditional':1} and peer_review['introduced_counts']=={'open':4}
P=read(PD+'/proposal.json');PL=read(PD+'/ledger.json');PV=read(PD+'/source-provenance.json');V=read(RD+'/review.json')
assert P['baseline']==V['baseline']=='82ac107abaf37ef4eb8740863f12d5bd90cf1bfd' and V['proposal_sha256']==PS
assert V['verdict']=='PASS_MATHEMATICAL_DEPENDENCY_ROUTE_SOURCE_ONLY' and V['mathematical_acceptance_of_new_formalizations'] is False
assert V['fresh_formalization_credit']==0 and V['surviving_ancestor_losses']=={} and V['full_target_closure'] and V['DAG'] and not V['same_panel_direction_violations']
for p,h in V['owned_artifact_sha256'].items():assert sha(raw(RD+'/'+p))==h
# Pure established hashing/SVG helpers only; no author proof/migration main is executed.
hr=raw(HELPER);assert sha(hr)==read(WB)['helper']['sha256']
names={'sha','digest','descendants','title','shape','centre','item','new_edge'}
defs=[n for n in ast.parse(hr).body if isinstance(n,ast.FunctionDef) and n.name in names];assert {n.name for n in defs}==names
env={'hashlib':hashlib,'json':json,'math':math,'SVG':SVG};exec(compile(ast.Module(body=defs,type_ignores=[]),HELPER,'exec'),env)
digest,descendants,title,shape,centre,new_edge=[env[k] for k in ['digest','descendants','title','shape','centre','new_edge']]
wr=raw(WH);defs=[n for n in ast.parse(wr).body if isinstance(n,ast.FunctionDef) and n.name=='sha'];we={'hashlib':hashlib};exec(compile(ast.Module(body=defs,type_ignores=[]),WH,'exec'),we);assert we['sha'](hr)==sha(hr)
old=read('blueprint/milestones.json');A={n['id']:n for n in old['nodes']};ret=set(P['retiredIds']);new=P['newRecords'];changed=P['changedRecords'];replace={v:k for k,v in SLOTS.items()}
assert len(ret)==7 and len(new)==4 and len(changed)==8
assert peer_review['new_records']==new
PEER='continuation-maps--breaking-local-fullness'
for field in ['retiredRecords','changedSurvivingRecords']:
 for k,v in P['immutableOriginals'][field].items():
  if k==PEER:
   assert A[k]['status']=='conditional' and v['status']=='open'
   assert all(A[k][f]==v[f] for f in ['statement','assumptions','needs'])
  else:assert A[k]==v
D=copy.deepcopy(old);D['nodes']=[]
for n in old['nodes']:
 k=n['id']
 if k in replace:D['nodes'].append(copy.deepcopy(new[replace[k]]))
 elif k not in ret:D['nodes'].append(copy.deepcopy(changed.get(k,n)))
N={n['id']:n for n in D['nodes']};assert set(N)==(set(A)-ret)|set(new)
assert all(sha(enc(n))==P['allFinalRecordSHA256'][k] for k,n in N.items())
before,after=closure(A),closure(N);assert all(before[k]-ret<=after[k] for k in N if k in A)
pairs=sum(len(before[k]-ret) for k in N if k in A);assert pairs==70409
assert after[D['meta']['proofRoot']]|{D['meta']['proofRoot']}==set(N)
counts=dict(Counter(n['status'] for n in N.values()));assert len(N)==748 and counts=={'proved':610,'open':129,'conditional':9}
edges={p+'->'+k for k,n in N.items() for p in n['needs']};assert len(edges)==2022
for alias,targets in list(D['meta']['aliases'].items()):
 values=[k for k in targets if k not in ret]
 if values:D['meta']['aliases'][alias]=values
 else:del D['meta']['aliases'][alias]
aliases={'proper-ray-topology':[ARC,ESC,RAY],'raw-disc-forward-convergence':[RAW]}
for k,v in aliases.items():assert k not in N and k not in D['meta']['aliases'];D['meta']['aliases'][k]=v
cat=read('blueprint/atomic/catalogue.json');dec=read('blueprint/atomic/decisions.json');refs=read('blueprint/math-references.json');audit=read(AUDIT)
old_audit=copy.deepcopy(audit);audit_order=list(audit);pins=copy.deepcopy(audit['sourceSha256']);assert len(pins)==3165
cm={n['id']:n for n in cat['nodes']};touched=ret|set(changed)
history={'baseline':BASE,'branchReportedByRoot':BRANCH,'proposal':{'path':PD+'/proposal.json','sha256':PS},'independentReview':{'path':RD+'/review.json','sha256':VS},'originalAliases':copy.deepcopy(old['meta']['aliases']),'originalNodes':{k:copy.deepcopy(A[k]) for k in sorted(touched)},'originalCatalogueRecords':{k:copy.deepcopy(cm[k]) for k in sorted(touched)},'originalDecisions':{k:copy.deepcopy(dec['nodes'][k]) for k in sorted(touched)},'originalMathReferences':{k:copy.deepcopy(refs['nodes'][k]) for k in sorted(touched)},'originalSourceReviews':{k:copy.deepcopy(audit['activeContracts'][k]) for k in sorted(touched)},'originalActiveSupportRecords':[],'latestPeerBase':BASE,'peer240DeltaReview':{'path':PEER_REVIEW,'sha256':PEER_REVIEW_SHA},'preservation':'Exact old Lean sources, proof JSONs and historical files unchanged; no new theorem acceptance.'}
peer_payload=copy.deepcopy(audit['continuationLocalFullness4f58'])
assert peer_payload['action']==PEER and peer_payload['status']=='conditional'
assert peer_payload['conditionalOn']==A[PEER]['conditionalOn']
peer_receipts={}
for role,row in peer_payload['acceptedEvidence'].items():
 b=git_raw(row['path']);assert sha(b)==row['sha256'];peer_receipts[role]={'path':row['path'],'sha256':row['sha256']}
for p,h in peer_payload['sourceSha256'].items():
 b=git_raw(p);assert sha(b)==h and (ROOT/p).read_bytes()==b
history['latestPeerReviewFiles']={k:v for k,v in audit['reviewFiles'].items() if 'continuation-local-fullness-4f58/' in k}
assert len(history['latestPeerReviewFiles'])==6
history['latestPeerSourceEvidence']=copy.deepcopy(cat['sourceEvidence']['continuationLocalFullness4f58'])
history['latestPeerConditionalAcceptance']=copy.deepcopy(peer_payload)
history['latestPeerAcceptanceReceipts']=copy.deepcopy(peer_receipts)
history['originalProposal82PreservedAt']={'path':PD+'/proposal.json','sha256':PS}
for i,n in enumerate(cat['nodes']):
 if n['id'] in changed:cat['nodes'][i]=copy.deepcopy(changed[n['id']])
cat['nodes'].extend(copy.deepcopy(list(new.values())))
for packet_key,packet in cat.get('sourceEvidence',{}).items():
 if packet.get('current'):
  for index,record in enumerate(packet.get('records',[])):
   if ret&set(record.get('activeSupport',[])):
    history['originalActiveSupportRecords'].append({'packet':packet_key,'index':index,'record':copy.deepcopy(record)})
    record['activeSupport']=[k for k in record['activeSupport'] if k not in ret]
for k in sorted(ret):
 dec['nodes'][k]={'action':'preserve-only','reason':'Stronger physical-parameter or postcollar action preserved at '+HISTORY+' under the reviewed cofinal native route. Exact original Lean/source/reviews remain; no old acceptance is removed or discredited.'};refs['nodes'].pop(k);audit['activeContracts'].pop(k)
for k in changed:dec['nodes'][k]={'action':'keep','reason':'Exact approved same-native-family cofinal collar/readout action, still Open; no physical inverse or source-only proof credit.'}
for k in new:
 dec['nodes'][k]={'action':'keep','reason':'New self-contained Open action charged in the independently reviewed route; no theorem acceptance claimed.'}
 basis=history['originalMathReferences'][SLOTS[k]]
 if k==RAW:basis=history['originalMathReferences']['collar-coverage--disc-collar-full-convergence']
 refs['nodes'][k]=copy.deepcopy(basis);refs['nodes'][k]['context']='§3 · '+('Raw same-C disc forward convergence' if k==RAW else 'Shared native collar topology')
 refs['nodes'][k]['note']='Background location of the native collar application. This exact new statement remains Open; actual hypotheses and independent source/math review are in '+RD+'/report.md. No source head or physical-parameter injectivity is inferred from this citation.'
assert CG not in pins and sha(raw(CG))==CG_SHA and any(r['path']==CG and r['sha256']==CG_SHA for r in PV['sources'])
audit['sourceSha256'][CG]=CG_SHA;assert all(audit['sourceSha256'][k]==h for k,h in pins.items()) and len(audit['sourceSha256'])==3166
basis_paths=[PEER_REVIEW,PD+'/proposal.json',PD+'/report.md',PD+'/source-provenance.json',RD+'/review.json',RD+'/report.md',HISTORY,OWN+'/report.md']
def check(path,decl,hyp):
 assert path in audit['sourceSha256'] and sha(raw(path))==audit['sourceSha256'][path]
 text=raw(path).decode();m=re.search(r'\b(?:theorem|def|structure|abbrev)\s+'+re.escape(decl)+r'\b',text);assert m,(path,decl)
 return {'path':path,'declaration':decl,'line':text.count('\n',0,m.start())+1,'materialHypotheses':hyp,'role':'definition/ingredient only','qualificationBoundary':'Existing definition or source ingredient only; action remains Open. No new Lean body, wrapper or helper qualification is asserted.'}
checks={ARC:[check(CG,'isOpen_image_of_locallyReal','Openness GIVEN an injected curve in real coordinates; does not erase loops. Endpoint arc extraction is the new Open theorem.')],ESC:[check('JainFirst/Unconditional/Gluing/CollarAssembly.lean','firstCountable_of_locallyReal','Local-real/first-countable interface only. New escape statement must prove actual compact-subsequence exclusion in the native topology.')],RAY:[check(CG,'isOpenEmbedding_gluingParam','Requires an already injected curve. New Open ray must construct injection, strict tails and pointwise prefix-bounded readback.')],RAW:[check('JainFirst/NativeInterface/V2/Boundary.lean','ParametrizedConverges','Full original convergence record, not preglue C0 or an assumed desired limit. New producer must assemble every clause for SAME-C raw physical epsilon and same face.')]}
for k in new:audit['activeContracts'][k]={'nodeSha256':digest(new[k]),'reviewBasis':copy.deepcopy(basis_paths),'sourceChecks':copy.deepcopy(checks[k]),'scope':'New Open original-contract producer. Source/math route only; no executable or mathematical formalization acceptance.'}
for k in changed:
 e=audit['activeContracts'][k];e['nodeSha256']=digest(changed[k]);e['reviewBasis']=unique(e['reviewBasis']+basis_paths);e['previousReview']=HISTORY+'#/originalSourceReviews/'+k
 row=check('JainFirst/Unconditional/Gluing/CollarAssembly.lean','tendsto_iff_conv','Actual pointwise raw lifts and EVERY-tail cofinal coverage must come from the retained native producers and new Open ray; no physical-parameter inverse.')
 if k=='collar-coverage--disc-collar':row=check('JainFirst/Unconditional/BrokenEndAcceptance/FibreCollar.lean','ClassFibreCollar','Direct record assembly in OneDimensionalPolygons B with same-point native_strip/native_moduliPoint/chart_transport; no full StripModuli openness or automatic ofStrip.')
 e['sourceChecks']=unique(e['sourceChecks']+[row])
assert sum(k in A and k not in changed for k in N)==736 and all(audit['activeContracts'][k]==old_audit['activeContracts'][k] for k in N if k in A and k not in changed)
assert all(history['originalSourceReviews'][k]==old_audit['activeContracts'][k] for k in touched)
assert set(audit['activeContracts'])==set(N) and all(audit['activeContracts'][k]['nodeSha256']==digest(n) for k,n in N.items())
required={f for n in N.values() for f in n['files']}|{r['path'] for e in audit['activeContracts'].values() for r in e['sourceChecks']};assert required<=audit['sourceSha256'].keys()
summary={'baseline':BASE,'branchReportedByRoot':BRANCH,'proposalSha256':PS,'independentReviewSha256':VS,'peer240DeltaReview':{'path':PEER_REVIEW,'sha256':PEER_REVIEW_SHA},'history':HISTORY,'retiredOpen':sorted(k for k in ret if A[k]['status']=='open'),'retiredConditional':sorted(k for k in ret if A[k]['status']=='conditional'),'newOpen':list(new),'changedSurvivingNodes':sorted(changed),'newLegacyChildren':{'collar-coverage':list(new)},'newAliases':aliases,'retirementCost':'6 Open + 1 Conditional retire; 4 Open added; net 2 Open + 1 Conditional = 3 unfinished fewer','newTheoremOrCompilerAcceptance':False,'canonicalApplySupported':False}
D['meta'][CAMPAIGN]=copy.deepcopy(summary);audit[CAMPAIGN]=copy.deepcopy(summary);audit['activeNodeCount']=748;audit['activeEdgeCount']=2022;audit['statusCounts']=counts
assert [k for k in audit if k in audit_order]==audit_order
assert audit['continuationLocalFullness4f58']==peer_payload and audit['reviewFiles']==old_audit['reviewFiles']
manifest=read('blueprint/atomic/manifest.json');history['latestPeerManifestAcceptance']=copy.deepcopy(manifest['continuationLocalFullness4f58']);manifest[CAMPAIGN]=copy.deepcopy(summary)
# Preserve all surviving node/edge/decorative objects. Only clone four vacant slots.
layout=read('blueprint/frozen_layout.json');old_layout=copy.deepcopy(layout);g=next(c for c in layout['children'] if c['attributes'].get('id')=='graph0');og=copy.deepcopy(g)
on={c['attributes']['id'][5:]:copy.deepcopy(c) for c in g['children'] if c['attributes'].get('class')=='node'};oe={title(c):copy.deepcopy(c) for c in g['children'] if c['attributes'].get('class')=='edge'}
clones={}
for k,slot in SLOTS.items():
 v=copy.deepcopy(on[slot]);texts=[x for x in descendants(v) if x['tag']==SVG+'text'];assert len(texts)==len(LABELS[k]) and ' '.join(LABELS[k])==new[k]['title'];ta=[copy.deepcopy(x['attributes']) for x in texts]
 for x in descendants(v):
  for attr,value in list(x['attributes'].items()):
   if attr=='id' or attr.endswith('href'):x['attributes'][attr]=value.replace(slot,k)
   elif attr.endswith('title'):x['attributes'][attr]=new[k]['title']+' — Open'
  if x['tag']==SVG+'title' and x['text']==slot:x['text']=k
 for x,line in zip(texts,LABELS[k]):x['text']=line;assert x['attributes']['font-size']=='13.00'
 assert shape(v)==shape(on[slot]) and centre(v)==centre(on[slot]) and [x['attributes'] for x in texts]==ta;clones[k]=v
children=[]
for c in g['children']:
 kind=c['attributes'].get('class')
 if kind=='node':
  key=c['attributes']['id'][5:]
  if key in replace:children.append(clones[replace[key]])
  elif key not in ret:children.append(c)
 elif kind=='edge':
  if title(c) in edges:children.append(c)
 else:children.append(c)
g['children']=children;fn={c['attributes']['id'][5:]:c for c in children if c['attributes'].get('class')=='node'};assert set(fn)==set(N)
added=edges-set(oe);assert len(added)==46
for value in sorted(added):
 a,b=value.split('->');e=new_edge(a,b,fn);e['attributes']['id']='edge-proper-ray-'+sha(value.encode())[:16];g['children'].insert(0,e)
fe={title(c):c for c in g['children'] if c['attributes'].get('class')=='edge'};assert set(fe)==edges
assert all(fn[k]==on[k] for k in N if k in A) and all(fe[k]==oe[k] for k in edges&set(oe))
decor=lambda group:[c for c in group['children'] if c['attributes'].get('class') not in {'node','edge'}]
assert decor(g)==decor(og) and layout['attributes']==old_layout['attributes']
ids=[c['attributes']['id'] for c in g['children'] if c['attributes'].get('id')];assert len(ids)==len(set(ids))
areas=read('blueprint/layout_areas.json')
for area in areas['areas']:
 for panel in area['panels']:panel['nodeIds']=[replace.get(k,k) for k in panel['nodeIds'] if k not in ret or k in replace]
pm={k:(a['id'],p['id']) for a in areas['areas'] for p in a['panels'] for k in p['nodeIds']};assert set(pm)==set(N)
for a,b in (s.split('->') for s in added):
 if pm[a]==pm[b]:assert centre(fn[a])[1]<centre(fn[b])[1],('same-panel direction',a,b)
empty=[(a['id'],p['id']) for a in areas['areas'] for p in a['panels'] if not p['nodeIds']];assert not empty
frozen={'groups':D['meta']['groups'],'nodes':[{k:n[k] for k in ['id','title','group','needs']} for n in D['nodes']]}
objects={'blueprint/milestones.json':D,'blueprint/atomic/catalogue.json':cat,'blueprint/atomic/decisions.json':dec,'blueprint/math-references.json':refs,AUDIT:audit,HISTORY:history,'blueprint/frozen.json':frozen,'blueprint/frozen_layout.json':layout,'blueprint/layout_areas.json':areas,'blueprint/atomic/manifest.json':manifest}
lock=read('blueprint/frozen.lock.json');lock.update(date='2026-12-10',nodes=748,edges=2022,reason=lock['reason']+' Reviewed cofinal native route; all surviving node/edge objects and decorations exact; four new nodes reuse approved retired boundaries and positions.')
for name in ['frozen.json','frozen_layout.json','layout_areas.json']:lock['files'][name]=sha(enc(objects['blueprint/'+name]))
objects['blueprint/frozen.lock.json']=lock
assert set(refs['nodes'])==set(N) and set(dec['nodes'])=={n['id'] for n in cat['nodes']} and all(next(n for n in cat['nodes'] if n['id']==k)==A[k] for k in ret)
outputs={p:enc(v) for p,v in objects.items()};assert not any(p.startswith(('JainFirst/','paper/','tools/','.github/')) for p in outputs)
ledger={'baseline':BASE,'branchReportedByRoot':BRANCH,'proposalSha256':PS,'reviewSha256':VS,'before':dict(Counter(n['status'] for n in A.values())),'after':counts,'nodes':748,'arrows':2022,'retiredOpen':sorted(k for k in ret if A[k]['status']=='open'),'retiredConditional':sorted(k for k in ret if A[k]['status']=='conditional'),'newOpen':list(new),'changedSurvivors':sorted(changed),'survivingAncestorPairsChecked':pairs,'survivingAncestorLosses':{},'DAG':True,'exactTargetClosure':True,'danglingNeeds':[],'orphans':[],'all736UnaffectedSourceReviewsExact':True,'all15OriginalSourceReviewsDeepcopiedExact':True,'old3165SourcePinsExact':True,'newSourceFingerprintsOnly':{CG:CG_SHA},'survivingFrozenNodesExact':744,'retainedFrozenEdgesExact':len(edges&set(oe)),'addedEdges':sorted(added),'removedEdges':sorted(set(oe)-edges),'reusedSlotBoundariesAndTextAttributesExact':True,'allDecorationsAndViewBoxExact':True,'samePanelDirectionViolations':[],'emptyPanels':empty,'aliasesAdded':aliases,'newLegacyChildren':summary['newLegacyChildren'],'openDecrease':2,'conditionalDecrease':1,'unfinishedDecrease':3,'newCompilerOrTheoremAcceptance':False,'canonicalApplySupported':False}
bindings={'baselineCommit':BASE,'branchReportedByRoot':BRANCH,'baselineFiles':PINS,'proposal':{'path':PD+'/proposal.json','sha256':PS},'independentReview':{'path':RD+'/review.json','sha256':VS,'reportSha256':RS,'graphReviewSha256':GS,'peer240DeltaReview':{'path':PEER_REVIEW,'sha256':PEER_REVIEW_SHA}},'helper':{'path':HELPER,'sha256':sha(hr),'pureNames':sorted(names)},'weightHelper':{'path':WH,'sha256':sha(wr),'pureNames':['sha']},'sources':PV['sources'],'oldGlobalSourceInventoryCanonicalSHA256':sha(enc(pins)),'oldGlobalSourceCount':3165,'newGlobalSourceFingerprintsOnly':{CG:CG_SHA},'newPinIsNotTheoremQualification':True,'oldProofJsonAndSourceFilesUntouched':True,'latestPeerConditionalAcceptancePreservedExact':True,'latestPeerAcceptedReceipts':peer_receipts,'latestPeerAcceptedSourceSha256':peer_payload['sourceSha256'],'latestPeerSixReviewFiles':history['latestPeerReviewFiles'],'peerDiffCounts':peer_review['peer_diff_file_counts'],'changedNodeSha256':{k:digest(N[k]) for k in sorted(set(new)|set(changed))},'immutableGitReadsOnly':True,'noGitMutationLeanBuildNetworkOrCanonicalApply':True}
report=('Migration packet only, baseline '+BASE+', branch reported by root '+BRANCH+'. Exact proposal '+PS+' and independent source-only review '+VS+', plus latest peer-delta review '+PEER_REVIEW_SHA+', gate emission. No canonical apply mode or Git mutation/Lean/build/network/cache operation; baseline inputs are immutable Git blobs.\n\n'
 '748 nodes: 610 Formalized / 129 Open / 9 Conditional; 2022 arrows. Six Open and one accepted Conditional preserved outside the active graph, four new Open, eight exact changed survivors. All 70,409 surviving ancestor pairs checked, no cycles/orphans, full target closure. No theorem/status promotion.\n\n'
 '744 surviving node objects and all retained edge objects are exact. Four new nodes reuse approved boundaries/coordinates and all text attributes at normal 13.00 font size. 46 bounded edge objects use the established frozen-endpoint helper. All decorations/viewBox exact; memberships only retire or replace approved IDs. No empty panel or same-panel direction violation.\n\n'
 'All 15 latest original records/catalogue/decisions/references/reviews, original aliases and changed support records are deep-copied to before-history, including the accepted Conditional K record with its exact guards, eight source-support records, six reviewFiles, complete acceptance topkey and manifest capsule. All 3165 latest peer source fingerprints remain exact; only required existing CollarGluing.lean fingerprint is added, without theorem qualification. All 736 unaffected source reviews and audit key order exact. No old proof JSON/source/controller/template/paper file is output.\n\n'
 'All new and revised native work remains Open. Direct ClassFibreCollar assembly is in the actual stratum, without ambient StripModuli openness. The physical selector is pointwise/prefix-bounded/cofinal, not continuous. H compact-prefix deletion begins strictly above the old open continuity threshold; an allowed tail trim, not new action. Root reviews/copies verified outputs; original builder runs only after that separate canonical application.\n')
own_files={'ledger.json':enc(ledger),'sourcebindings.json':enc(bindings),'report.md':report.encode()}
result={'baseline':BASE,'branchReportedByRoot':BRANCH,'proposalSha256':PS,'independentReviewSha256':VS,'peer240DeltaReview':{'path':PEER_REVIEW,'sha256':PEER_REVIEW_SHA},'nodes':748,'statusCounts':counts,'arrows':2022,'canonicalApplySupported':False,'outputSha256':{p:sha(b) for p,b in outputs.items()},'ownArtifactSha256':{p:sha(b) for p,b in own_files.items()},'emptyPanels':empty,'samePanelDirectionViolations':[],'writerSha256':sha(Path(__file__).read_bytes())}
if not args.check_only:
 target=HERE/'packet';assert target.resolve().is_relative_to(HERE)
 for p,b in outputs.items():dest=target/p;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
 for p,b in own_files.items():(HERE/p).write_bytes(b)
 (HERE/'summary.json').write_bytes(enc(result));result['packetRoot']=str(target)
print(json.dumps(result,ensure_ascii=False,indent=2))
