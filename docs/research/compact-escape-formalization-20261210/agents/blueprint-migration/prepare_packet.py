#!/usr/bin/env python3
# Pending one-node acceptance packet only. No canonical apply, Git, Lean/build or network.
import argparse,copy,hashlib,json,re
from collections import Counter
from pathlib import Path
OWNER_ROOT=Path(__file__).resolve().parents[5];ROOT=OWNER_ROOT;HERE=Path(__file__).resolve().parent
OWN='docs/research/compact-escape-formalization-20261210/agents/blueprint-migration'
TARGET='generic-topology--escape-from-unique-limits'
SOURCE_COMMIT='8e342f9580bfc4bb190da0c334ca77a512af7f0f'
EVIDENCE='blueprint/evidence/compact-escape-20261210'
ACCEPTANCE=EVIDENCE+'/acceptance.json';MATH=EVIDENCE+'/mathematics.md';REVIEW=EVIDENCE+'/review.md'
HISTORY='blueprint/atomic/history/compact-escape-20261210-before.json'
AUDIT='blueprint/evidence/complete-source-audit.json';CAMPAIGN='compactEscapeFormalization20261210'
MAIN='JainFirst/Analysis/CompactEscape.lean';GUARD='JainFirst/Analysis/CompactEscapeAudit.lean'
MANIFEST='ci/lean/contributions/compact-escape-20261210.json'
SOURCES={MAIN:'5c8201a5b8b3e91e79dd2ebe56ae2f13124998328fd36edbc8a451cf6cea32ae',GUARD:'e685d176c945af5950d50f7c6d0eff3066222495fbf5f032047e2a87287a4690',MANIFEST:'000be44cd8526957d2d78747e152f777217194576817d4edc06365cd7b7c65b8'}
INPUT_PATHS=['blueprint/milestones.json', 'blueprint/atomic/catalogue.json', 'blueprint/atomic/decisions.json', 'blueprint/math-references.json', 'blueprint/evidence/complete-source-audit.json', 'blueprint/atomic/manifest.json', 'blueprint/frozen.json', 'blueprint/frozen_layout.json', 'blueprint/layout_areas.json', 'blueprint/frozen.lock.json']
PINS={}
INPUT_BYTES={}
FROZEN=['blueprint/frozen.json','blueprint/frozen_layout.json','blueprint/layout_areas.json','blueprint/frozen.lock.json']
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(j):return (json.dumps(j,ensure_ascii=False,indent=2)+'\n').encode()
def read(p):return json.loads(INPUT_BYTES[p] if p in INPUT_BYTES else (ROOT/p).read_bytes())
def digest(n):return sha(json.dumps({k:v for k,v in n.items() if k not in {'sources','mathReferences','mathContext','mathReferenceNote'}},ensure_ascii=False,sort_keys=True).encode())
def uniq(xs):
 out=[]
 for x in xs:
  if x not in out:out.append(copy.deepcopy(x))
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

ap=argparse.ArgumentParser(description='Emit a status-only owned packet AFTER parent acceptance. No apply mode.')
ap.add_argument('--repo',required=True,type=Path);ap.add_argument('--acceptance-sha256',required=True);ap.add_argument('--mathematics-sha256',required=True);ap.add_argument('--review-sha256',required=True);ap.add_argument('--check-only',action='store_true');args=ap.parse_args()
assert str(HERE.relative_to(OWNER_ROOT))==OWN
ROOT=args.repo.resolve();INPUT_BYTES={p:(ROOT/p).read_bytes() for p in INPUT_PATHS};PINS={p:sha(b) for p,b in INPUT_BYTES.items()}
for p,h in PINS.items():assert sha((ROOT/p).read_bytes())==h,('baseline metadata drift',p)
evidence_hashes={ACCEPTANCE:args.acceptance_sha256,MATH:args.mathematics_sha256,REVIEW:args.review_sha256}
for p,h in evidence_hashes.items():assert re.fullmatch('[0-9a-f]{64}',h) and sha((ROOT/p).read_bytes())==h,('missing/unfrozen parent evidence',p)
acceptance=read(ACCEPTANCE)
assert acceptance['status']=='accepted' and acceptance['action']==TARGET
assert acceptance['sourceCommit']==SOURCE_COMMIT and acceptance['sourceSha256']==SOURCES
for p,h in SOURCES.items():assert sha((ROOT/p).read_bytes())==h,('accepted source drift',p)
manifest=read(MANIFEST);assert manifest=={'action':TARGET,'roots':['JainFirst.Analysis.CompactEscape'],'audits':['JainFirst.Analysis.CompactEscapeAudit']}
old=read('blueprint/milestones.json');D=copy.deepcopy(old);A={n['id']:n for n in old['nodes']};before_counts=dict(Counter(n['status'] for n in A.values()));after_counts=before_counts.copy();after_counts['open']-=1;after_counts['proved']+=1;node_count=len(A);edge_count=sum(len(n['needs']) for n in A.values())
original=copy.deepcopy(A[TARGET]);assert original['status']=='open' and original['needs']==[]
node=copy.deepcopy(original);node['status']='proved';node['files']=[MAIN,GUARD]
node['evidence']='Formalized by JainFirst.Analysis.CompactEscape.eventually_not_mem_compact_of_no_divergent_subsequence for the SAME nonnegative half-ray map in any first-countable space, with exactly the original divergent-time/subsequence exclusion premise. No continuity or Hausdorffness is assumed. Failure of compact escape chooses times at least n in one compact; first-countable compact subsequence extraction contradicts that same exclusion. exists_ray_bound_of_no_divergent_subsequence is the explicit bound readout of this same eventual conclusion. Exact source '+SOURCE_COMMIT+' and its exhaustive actual-origin/closed-contract/recursive-Std3 audit are accepted only as recorded in '+ACCEPTANCE+'. The original statement, assumptions and prerequisites are unchanged. This generic implication supplies no native exclusion proof, ray, collar, geometric construction or broader compactness theorem.'
assert {k:v for k,v in node.items() if k not in {'status','files','evidence'}}=={k:v for k,v in original.items() if k not in {'status','files','evidence'}}
D['nodes']=[copy.deepcopy(node if n['id']==TARGET else n) for n in old['nodes']];N={n['id']:n for n in D['nodes']};assert all(n==A[k] for k,n in N.items() if k!=TARGET)
assert dict(Counter(n['status'] for n in N.values()))==after_counts
assert closure(A)==closure(N) and sum(len(n['needs']) for n in N.values())==edge_count
cat=read('blueprint/atomic/catalogue.json');dec=read('blueprint/atomic/decisions.json');refs=read('blueprint/math-references.json');audit=read(AUDIT);atomic_manifest=read('blueprint/atomic/manifest.json')
oldcat=copy.deepcopy(cat);olddec=copy.deepcopy(dec);oldrefs=copy.deepcopy(refs);oldaudit=copy.deepcopy(audit);oldmanifest=copy.deepcopy(atomic_manifest)
catnodes={n['id']:n for n in cat['nodes']};assert all(catnodes[k]==n for k,n in A.items())
assert audit['statusCounts']==before_counts
history={'baselineGraphSha256':PINS['blueprint/milestones.json'],'inputRepository':str(ROOT),'baselineBinding':'Live parent-owned metadata; exact byte fingerprints, no Git lookup','action':TARGET,'originalNode':copy.deepcopy(original),'originalCatalogueRecord':copy.deepcopy(catnodes[TARGET]),'originalDecision':copy.deepcopy(dec['nodes'][TARGET]),'originalMathReferences':copy.deepcopy(refs['nodes'][TARGET]),'originalSourceReview':copy.deepcopy(audit['activeContracts'][TARGET]),'originalAliases':copy.deepcopy(old['meta'].get('aliases',{})),'originalStatusCounts':dict(Counter(n['status'] for n in A.values())),'acceptance':{'path':ACCEPTANCE,'sha256':args.acceptance_sha256},'preservation':'All peer proof/acceptance/history records unchanged. This snapshots only the exact prior compact-escape action.'}
for i,n in enumerate(cat['nodes']):
 if n['id']==TARGET:cat['nodes'][i]=copy.deepcopy(node)
assert CAMPAIGN not in cat['sourceEvidence']
cat['sourceEvidence'][CAMPAIGN]={'action':TARGET,'status':'proved','current':True,'sourceCommit':SOURCE_COMMIT,'acceptance':ACCEPTANCE,'acceptanceSha256':args.acceptance_sha256,'scope':'Only the unchanged generic compact-escape implication. Native exclusion, proper rays and collars remain separate.','records':[{'path':p,'sourceSha256':SOURCES[p],'activeSupport':[TARGET],'role':'implementation' if p==MAIN else 'exhaustive actual-origin and exact-contract audit'} for p in [MAIN,GUARD]]}
dec['nodes'][TARGET]={'action':'keep','reason':'Exact original generic compact-escape statement accepted from the frozen source/audit and parent evidence capsule; no new native hypothesis or geometric credit.'}
refs['nodes'][TARGET]['note']='The generic first-countable compact-escape implication is Formalized with its unchanged same-map/divergent-time exclusion hypothesis; see '+MATH+' and '+ACCEPTANCE+'. The cited collar location is application context. Native sequence exclusion and geometric collars are not proved by this theorem.'
oldpins=copy.deepcopy(audit['sourceSha256']);old_pin_count=len(oldpins)
new_pin_paths=[]
for p in [MAIN,GUARD]:
 if p in oldpins:assert oldpins[p]==SOURCES[p]
 else:audit['sourceSha256'][p]=SOURCES[p];new_pin_paths.append(p)
assert len(audit['sourceSha256'])==old_pin_count+len(new_pin_paths) and all(audit['sourceSha256'][p]==h for p,h in oldpins.items())
oldreviews=copy.deepcopy(audit['reviewFiles'])
for p,h in evidence_hashes.items():
 key=str(Path(p).relative_to('blueprint'));assert key not in audit['reviewFiles'] or audit['reviewFiles'][key]==h;audit['reviewFiles'][key]=h
text=(ROOT/MAIN).read_text();checks=[]
for head,hyp in [('eventually_not_mem_compact_of_no_divergent_subsequence','Exact first-countability, c:Ici 0 -> X and SAME divergent-time sequence/subsequence exclusion; arbitrary compact K. No continuity, T2 or geometry premise.'),('exists_ray_bound_of_no_divergent_subsequence','Equivalent explicit nonnegative bound readout of the SAME compact-escape conclusion; the bound is a conclusion, not an extra uniform premise.')]:
 m=re.search(r'\btheorem\s+'+head+r'\b',text);assert m
 checks.append({'path':MAIN,'declaration':head,'line':text.count('\n',0,m.start())+1,'materialHypotheses':hyp,'role':'accepted original generic theorem/readout','qualification':ACCEPTANCE})
guard=(ROOT/GUARD).read_text();assert 'run_cmd do' in guard
checks.append({'path':GUARD,'declaration':'actual-origin and exact-contract run_cmd audit','line':guard.count('\n',0,guard.index('run_cmd do'))+1,'materialHypotheses':'All actual implementation-origin declarations, including private/generated, exact exported contracts at their common universe, closed types/bodies and recursive Std3; audit-local machinery supplies no implementation credit.','role':'accepted exhaustive implementation audit','qualification':ACCEPTANCE})
audit_order=list(audit);entry=audit['activeContracts'][TARGET]
entry['nodeSha256']=digest(node);entry['reviewBasis']=uniq(entry['reviewBasis']+[ACCEPTANCE,MATH,REVIEW,HISTORY,OWN+'/report.md']);entry['sourceChecks']=checks;entry['previousReview']=HISTORY+'#/originalSourceReview';entry['scope']='Accepted exact generic compact-escape action only; caller still proves its native exclusion premise. No proper-ray, collar, extraction or full-proof acceptance.'
summary={'action':TARGET,'sourceCommit':SOURCE_COMMIT,'acceptance':{'path':ACCEPTANCE,'sha256':args.acceptance_sha256},'evidenceSha256':evidence_hashes,'history':HISTORY,'statusBefore':'open','statusAfter':'proved','statusCountsBefore':before_counts,'statusCountsAfter':after_counts,'nodes':node_count,'edges':edge_count,'inputRepository':str(ROOT),'originalStatementNeedsAssumptionsUnchanged':True,'allFrozenFilesUnchanged':True,'noMigrationAuthorityClaimed':True,'canonicalApplySupported':False}
D['meta'][CAMPAIGN]=copy.deepcopy(summary);audit[CAMPAIGN]=copy.deepcopy(summary);audit['activeNodeCount']=node_count;audit['activeEdgeCount']=edge_count;audit['statusCounts']=summary['statusCountsAfter'];atomic_manifest[CAMPAIGN]=copy.deepcopy(summary)
assert [k for k in audit if k in audit_order]==audit_order
assert set(audit['activeContracts'])==set(N) and all(audit['activeContracts'][k]['nodeSha256']==digest(n) for k,n in N.items())
assert all(audit['activeContracts'][k]==oldaudit['activeContracts'][k] for k in N if k!=TARGET)
assert all(cat['sourceEvidence'][k]==v for k,v in oldcat['sourceEvidence'].items())
assert all(audit['reviewFiles'][k]==h for k,h in oldreviews.items())
for p in FROZEN:assert sha((ROOT/p).read_bytes())==PINS[p]
objects={'blueprint/milestones.json':D,'blueprint/atomic/catalogue.json':cat,'blueprint/atomic/decisions.json':dec,'blueprint/math-references.json':refs,AUDIT:audit,'blueprint/atomic/manifest.json':atomic_manifest,HISTORY:history}
outputs={p:enc(v) for p,v in objects.items()};assert not set(outputs)&set(FROZEN)
assert not any(p.startswith(('JainFirst/','paper/','tools/','.github/')) for p in outputs)
# Preserve enough independent before-fingerprints for a checker after root applies.
baseline={'action':TARGET,'inputSha256':PINS,'inputRepository':str(ROOT),'expectedNodeCount':node_count,'expectedEdgeCount':edge_count,'expectedStatusCounts':after_counts,'nodeSha256':{k:sha(enc(n)) for k,n in A.items()},'auditEntrySha256':{k:sha(enc(v)) for k,v in oldaudit['activeContracts'].items()},'catalogueNodeSha256':{k:sha(enc(n)) for k,n in catnodes.items()},'sourcePins':oldpins,'reviewFiles':oldreviews,'sourceEvidenceSha256':{k:sha(enc(v)) for k,v in oldcat['sourceEvidence'].items()},'decisionSha256':{k:sha(enc(v)) for k,v in olddec['nodes'].items()},'mathReferenceSha256':{k:sha(enc(v)) for k,v in oldrefs['nodes'].items()},'manifestBeforeCanonicalSHA256':sha(enc(oldmanifest)),'auditOldKeyOrder':list(oldaudit),'auditUntouchedFieldsSha256':{k:sha(enc(v)) for k,v in oldaudit.items() if k not in {'activeContracts','sourceSha256','reviewFiles','activeNodeCount','activeEdgeCount','statusCounts'}},'frozenSha256':{p:PINS[p] for p in FROZEN},'expectedNode':node,'expectedEvidenceSha256':evidence_hashes,'expectedSourceSha256':SOURCES,'campaignKey':CAMPAIGN}
ledger={'action':TARGET,'sourceCommit':SOURCE_COMMIT,'parentAcceptanceSha256':args.acceptance_sha256,'nodes':node_count,'edges':edge_count,'before':summary['statusCountsBefore'],'after':summary['statusCountsAfter'],'changedActiveRecords':[TARGET],'allOtherNodesAndReviewsExact':node_count-1,'statementNeedsAssumptionsExact':True,'ancestryAndTopologyUnchanged':True,'allFrozenFilesByteExact':True,'oldSourcePinsPreserved':old_pin_count,'newSourcePins':new_pin_paths,'oldPeerEvidenceAndSourceRecordsExact':True,'newHypothesesOrGeometricCredit':False,'originalBuilderRunByWriter':False,'rebuildCommandForRoot':'python3 blueprint/build.py','relayoutOrFreezeRequired':False,'canonicalApplySupported':False}
bindings={'sourceCommit':SOURCE_COMMIT,'sourceSha256':SOURCES,'baselineMetadataSha256':PINS,'inputRepository':str(ROOT),'parentEvidenceSha256':evidence_hashes,'parentAcceptance':copy.deepcopy(acceptance),'newTheoremAcceptanceAuthority':'Parent accepted capsule only; writer infers no acceptance from pending hosted CI or a receipt alone.','sameOriginalContract':True,'noGitLeanBuildNetworkOrCanonicalApply':True}
report=('Pending status-only packet, activated only by exact parent accepted evidence hashes. Action '+TARGET+', source '+SOURCE_COMMIT+'. Counts computed from live input '+str(ROOT)+': '+str(node_count)+' nodes, '+str(after_counts)+', '+str(edge_count)+' arrows. Exactly one action changes Open to Formalized; statement, assumptions and needs are identical. All '+str(node_count-1)+' other nodes/reviews, peer capsules/sourceEvidence, all '+str(old_pin_count)+' prior pins and historical files are unchanged. Two accepted Lean fingerprints and three parent evidence hashes are added.\n\n'
 'Frozen graph inventory, layout, area memberships and locks remain byte-for-byte unchanged and are not packet outputs. Root rebuilds the actual blueprint with `python3 blueprint/build.py` after separately reviewing/applying the packet, without --freeze or --relayout; the existing renderer updates status/readiness colors. This writer never runs the builder or applies canonical files. `check_preservation.py` checks the emitted packet by default, or root can run it with --applied after applying and optionally --rendered after rebuilding to verify actual SVG numeric geometry.\n\n'
 'Only the generic first-countable compact-escape implication and its equivalent explicit bound readout are accepted here. No continuity/T2 hypothesis, native exclusion proof, chart, proper ray, collar or broader compactness credit is added. Hosted Linux is not inferred accepted; exact qualification scope is solely the parent acceptance capsule.\n')
own_files={'baseline-preservation.json':enc(baseline),'ledger.json':enc(ledger),'sourcebindings.json':enc(bindings),'report.md':report.encode()}
result={'action':TARGET,'sourceCommit':SOURCE_COMMIT,'parentEvidenceSha256':evidence_hashes,'nodes':node_count,'statusCounts':after_counts,'arrows':edge_count,'outputSha256':{p:sha(b) for p,b in outputs.items()},'ownArtifactSha256':{p:sha(b) for p,b in own_files.items()},'unchangedFrozenFiles':{p:PINS[p] for p in FROZEN},'writerSha256':sha(Path(__file__).read_bytes()),'canonicalApplySupported':False}
if not args.check_only:
 assert all((ROOT/p).read_bytes()==b for p,b in INPUT_BYTES.items()),'Input metadata changed during preparation; retry after peer update completes'
 target=HERE/'packet';assert target.resolve().is_relative_to(HERE)
 for p,b in outputs.items():dest=target/p;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
 for p,b in own_files.items():(HERE/p).write_bytes(b)
 (HERE/'summary.json').write_bytes(enc(result));result['packetRoot']=str(target)
print(json.dumps(result,ensure_ascii=False,indent=2))
