from pathlib import Path
import json,hashlib,copy,subprocess,collections,re
ROOT=Path('/tmp/jain-native-blueprint-refresh-440d/repo')
BASE='d1cf2d300aa274b477404feb7015d54a418ae919'
ACTION='continuation-maps--breaking-native-continuity'
KEY='continuationNativeContinuity440d'
class ExactInt(int):
    def __new__(cls, token):
        o=super().__new__(cls,token); o.token=token; return o
class ExactFloat(str):
    pass
def read(text):
    return json.loads(text,parse_int=ExactInt,parse_float=ExactFloat)
def dump(x,level=0):
    if isinstance(x,ExactFloat): return str(x)
    if isinstance(x,ExactInt): return x.token
    if x is None: return 'null'
    if x is True: return 'true'
    if x is False: return 'false'
    if isinstance(x,str): return json.dumps(x,ensure_ascii=False)
    if isinstance(x,int): return str(x)
    ind='  '*level; sub=ind+'  '
    if isinstance(x,list):
        return '[]' if not x else '[\n'+',\n'.join(sub+dump(v,level+1) for v in x)+'\n'+ind+']'
    if isinstance(x,dict):
        return '{}' if not x else '{\n'+',\n'.join(sub+json.dumps(k,ensure_ascii=False)+': '+dump(v,level+1) for k,v in x.items())+'\n'+ind+'}'
    raise TypeError(type(x))
def number_tokens(x,path=()):
    if isinstance(x,(ExactInt,ExactFloat)):
        return {path:x.token if isinstance(x,ExactInt) else str(x)}
    if isinstance(x,bool) or x is None or isinstance(x,str): return {}
    if isinstance(x,int): return {path:str(x)}
    if isinstance(x,list):
        out={}
        for i,v in enumerate(x): out.update(number_tokens(v,path+(i,)))
        return out
    if isinstance(x,dict):
        out={}
        for k,v in x.items(): out.update(number_tokens(v,path+(k,)))
        return out
    raise TypeError(type(x))
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def canonical_node(n):
    return sha(json.dumps({k:v for k,v in n.items() if k not in {'sources','mathReferences','mathContext','mathReferenceNote'}},ensure_ascii=False,sort_keys=True).encode())
def old_bytes(path):return subprocess.check_output(['git','show',BASE+':'+path],cwd=ROOT)
W=ROOT.parent
paths=['blueprint/atomic/catalogue.json','blueprint/evidence/complete-source-audit.json']
expected=['8c87dcfa065ca95e121edeaf7662aa30dd898d8d02dc41b2927fa5886891a231','3093b5c5eace0ab5bd3f95745385c9e5b022da4cde5c4e089cf8db2af6e00fc0']
raw={p:(ROOT/p).read_bytes() for p in paths}
for p,h in zip(paths,expected):assert sha(raw[p])==h and raw[p]==old_bytes(p),p
old={p:read(raw[p]) for p in paths};new=copy.deepcopy(old)
milestone_path='blueprint/milestones.json';milestone_bytes=(ROOT/milestone_path).read_bytes();milestones=read(milestone_bytes)
assert milestone_bytes==old_bytes(milestone_path)
live={n['id']:n for n in milestones['nodes']}
assert ACTION not in live and ACTION not in old[paths[1]]['activeContracts']
decision_path='blueprint/atomic/decisions.json';decision_bytes=(ROOT/decision_path).read_bytes();decisions=json.loads(decision_bytes)
assert decision_bytes==old_bytes(decision_path) and decisions['nodes'][ACTION]['action']=='preserve-only'
t=json.loads((W/'inputs/pending-template.json').read_text())
apath='docs/validation/continuation-native-continuity-440d/hosted-success-48491437790/acceptance.json'
araw=(ROOT/apath).read_bytes();a=json.loads(araw)
assert blob(araw)=='b7a45d733682a28eb60cac797d97cdfc93c32b55'
assert a['action']==ACTION and a['disposition']=='accepted-conditional-same-family-continuity'
assert a['producer']['fresh_roots']==110 and a['producer']['fresh_owned_roots']==9
node=copy.deepcopy(t['proposal']['targetNodeInBothFiles']['replacement'])
old_tail='The three original prerequisite arrows and the same-family smooth-recovery input are retained.'
new_tail='The preserved catalogue record retains all three original prerequisites and the same-family smooth-recovery input. The current proof route has retired this derived action; this supporting theorem adds no live obligation or status-count credit.'
assert node['evidence'].count(old_tail)==1;node['evidence']=node['evidence'].replace(old_tail,new_tail)
rows=new[paths[0]]['nodes'];positions=[i for i,n in enumerate(rows) if n['id']==ACTION];assert len(positions)==1
pos=positions[0];original_node=copy.deepcopy(rows[pos]);assert canonical_node(original_node)=='4cbf908a3f6bd51bdb64d9fde5d63e3526d3ed51d943632d011cebca429b798a'
for k in set(original_node)|set(node):
 if k not in {'status','files','evidence','conditionalOn'}:assert original_node.get(k)==node.get(k),k
assert node['needs']==a['mathematics']['original_prerequisite_edges']==original_node['needs']
assert node['conditionalOn']==a['mathematics']['conditional_on']
rows[pos]=copy.deepcopy(node)
contract=copy.deepcopy(t['proposal']['activeContract']['replacement']);contract['nodeSha256']=canonical_node(node)
assert len(contract['sourceChecks'])==27
contract['sourceChecks'][-1]['materialHypotheses']='Actual accepted fresh producer 48491437790/1 checked all eight implementation origins, all125 originating declarations including49 private declarations and generated declarations, all26 required public heads and all13 expanded contract definition bodies. Every originating declaration was recursively restricted to propext, Classical.choice and Quot.sound. The compiled contracts and original artifacts were independently reviewed. Supplementary fresh9 run48531300053 independently reproduced all173 accepted audit records exactly. This is supporting-source evidence for a preserved-only catalogue record; no live action or status promotion is added.'
packet=copy.deepcopy(t['proposal']['newEvidencePacket']['template']);planpath='runs/1796887517068855193/plan.json'
packet.update({'status':'accepted-conditional-supporting-library','current':True,'acceptance':a['disposition'],
 'producerRun':a['producer']['run_id'],'producerAttempt':a['producer']['attempt'],'producerCheckout':a['producer']['actual_checkout_and_workflow'],'producerWorkflow':a['producer']['actual_checkout_and_workflow'],
 'producerPlan':dict(path=planpath,**a['artifact']['original_metadata'][planpath]),'freshRootCount':110,'freshOwnedRoots':9,
 'allOriginDeclarations':125,'privateDeclarations':49,'exportedDeclarations':76,'observedRequiredPublicHeads':26,'observedContractDefinitions':13,'observedImplementationOrigins':8,'distinctAxioms':a['compiled_review']['recursive_axioms'],
 'verification':{'originalProducer':a['producer'],'compiledReview':a['compiled_review'],
  'originalArtifact':{'id':a['artifact']['id'],'bytes':a['artifact']['bytes'],'sha256':a['artifact']['sha256'],'originalAudit':a['artifact']['original_audit']},
  'completeOriginalAcceptanceGitBlob':'b7a45d733682a28eb60cac797d97cdfc93c32b55','originalArchiveReconciliationGitBlob':'160160d63bea3764d878c48894ac16049638cc98'},
 'reviews':{'compiledContractsGitBlob':'b8f820be239414a9a91db54fac871b9a0d25e773','originalArchiveAndReceiptReconciliationGitBlob':'160160d63bea3764d878c48894ac16049638cc98','supplementaryFreshNineRootReviewGitBlob':'01fe02c80fe5a76a3c00157d33467d4088ab083f'},
 'acceptanceInput':{'path':apath,'gitBlob':'b7a45d733682a28eb60cac797d97cdfc93c32b55','bytes':len(araw),'sha256':sha(araw)},
 'sourceLibraries':a['source_libraries'],'remainingInputs':a['mathematics']['remaining'],
 'preservedContractReview':contract,
 'supportOnly':{'catalogueAction':ACTION,'liveActionAdded':False,'liveStatusPromotion':False,'activeObligationReductionCredit':0,'activeSupport':[],
  'pruningDecision':{'path':decision_path,'gitBlob':blob(decision_bytes),'action':'preserve-only','reason':decisions['nodes'][ACTION]['reason']},
  'explanation':'PR263 derives this continuity from the same retained prerequisite contracts and retires its separate live obligation. The accepted Lean theorem supplies that supporting deduction. The historical pruning snapshots, current live graph, all active contracts, peer metadata and geometry remain unchanged.'},
 'currentIntegration':{'sourceMerge':'f37fedbbbe9adba7ea94f8600dd733dfc5bef659','sourceEquivalenceGitBlob':'994fe16b2287f5e92b5730563a7ec724d6c07821','sourceEquivalenceReviewGitBlob':'0948bc009e81c5451526480555fc1d74be70eb92','postMergeRecordGitBlob':'57d1badfad50c6f775f2e638fc56410f9e71f0f2',
  'supplementaryFreshRun':48531300053,'supplementaryJob':149099106083,'actualCheckout':'93aa35ad3e7f1962c1c3347ddd8d82acb1ce2d70','actualComparisonBase':'21ca3137619885117cfc1190e93abbbeec0471dd','freshOwnedRoots':9,'originalSourceHashesUnchanged':True,'acceptedAuditRowsExactlyReproduced':173,
  'independentReviewGitBlob':'01fe02c80fe5a76a3c00157d33467d4088ab083f','reducedPlanAndCommandsGitBlob':'171f955d4c1fd7ca0edcdf51ea3d3105969cc0c2','providerSummaryGitBlob':'cfaee91525290f7e9f08bd49100ce93eaa1cae82','boundary':'Supplementary source integration evidence; the complete original110-root proof, contract review and original artifact acceptance remain the basis. No new archive/facet verification is claimed here.'}})
for rec in packet['records']:
 b=(ROOT/rec['path']).read_bytes();assert sha(b)==rec['sourceSha256'] and blob(b)==rec['gitBlob'],rec['path']
 rec['activeSupport']=[];rec['preservedSupport']=[ACTION]
 rec['role']='Accepted same-family native-continuity supporting library for the preserved-only catalogue record. Exact original source and all compiled contracts were checked; this citation adds no live obligation or status-count credit.'
assert KEY not in new[paths[1]] and KEY not in new[paths[0]].get('sourceEvidence',{})
new[paths[0]].setdefault('sourceEvidence',{})[KEY]=copy.deepcopy(packet);new[paths[1]][KEY]=copy.deepcopy(packet)
source_additions=t['proposal']['sourceSha256Additions']['values'];assert len(source_additions)==9
for p,h in source_additions.items():
 assert p not in old[paths[1]]['sourceSha256'] and sha((ROOT/p).read_bytes())==h
 new[paths[1]]['sourceSha256'][p]=h
# No other current or historical record is rewritten.
assert len(rows)==len(old[paths[0]]['nodes'])
for i,n in enumerate(old[paths[0]]['nodes']):
 if i!=pos:assert new[paths[0]]['nodes'][i]==n
for k,v in old[paths[0]].items():
 if k not in {'nodes','sourceEvidence'}:assert new[paths[0]][k]==v
for k,v in old[paths[0]].get('sourceEvidence',{}).items():assert new[paths[0]]['sourceEvidence'][k]==v
for k,v in old[paths[1]].items():
 if k!='sourceSha256':assert new[paths[1]][k]==v,k
assert new[paths[1]]['activeContracts']==old[paths[1]]['activeContracts']
assert new[paths[1]]['statusCounts']==old[paths[1]]['statusCounts']
assert all(new[paths[1]]['sourceSha256'][p]==h for p,h in old[paths[1]]['sourceSha256'].items())
outputs={};numbers={}
for p in paths:
 before=number_tokens(old[p]);after=number_tokens(new[p]);assert all(after.get(k)==v for k,v in before.items()),p
 b=(dump(new[p])+'\n').encode();assert read(b)==new[p];json.loads(b)
 outputs[p]=b;numbers[p]={'originalNumericTokens':len(before),'preservedOriginalNumericTokens':len(before),'changedOriginalNumericTokens':0}
protected=['blueprint/milestones.json','blueprint/atomic/decisions.json','blueprint/frozen.json','blueprint/frozen.lock.json','blueprint/frozen_layout.json','blueprint/layout_areas.json','blueprint/template.html','blueprint/build.py','blueprint/math-references.json']
protected_hashes={}
for p in protected:
 b=(ROOT/p).read_bytes();assert b==old_bytes(p),p;protected_hashes[p]={'sha256':sha(b),'gitBlob':blob(b)}
history='blueprint/atomic/history/v2-obligation-reduction-abd9-reconciled-before.json';historical=old_bytes(history)
protected_hashes[history]={'sha256':sha(historical),'gitBlob':blob(historical)}
for p,b in outputs.items():(ROOT/p).write_bytes(b)
counts=dict(collections.Counter(n['status'] for n in milestones['nodes']))
report={'schema':'jain-440d-native-preserved-support-preparation/v1','base':BASE,'action':ACTION,
 'classification':'preserved-only supporting theorem; no live action restored','acceptanceGitBlob':'b7a45d733682a28eb60cac797d97cdfc93c32b55',
 'changedCatalogueNodeFields':['status','files','evidence','conditionalOn'],'originalActionSha256':canonical_node(original_node),'updatedPreservedActionSha256':canonical_node(node),
 'activeNodesBeforeAndAfter':len(live),'activeArrowsBeforeAndAfter':sum(len(n['needs']) for n in live.values()),'actualActiveStatusCountsBeforeAndAfter':counts,'preservedReceiptStatusCounts':old[paths[1]]['statusCounts'],
 'baselineSummaryNote':'The existing receipt top-level statusCounts still describes the PR263 snapshot; PR264 changed the live generic compact-path status. Both baseline representations are preserved, and this supporting-only update changes neither.',
 'activeObligationReductionCredit':0,'allLiveNodesAndActiveContractsUnchanged':True,'allOtherCatalogueRecordsUnchanged':len(rows)-1,'allHistoricalPruningSnapshotsUnchanged':True,'sourceHashAdditions':source_additions,'sourceChecks':27,
 'numericTokenPreservation':numbers,'protectedFileHashes':protected_hashes,
 'authoritativeInputs':[{'path':p,'beforeBytes':len(raw[p]),'beforeSha256':sha(raw[p]),'beforeGitBlob':blob(raw[p]),'bytes':len(outputs[p]),'sha256':sha(outputs[p]),'gitBlob':blob(outputs[p])} for p in paths],
 'builderExecution':'pending','repositoryPublication':'none; isolated preparation only'}
(W/'preparation-report.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'prepared':paths,'catalogueNodeSha256':report['updatedPreservedActionSha256'],'activeCountsUnchanged':counts,'activeNodes':len(live),'activeArrows':report['activeArrowsBeforeAndAfter'],'activeReductionCredit':0,'numericTokenPreservation':numbers}))
