#!/usr/bin/env python3
"""Remove reviewed mathematical corollaries while preserving frozen geometry."""
import argparse, copy, hashlib, importlib.util, json, re, subprocess
from collections import Counter
from pathlib import Path
BASE='b8a70fa9593ce6608692b0c32701b776537c02a9'
PACKET='blueprint/evidence/native-proof-simplification-20261210'
HISTORY='blueprint/atomic/history/native-proof-simplification-20261210-before.json'
REMOVALS={
 'collar-coverage--disc-nonstationarity':'The same class-addition threshold gives energy 2*pi and hence original native nonstationarity pointwise.',
 'continuation-analysis--parameter-index':'The same native section has the already proved state-plus-real-neck index formula. Its actual H Fredholm and Maslov attachments remain Open.',
 'continuation-homotopies--end-breaking-recovered-index':'The pointwise chain-index identity and class addition give 1+(-1)=0 for the same recovery; finite tagged carriers give the common threshold.',
 'continuation-homotopies--parameter-gluing':'The tagged identity/composition collar assertion is case elimination on its existing collar and coverage children.',
 'pair-square':'Substitute the existing same-family potential cancellation into the retained native curved identity.',
 'pair-square--local-height-zero':'Substitute the existing same-datum compatible native potentials into the retained local curved identity.',
 'vertex-model':'Instantiate the existing same-datum finite-count cancellation at the original compatible field involution; vertex-zero and its same-matrix square premise remain explicit.',
 'joint--base-zero':'Apply the existing native product-count vanishing theorem to the same retained local counts and read back the unchanged canonical datum, exponents and finite sums.',
}
SPECS={
 'collar-coverage--disc-nonstationarity':[
 ('JainFirst/Unconditional/ContinuationCentralEquationPassage/ChargedEndpointExtraction.lean','native_tail_nonstationary_of_energy_pos','The literal original strip has positive energy 2*pi at the unchanged class-addition threshold.'),
 ('JainFirst/Pairwise/MixedStageSelectedEnergyDegree.lean','mixedStage_energy_sub_eq_two_pi_mul_graphDegree','Same-ended original ordinary strips, including the empty stage, compared to the stationary strip.'),
 ('JainFirst/Pairwise/NativeSelectedStageEnergyDegree.lean','nativeSelectedStage_closedMaslov_eq_two_sum_graphDegree','The same original class difference and graph degree sum.'),
 ('JainFirst/Unconditional/DiscFaceIndex/ClassIndexTwo.lean','mixedStageClosedDeterminantMaslov_lowerFace','The supplied lower face class, with unchanged recovered strip.'),
 ('JainFirst/Unconditional/DiscFaceIndex/ClassIndexTwo.lean','mixedStageClosedDeterminantMaslov_upperFace','The supplied upper face class, with unchanged recovered strip.'),
 ('JainFirst/Unconditional/DiscFaceIndex/SmoothingTrineIndex.lean','trineSameEnd_classArea_eq_energy','Original local-S datum, positive first height below pi and same full endpoints.'),
 ('JainFirst/Unconditional/DiscFaceIndex/SmoothingTrineIndex.lean','trineFace_classArea','Same selected trine face class has area 2*pi.')],
 'continuation-analysis--parameter-index':[
 ('JainFirst/Pairwise/NativeRelativeContinuationSectionCompact.lean','compact_geometricDerivative_index','Same compact native section and actual state Fredholm block; original Hilbert parameter frozen.'),
 ('JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean','moving_geometricDerivative_index','Same translated native section, actual state Fredholm block and original weight; pair of Hilbert parameters frozen.'),
 ('JainFirst/Pairwise/NativeRelativeContinuationSectionCompact.lean','compact_stateDerivative_native','Literal original state operator in the same section and completion.'),
 ('JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean','moving_stateDerivative_native','Literal original moving-boundary state operator in the same frame and completion.')],
 'pair-square':[
 ('JainFirst/Pairwise/GraphOrdinaryDiscPotential.lean','boundaryPotentials_generic_cancel','The same OrdinaryStageFamily and fixed original generic circulation; both actual frozen boundary potentials.')],
 'pair-square--local-height-zero':[
 ('JainFirst/Pairwise/NativeHeightTrineBoundaryPotentials.lean','selectedBoundaryPotentials_inverse_cancel','The supplied F and aL, original native frozen structures and inverse incident circulation units.')],
 'vertex-model':[
 ('JainFirst/Pairwise/NativeHeightFiniteVertex.lean','nativeHeightFiniteMatrix_eq_zero','The supplied retained height datum, exact same-matrix hSquare, whole finite carriers, actual symmetries/parity and compatible involution.'),
 ('JainFirst/Pairwise/NativeHeightFiniteVertex.lean','nativeHeightFinite_count_eq_zero','Every original complete endpoint fibre and its unchanged native weights.'),
 ('JainFirst/Pairwise/GenericGraphCirculation.lean','exists_vertex_involution','Same original generic coefficient field and incident units; inverse covariance follows by preservation of inverse.')],
 'joint--base-zero':[
 ('JainFirst/Pairwise/GraphNativeFiniteCount.lean','nativeBaseCounts_matrixOver_zero','Actual product base datum with the retained Hamiltonian/J readbacks and zero whole local native sums.'),
 ('JainFirst/Pairwise/NativeGraphModuli.lean','canonicalStageCounts_exponent','Original datum and exponent of the same entire isolated native fibre.'),
 ('JainFirst/Pairwise/NativeGraphModuli.lean','canonicalStageCounts_matrix','Original complete finite weighted sum, independent of Fintype enumeration.')]
}
WORDS={
 'collar-coverage--disc-nonstationarity':'the nonstationarity deduced at the disc-class-addition threshold',
 'continuation-analysis--parameter-index':'the same-section state-plus-neck index formula',
 'continuation-homotopies--end-breaking-recovered-index':'the recovered state-index-zero consequence of class addition and the chain-index identity',
 'continuation-homotopies--parameter-gluing':'the retained identity and composition collars with composition coverage',
 'pair-square':'the stage curved identity with same-family potential cancellation',
 'pair-square--local-height-zero':'the local curved identity with compatible potential cancellation',
 'vertex-model':'the same-datum finite native cancellation',
 'joint--base-zero':'the native product-count vanishing deduction',
}
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);a=ap.parse_args();r=a.repo.resolve();b=r/'blueprint';out=r/PACKET
 spec=importlib.util.spec_from_file_location('preserved_helpers',b/'evidence/open-obligation-reduction-20261210/checkers/reconstruct.py');h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=r,text=True).strip()==BASE
 read=h.read;dump=h.dump;sha=h.sha;unique=h.unique
 old=read(b/'milestones.json');data=copy.deepcopy(old);A={n['id']:n for n in old['nodes']}
 assert Counter(n['status'] for n in A.values())=={'proved':615,'open':155,'conditional':9}
 assert all(A[k]['status']=='open' for k in REMOVALS)
 replacements={k:A[k]['needs'][:] for k in REMOVALS}
 replacements['continuation-analysis--parameter-index']=['continuation-analysis--parameter-fredholm','cylindrical-comparison--actual-index-attachment']
 replacements['continuation-homotopies--end-breaking-recovered-index']+=['continuation-homotopies--parameter-chain-index-identity','capped-weights--continuation-parameter-class-addition','continuation-homotopies--homotopy-count-finiteness','end-blocks']
 def expand(k):return unique([x for d in replacements[k] for x in expand(d)]) if k in REMOVALS else [k]
 data['nodes']=[n for n in data['nodes'] if n['id'] not in REMOVALS];N={n['id']:n for n in data['nodes']}
 for k,targets in list(data['meta'].get('aliases',{}).items()):
  xs=unique([x for d in targets for x in expand(d)])
  if xs:data['meta']['aliases'][k]=xs
  else:del data['meta']['aliases'][k]
 affected={}
 for k,n in N.items():
  affected[k]=[d for d in A[k]['needs'] if d in REMOVALS]
  n['needs']=unique([x for d in n['needs'] for x in expand(d)])
  for field in ['statement','assumptions','evidence']:
   if field in n:
    for key,value in WORDS.items():n[field]=re.sub(r'(?<![\w-])'+re.escape(key)+r'(?![\w-])',lambda _:value,n[field])
  if n!=A[k]:
   n['evidence']+=' Direct corollary substitutions retain the same witnesses and all unfinished native producers; see '+PACKET+'/mathematics.md.'
   n['files']=unique(n['files']+[f for d in affected[k] for f,_,_ in SPECS.get(d,[])])
 disc=N['collar-coverage--disc-injectivity'];disc['statement']=disc['statement'].replace('threshold of C and of the nonstationarity deduced at the disc-class-addition threshold','threshold of C and of collar-coverage--disc-class-addition')
 disc['assumptions']+=' Form the original nonstationary subtype by the pointwise energy 2*pi consequence of that same class identity and native_tail_nonstationary_of_energy_pos; this introduces no smaller common scale.'
 vertex=N['vertex-zero'];vertex['conditionalOn']=[{'node':'pair-square--local-height-curvature','hypothesis':'The curved square identity for this exact selected native matrix; the existing same-datum inverse-incident-circulation potential cancellation then supplies its unchanged hSquare premise.'}]
 vertex['assumptions']='Retain the actual symmetric prescribed-height datum, complete finite carriers, characteristic-two field and incident coefficient covariance. Obtain hSquare for exactly this matrix by substituting the existing same-datum compatible boundary-potential cancellation into pair-square--local-height-curvature. The geometric curved identity remains Open; the hSquare premise is retained in Lean.'
 vertex['evidence']+=' The action remains Conditional on that exact local geometric curved identity; no algebraic implication supplies the missing boundary geometry.'
 # Remove only direct arrows already supplied by another retained input. Preserve explicit conditional arrows.
 memo={}
 def ancestors(k,trail=()):
  assert k not in trail,('cycle',trail,k)
  if k not in memo:memo[k]=set(N[k]['needs'])|set().union(*(ancestors(d,trail+(k,)) for d in N[k]['needs'])) if N[k]['needs'] else set()
  return memo[k]
 for k,n in N.items():
  if n['needs']!=A[k]['needs']:
   memo.clear();mandatory={x['node'] for x in n.get('conditionalOn',[])};ds=n['needs'];n['needs']=[d for d in ds if d in mandatory or not any(d in ancestors(e) for e in ds if e!=d)]
 memo.clear();reachable=ancestors(data['meta']['proofRoot'])|{data['meta']['proofRoot']};assert reachable==N.keys(),('orphan',N.keys()-reachable)
 # Every prior surviving prerequisite remains available, even when its direct arrow was deduplicated.
 oldmemo={}
 def oldanc(k):
  if k not in oldmemo:oldmemo[k]=set(A[k]['needs'])|set().union(*(oldanc(d) for d in A[k]['needs'])) if A[k]['needs'] else set()
  return oldmemo[k]
 assert all(oldanc(k)-REMOVALS.keys()<=ancestors(k) for k in N)
 assert Counter(n['status'] for n in N.values())=={'proved':615,'open':147,'conditional':9}
 changed={k for k in N if N[k]!=A[k]}
 cat=read(b/'atomic/catalogue.json');dec=read(b/'atomic/decisions.json');refs=read(b/'math-references.json');audit=read(b/data['meta']['sourceAudit'])
 hist={'baseCommit':BASE,'reason':'Further original-route simplification requested by the owner; eight corollaries/aggregates removed, no new action or status promotion.','originalAliases':old['meta'].get('aliases',{}),'originalNodes':{k:A[k] for k in sorted(changed|REMOVALS.keys())},'originalDecisions':{k:dec['nodes'][k] for k in sorted(changed|REMOVALS.keys())},'originalMathReferences':{k:refs['nodes'][k] for k in sorted(changed|REMOVALS.keys())},'originalSourceReviews':{k:audit['activeContracts'][k] for k in sorted(changed|REMOVALS.keys())},'frozenFileSha256':{f:sha((b/f).read_bytes()) for f in ['frozen.json','frozen.lock.json','frozen_layout.json','layout_areas.json']}}
 dump(r/HISTORY,hist)
 for i,n in enumerate(cat['nodes']):
  if n['id'] in N:cat['nodes'][i]=N[n['id']]
 for k,why in REMOVALS.items():dec['nodes'][k]={'action':'preserve-only','reason':why+' See '+PACKET+'/mathematics.md.'};refs['nodes'].pop(k);audit['activeContracts'].pop(k)
 supports=[]
 for key,p in cat.get('sourceEvidence',{}).items():
  if p.get('current'):
   for rec in p.get('records',[]):
    if REMOVALS.keys()&set(rec.get('activeSupport',[])):
     supports.append({'packet':key,'path':rec['path'],'before':rec['activeSupport'][:]});rec['activeSupport']=[x for x in rec['activeSupport'] if x not in REMOVALS]
 binding=set()
 for k in changed:
  n=N[k];dec['nodes'][k]={'action':'keep','reason':'Required by the unchanged full proof with direct same-witness corollary substitution. See '+PACKET+'/mathematics.md.'}
  checks=copy.deepcopy(hist['originalSourceReviews'][k]['sourceChecks'])
  for d in affected[k]:
   for f,name,hyp in SPECS.get(d,[]):
    t=(r/f).read_text();m=re.search(r'\b(?:theorem|def|abbrev|structure)\s+'+re.escape(name)+r'\b',t);assert m,(f,name)
    row={'path':f,'declaration':name,'line':t.count('\n',0,m.start())+1,'materialHypotheses':hyp}
    if row not in checks:checks.append(row)
  audit['activeContracts'][k]={'nodeSha256':h.digest(n),'reviewBasis':[PACKET+'/mathematics.md',HISTORY,'docs/research/native-proof-simplification-20261210/agents/independent-referee/report.md','docs/research/native-proof-simplification-20261210/agents/algebra-referee/report.md'],'sourceChecks':checks,'previousReview':HISTORY+'#/originalSourceReviews/'+k}
  binding.update(n['files']);binding.update(x['path'] for x in checks)
 for f in binding:audit['sourceSha256'][f]=sha((r/f).read_bytes())
 data['meta']['nativeProofSimplification20261210']={'baseCommit':BASE,'review':PACKET+'/mathematics.md','history':HISTORY,'removedOpen':list(REMOVALS),'newActions':[],'freshCompilationClaimed':False}
 audit['nativeProofSimplification20261210']=data['meta']['nativeProofSimplification20261210']
 audit['activeNodeCount']=len(N);audit['activeEdgeCount']=sum(len(n['needs']) for n in N.values());audit['statusCounts']=dict(Counter(n['status'] for n in N.values()))
 for p,d in [('milestones.json',data),('atomic/catalogue.json',cat),('atomic/decisions.json',dec),('math-references.json',refs),(data['meta']['sourceAudit'],audit)]:dump(b/p,d)
 dump(b/'frozen.json',{'groups':data['meta']['groups'],'nodes':[{k:n[k] for k in ['id','title','group','needs']} for n in N.values()]})
 areas=read(b/'layout_areas.json')
 for a0 in areas['areas']:
  for panel in a0['panels']:panel['nodeIds']=[k for k in panel['nodeIds'] if k not in REMOVALS]
 dump(b/'layout_areas.json',areas)
 layout=read(b/'frozen_layout.json');g=next(x for x in layout['children'] if x['attributes'].get('id')=='graph0');nodes={x['attributes']['id'][5:]:x for x in g['children'] if x['attributes'].get('class')=='node'};oldedges={h.title(x):x for x in g['children'] if x['attributes'].get('class')=='edge'};edges={d+'->'+n['id'] for n in N.values() for d in n['needs']}
 g['children']=[x for x in g['children'] if not(x['attributes'].get('class')=='node' and x['attributes']['id'][5:] in REMOVALS) and not(x['attributes'].get('class')=='edge' and h.title(x) not in edges)]
 for e in sorted(edges-oldedges.keys()):
  u,v=e.split('->');edge=h.new_edge(u,v,nodes);edge['attributes']['id']='edge-native-simplification-'+sha(e.encode())[:16];g['children'].insert(0,edge)
 dump(b/'frozen_layout.json',layout)
 lock=read(b/'frozen.lock.json');lock.update(date='2026-12-10',reason='Owner-requested further mathematical pruning; every surviving node position and old surviving arrow geometry preserved.',nodes=len(N),edges=len(edges))
 for f in ['frozen.json','frozen_layout.json','layout_areas.json']:lock['files'][f]=sha((b/f).read_bytes())
 dump(b/'frozen.lock.json',lock)
 sourceinv=read(r/'blueprint/evidence/relative-continuation-sections/compiler-47873926158/strict-candidate.json');assert all(sha((r/f).read_bytes())==v for f,v in sourceinv['owned_source_sha256'].items())
 dump(out/'source-bindings.json',{'baseCommit':BASE,'sources':{f:sha((r/f).read_bytes()) for f in sorted(binding)},'relativeSectionAuthority':'blueprint/evidence/relative-continuation-sections/compiler-47873926158/strict-candidate.json','relativeSectionOwnedHashesMatch':True,'freshCompilationClaimed':False,'newLeanSources':0})
 ledger={'baseCommit':BASE,'before':dict(Counter(n['status'] for n in A.values())),'after':dict(Counter(n['status'] for n in N.values())),'removedOpen':REMOVALS,'newOpen':[],'promotedOpen':[],'changedSurvivingNodes':sorted(changed),'unchangedSurvivingNodes':len(N)-len(changed),'sourceSupportChanges':supports,'arrows':{'before':len(oldedges),'after':len(edges),'added':sorted(edges-oldedges.keys()),'removed':sorted(oldedges.keys()-edges)},'allOldSurvivingPrerequisitesPreserved':True,'newGeometricAssumptions':[],'layoutPolicy':'No relayout; all surviving node and old surviving edge objects unchanged.'}
 dump(out/'ledger.json',ledger);print(json.dumps({k:ledger[k] for k in ['before','after','unchangedSurvivingNodes','allOldSurvivingPrerequisitesPreserved']},indent=2));print('changed',len(changed),'edges',len(edges))
if __name__=='__main__':main()
