#!/usr/bin/env python3
"""Independent immutable-baseline check of two tagged-boundary weight retirements.

No author migration or verifier is imported. This checks the proposed prerequisite
projection and newly unused proved leaves; it does not compile Lean or establish
new kernel acceptance. Only this referee's output directory is written.
"""
import collections,copy,hashlib,json,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[5];HERE=Path(__file__).resolve().parent
BASE='58abe02da7f225570adffc57046f083269e20a33'
raw=subprocess.check_output(['git','show',BASE+':blueprint/milestones.json'],cwd=ROOT)
D=json.loads(raw);A={n['id']:n for n in D['nodes']};N=copy.deepcopy(A)
removedOpen={'pair-square--boundary-weight-identity','pair-square--disc-boundary-weight'}
removedProved={'capped-weights--finite-profile-weights','strip-gluing--stage-class-addition',
 'strip-gluing--stage-finite-energy','strip-gluing--stage-physical-equation',
 'strip-gluing--stage-smooth-recovery','strip-gluing--trine-class-addition',
 'strip-gluing--trine-native-weight-product','class-stabilization--critical-native-weight'}
removed=removedOpen|removedProved
assert all(A[k]['status']=='open' for k in removedOpen)
assert all(A[k]['status']=='proved' for k in removedProved)
consumers={k for k,n in A.items() if set(n['needs'])&removedOpen}
assert consumers=={'pair-square--curved-identity','pair-square--local-height-curvature'}
for k in N:N[k]['needs']=[x for x in N[k]['needs'] if x not in removed]
for k in removed:del N[k]
def ancestry(M):
 memo={};active=set()
 def f(k):
  assert k in M and k not in active,('cycle/dangling',k)
  if k in memo:return memo[k]
  active.add(k);out=set(M[k]['needs'])
  for x in M[k]['needs']:out.update(f(x))
  active.remove(k);memo[k]=out;return out
 for k in M:f(k)
 return memo
old,new=ancestry(A),ancestry(N)
assert new[D['meta']['proofRoot']]|{D['meta']['proofRoot']}==N.keys()
assert all(old[k]-removed<=new[k] for k in N)
counts=dict(collections.Counter(n['status'] for n in N.values()))
assert counts=={'proved':610,'open':132,'conditional':9}
assert len(N)==751 and sum(len(n['needs']) for n in N.values())==2008
assert all(N[k]['status']==A[k]['status'] for k in N)
assert all('strip-gluing' in N[k]['needs'] for k in consumers)
# Preserve the actual geometric gates, coherent witnesses and physical class inputs.
required=['strip-gluing','collar-coverage--disc-class-addition',
 'strip-gluing--stage-coherent-class-addition','strip-gluing--trine-coherent-class-addition',
 'strip-gluing--stage-coherent-smooth-recovery','strip-gluing--stage-coherent-physical-equation',
 'strip-gluing--stage-coherent-finite-energy','strip-gluing--trine-coherent-smooth-recovery',
 'strip-gluing--trine-coherent-finite-energy','class-stabilization--critical-source-class']
assert all(k in N and N[k]==A[k] for k in required)
paths=[
 'JainFirst/Unconditional/BrokenEndAcceptance/Stage.lean',
 'JainFirst/Unconditional/BrokenEndAcceptance/Trine.lean',
 'JainFirst/Unconditional/BrokenEndAcceptance/Audit.lean',
 'JainFirst/Unconditional/NativeRetainedUnaryGeometry/Stage.lean',
 'JainFirst/Unconditional/NativeRetainedUnaryGeometry/Trine.lean',
 'JainFirst/Unconditional/NativeClassFibreBrokenAcceptance/PositiveFaceMultiplicityCore.lean',
 'JainFirst/Pairwise/NativeCoefficientAssembly.lean','JainFirst/Pairwise/NativeCoefficientStrips.lean',
 'JainFirst/Pairwise/NativeGraphStrips.lean','JainFirst/Pairwise/NativeGraphBackground.lean',
 'JainFirst/Pairwise/NativeGraphModuli.lean','JainFirst/Pairwise/TrineLowEnergyWeights.lean',
 'JainFirst/Pairwise/TrineHeightGluingClassNative.lean',
 'JainFirst/Pairwise/TrineHeightCriticalWeight.lean','JainFirst/Pairwise/TrineHeightCriticalClassAudit.lean',
 'JainFirst/Pairwise/GraphVertexRoundWeights.lean','JainFirst/Pairwise/GraphVertexRoundDiscPotential.lean',
 'JainFirst/Pairwise/GraphStageDiscDegrees.lean','JainFirst/Pairwise/GraphStageRoundPotential.lean',
 'JainFirst/Unconditional/DiscFaceBuildings/Face.lean','JainFirst/Unconditional/DiscFaceBuildings/Main.lean',
 'JainFirst/Unconditional/DiscFaceBuildings/Audit.lean','JainFirst/NativeInterface/V2/Boundary.lean',
 'JainFirst/Native/BlockC2ClassNaturality.lean','JainFirst/Floer/SignedSquareClassCore.lean',
 'JainFirst/Pairwise/NativeHeightTrineBoundaryPotentials.lean',
 'JainFirst/Pairwise/NativeHeightTrineAudit.lean','JainFirst/Pairwise/NativeHeightTorusCounts.lean',
 'JainFirst/Pairwise/NativeHeightTorusAudit.lean','JainFirst/PSSClassCounts.lean']
audit=json.loads(subprocess.check_output(['git','show',BASE+':blueprint/evidence/complete-source-audit.json'],cwd=ROOT))
tree=subprocess.check_output(['git','ls-tree','-r',BASE,'--',*paths],cwd=ROOT,text=True)
blobs={line.split('\t',1)[1]:line.split('\t',1)[0].split()[2] for line in tree.splitlines()}
sourceBindings={}
for f in paths:
 b=(ROOT/f).read_bytes();sha=hashlib.sha256(b).hexdigest();blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
 assert blob==blobs[f],('source drift',f)
 pin=audit['sourceSha256'].get(f)
 assert pin is None or pin==sha,('existing source pin mismatch',f)
 sourceBindings[f]={'sha256':sha,'gitBlob':blob,'matchesImmutableBaseline':True,
  'existingGlobalSourcePin':pin,'matchesExistingGlobalPin':None if pin is None else True,
  'newAcceptanceClaimed':False}
reports={}
for f in ['disc-boundary-weights/report.md','disc-boundary-weights/source-bindings-and-ledger.json',
 'broken-boundary-weights/report.md','broken-boundary-weights/scope-and-ledger.json']:
 p=HERE.parent/f;reports[f]=hashlib.sha256(p.read_bytes()).hexdigest()
assert reports['disc-boundary-weights/source-bindings-and-ledger.json']=='6174dd73f854996c6478365129efb578607b735c2af634fcd0d8250814185761'
authorities={}
for f in ['blueprint/evidence/native-height-trine.json','blueprint/evidence/native-height-torus.json']:
 p=ROOT/f;q=json.loads(p.read_text());assert q['result']=='PASS'
 assert not q['verification']['additional_axioms_or_sorry']
 assert all(hashlib.sha256((ROOT/k).read_bytes()).hexdigest()==v for k,v in q['sources_sha256'].items())
 authorities[f]={'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
  'result':q['result'],'allOwnedSourcesMatch':True,'verification':q['verification'],
  'reviewer':q['independent_review']['reviewer']}
consumerRecords={k:copy.deepcopy(N[k]) for k in sorted(consumers)}
for k,n in consumerRecords.items():
 n['evidence']+=' On each original fixed-class fibre, apply the existing original character to the unchanged class-preserving tagged boundary equivalence from strip-gluing. The positive tag has the signed sum of its exact ordered component classes; the disc tag has stationary principal class zero plus its same full disc insertion. Existing character additivity and exact physical boundary-brane evaluation give the coefficient identities. No new boundary classification, replacement correction, coefficient gauge or multiplicity quotient is supplied; both actual curvature constructions remain Open.'
out={'verdict':'ESTABLISHED structural retirement in unchanged tagged class-fibre route',
 'baseline':BASE,'baselineMilestonesSha256':hashlib.sha256(raw).hexdigest(),
 'removedOpen':sorted(removedOpen),'removedProvedOnly':sorted(removedProved),
 'before':dict(collections.Counter(n['status'] for n in A.values())),
 'after':counts,'nodesAfter':len(N),'edgesBefore':sum(len(n['needs']) for n in A.values()),
 'edgesAfter':sum(len(n['needs']) for n in N.values()),'newActions':[],'survivingStatusChanges':[],
 'changedSurvivingNodeIds':sorted(k for k in N if N[k]!=A[k]),
 'candidateConsumerNeeds':{k:N[k]['needs'] for k in sorted(consumers)},
 'allPriorSurvivingAncestorsPreserved':True,'exactTargetClosure':True,'acyclic':True,
 'unchangedRequiredGeometricInputs':required,'unchangedStripGluing':A['strip-gluing'],
 'oldRecords':{k:A[k] for k in sorted(removed)},
 'sourceBindings':sourceBindings,'authorReportBindings':reports,
 'acceptedFullClassPotentialAuthorities':authorities,'proposedConsumerRecords':consumerRecords,
 'noLeanCompilationOrNewAcceptanceClaimed':True,
 'unqualifiedPositiveWeightHeadUsed':False,
 'typedBridgeRule':'Existing signedSquareClass_map / polygonClass_map_disc and original character evaluation; no new geometry, Fin3-to-DartE map or independent correction selection.'}
(HERE/'verification.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:out[k] for k in ['verdict','before','after','nodesAfter','edgesBefore','edgesAfter','removedOpen','removedProvedOnly','candidateConsumerNeeds','allPriorSurvivingAncestorsPreserved','exactTargetClosure','acyclic']},indent=2))
