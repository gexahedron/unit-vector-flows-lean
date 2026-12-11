#!/usr/bin/env python3
"""Reconstruct the original-route fourteen-obligation reduction without relayout."""
import argparse
import copy
import hashlib
import json
import math
import re
import subprocess
from collections import Counter
from pathlib import Path

BASE = '66fd24c6e772ed443a11acc99ccca074eee4425a'
PACKET = 'blueprint/evidence/open-obligation-reduction-20261210'
HISTORY = 'blueprint/atomic/history/open-obligation-reduction-20261210-before.json'
SVG = '{http://www.w3.org/2000/svg}'
OPEN_REMOVALS = {
 'collar-coverage--disc-collar-sobolev-realization': 'The count uses the original native collar, not the stronger polygon Sobolev acceptance interface. All estimates constructing that collar remain required.',
 'collar-coverage--sobolev-frame-realizations': 'An extra completed-norm realization is not an input of FaceCollars or the fixed-endpoint classwise boundary count.',
 'face-list--disc-limits': 'Arbitrary FullConverges exhaustion is stronger than designated-face subsequence extraction; it is incompatible with the preserved rerooting counterexample. Designated extraction and uniqueness remain required.',
 'face-list': 'This aggregate classification duplicates the designated compactification construction. Keep the actual broken-face identification, face injectivity and same-witness disc extraction as inputs of that construction.',
 'collar-coverage--collar-coherence': 'On their overlaps, the given homeomorphisms into the same native quotient have transition h_j.symm composed with h_i. FaceCollars constructs the boundary topology directly; no further smooth or norm compatibility is consumed.',
 'ordinary-low-dimensional-compactification--boundary-topology': 'FaceCollars.exists_compactification already returns the half-line atlas, compactness, Hausdorffness, original open dense interior and exact boundary for the same topology.',
 'ordinary-low-dimensional-compactification--boundary-parity': 'PSS.boundaryEven_of_compactification applies directly to the required fixed-endpoint class fibres; no new geometric theorem or all-arity acceptance is needed.',
 'strip-gluing--disc-end-acceptance': 'ClassFibreCollar.ofStrip transports the supplied native open collar with its supplied class to the polygon fibre, preserving radius, strip, native map and passage back exactly.',
 'collar-coverage--disc-total-energy': 'At the same class-addition threshold, the existing ordinary closed-class energy/Maslov identity and local-S class-area identity give energy 2*pi pointwise.',
 'collar-coverage--disc-recovered-index-two': 'The existing class-to-index lemmas give full retained index two pointwise at that same threshold, including the empty stage, with the supplied base charts and local relative law.',
}
PROVED_REMOVALS = {
 'collar-coverage--stage-collar-sobolev-realization': 'This checked source is preserved, but its only active consumer was the unused stronger Sobolev acceptance assembly.',
 'collar-coverage--trine-collar-sobolev-realization': 'This checked source is preserved, but its only active consumer was the unused stronger Sobolev acceptance assembly.',
}
PROMOTIONS = [
 'continuation-analysis--parameter-data',
 'continuation-homotopies--parameter-confinement',
 'cylindrical-continuation-energy--fixed-boundary-collar',
 'cylindrical-continuation-energy--analytic-correction-bound',
]
RELEASED = ['cylindrical-continuation-energy--' + s for s in [
 'endpoint-caps', 'class-identification', 'collared-maslov',
 'equal-end-area-degree', 'endpoint-area-bound']]
REPLACE = {key: [] for key in OPEN_REMOVALS | PROVED_REMOVALS}
REPLACE.update({
 'face-list': ['ordinary-low-dimensional-compactification', 'face-list--breaking-limits', 'face-list--face-building-injectivity'],
 'ordinary-low-dimensional-compactification--boundary-topology': ['ordinary-low-dimensional-compactification'],
 'ordinary-low-dimensional-compactification--boundary-parity': ['ordinary-low-dimensional-compactification'],
 'strip-gluing--disc-end-acceptance': ['collar-coverage--disc-collar', 'ordinary-low-dimensional-compactification--native-geometry', 'ordinary-low-dimensional-compactification--disc-face-buildings', 'collar-coverage--disc-class-addition'],
 'collar-coverage--disc-total-energy': ['collar-coverage--disc-class-addition', 'face-pregluing--disc-corrections'],
 'collar-coverage--disc-recovered-index-two': ['collar-coverage--disc-class-addition', 'local-index-gluing--disc-face-index'],
})

PROOF = r'''# Reconstructed mathematical simplification

This reconstructs the latest, incomplete response in [Simplify Proof Formalization](https://chatgpt.com/c/6b197bfc-7ff4-83eb-8a5f-5ce806b91da8) from the owner's transcript and the repository's existing mathematical sources. The stopped cloud upload was not recovered. This is a new, source-reviewed reconstruction, not a claim of byte identity with that upload. The earlier square-free/retract replacement proposal is not adopted.

## The actual homotopy has two ends

Fix the original datum A, the two selected admissible comparison families and their selected parameters b+ and b-. For the moving comparison, take exactly `translatedData Kplus Kminus bplus bminus T c`. Its parameters are b± + alpha(T)c±, with alpha(T) = eta(T) exp(-T). The compact comparison uses exactly `selectedCompactRelativeData` on the two supplied selected members. These are choices made from the supplied data; no regular member is selected again.

At T=0 the datum is literally `ContinuationData.ofStripData A`, for every relative parameter. At the broken end T tends to infinity, the translated windows converge in the required local jets to the same selected comparisons, because alpha(T) tends to zero. This supplies the two ends of the inverse homotopy. There is no additional finite geometric comparison face. A finite continuation equation is not equated to an algebraic composition of count operators.

The original parameter-data record demanded that additional finite face. Its old record, and every changed contract, are preserved in the history packet. Removing that unused demand is a mathematical contract correction, not a proof of the stronger old assertion. The paper already uses identity at zero neck and the selected comparisons at the broken end; see its section 3.1 and the original source review `native-relative-continuation-contract.md`.

The checked constructors also supply confinement of the same native strips. The checked physical collar acts on the same full product, tracks and chord paths. Finally, translation invariance and the original admissible-family curvature bound give

    integral |curvature(T,c)| <= B0 + B1 ||c||,  T >= 0.

Thus, on any ball chosen before T, one allowance bounds the ordered Hamiltonian end-integral difference minus integrated curvature, at every nonnegative neck. A bound uniform over unbounded c is neither used nor claimed. No compactness of an infinite-dimensional ball or boundedness of the neck is assumed. The regular relative parameter must be selected inside the prechosen ball by the remaining regularity action.

The four formerly Open exact-constructor applications are therefore supplied by the already accepted sources. The five Conditional cap/class/Maslov/area applications had only the same selected-family attachment as blocker. That attachment is now literal, so their existing proofs apply. Parameter sections, Fredholmness, the parameter index, global regularity, compactification and gluing retain their own unfinished actions.

## Count the native boundary without the stronger acceptance bundle

For fixed original endpoints and integral class B, let I_B be the original one-dimensional native quotient and let F_B be the finite tagged carrier of actual broken pairs and marked minimal discs in class B. Tags are retained: equal full-building images never identify distinct counted ends or discard multiplicity.

For every f, retain the same native gluing collar (0,epsilon_f) homeomorphic to an open subset of I_B. Use geometric convergence only to the designated interior points and designated face buildings. The following obligations remain required:

1. interior convergence is convergence in the original quotient;
2. convergence to a designated f is equivalent to eventual membership in every tail of its same collar, for arbitrary native sequences;
3. designated limits are unique;
4. every native interior sequence has a strictly increasing subsequence with a designated limit;
5. the original interior is Lindelof and locally real, and the tagged face carrier is finite.

The existing `FaceCollars.exists_compactification` constructs a topology and half-line atlas on I_B disjoint-union F_B, with compactness, Hausdorffness, open dense original interior, and boundary exactly F_B. Boundary charts are part of its conclusion, not an additional construction. On overlaps of given native charts, transitions are compositions of homeomorphisms; no separate smooth transition or norm assertion is needed.

Now instantiate `JainFirst.PSS.BoundaryCompactification` with precisely these fixed-endpoint class fibres. `boundaryEven_of_compactification` gives even cardinality of F_B, and `classCount_zero_of_boundaryEven` turns that parity into the zero class-refined boundary count. This uses the genuine class fibre; it does not demand the all-arity `BubbleInclusiveGluing` interface. The retained `strip-gluing` action still identifies the actual labelled native ends, with multiplicity and original class, with the counted carrier. The existing positive-face equivalences are reused rather than quotienting the carrier by its building image.

`ClassFibreCollar.ofStrip` transports any supplied native open strip collar with its class identity into the polygon class fibre. Its radius and strip readbacks are literal; `passage` returns the original StripModuli point. Applying it to the supplied disc collar is not a new geometric transport theorem.

The direct boundary-counting route does not consume `NativeEndGluingAcceptance`. That stronger interface explicitly asks for an additional polygon Sobolev realization, and is preserved as an optional library interface. All original weighted estimates needed to construct the native corrections remain prerequisites. Neither the two missing Sobolev conversions nor their two already checked strip-specific support actions are needed in this full-proof route.

The arbitrary-building assertion in old `face-list--disc-limits` is also unnecessary. `DiscLimits/Rerooting.lean` proves that a FullConverges limit can be rerooted to a different full-building quotient point. We do not change FullConverges or claim the disproved arbitrary-building exhaustion/CompactificationFibreAcceptance. We retain all selected-profile extraction, disc/body/node/gauge assembly, full native convergence to designated buildings, designated uniqueness, face injectivity and coverage. The compactification action still owes every hypothesis listed above.

## Disc energy and index use the class threshold already required

Fix the original packet, positive delta, all base product charts Q and their relative evidence, and the local-S pair acceptance and relative-chain law. Suppose the same chosen native recoveries satisfy the class-addition identity below the common epsilon_class already required by `disc-class-addition`. Apply the existing pointwise lemmas to each such recovery; no selector is called and epsilon_class is not decreased.

For every ordinary stage, including the empty stage, `retainedIndex_eq_two_of_lowerClass` and `retainedIndex_eq_two_of_upperClass` give retained full index two for the supplied Q. For local S, `trineFace_nativeIndexTwo_of_class` gives index two for the supplied acceptance and relative law at the original delta. These are statements about the recovered strip, not the derivative at an uncorrected preglue.

For ordinary energy, subtract the stationary strip with the same full chord paths. The original energy/degree identity together with `nativeSelectedStage_closedMaslov_eq_two_sum_graphDegree` gives E(g)-E(stationary) = pi mu(g-stationary). The lower/upper face class lemmas give mu=2, and the stationary energy is zero. Nondegeneracy is supplied by the existing all-stage `stageNondegenerate`. For local S, `trineSameEnd_classArea_eq_energy` and `trineFace_classArea` give E(g)=2*pi directly. Hence these energy and index consequences hold at the same common class threshold, for the same recovery maps and all faces.

These computations remove separate thresholds and separate geometric work. They do not prove the still Open class-addition, native recovery, injectivity, coordinate normalization, gluing coverage or uniform inverse. `disc-recovery-smoothing` also remains: it supplies whole compactified-square closeness used by the same class and jet constructions.

## Accounting and verification boundary

The reconstructed change removes ten Open records and two unused Formalized support records. Four exact applications become Formalized, and five Conditional applications lose their sole unfinished family-attachment premise. No Open record is added and no Lean source is changed.

On the earlier main 14389c1b the resulting counts are 615 Formalized, 158 Open, 6 Conditional, matching the transcript. On current base 66fd24c6 they are 615 Formalized, 155 Open, 9 Conditional. The three intervening peer Open-to-Conditional changes are preserved. The net saving is fourteen Open obligations on either base; removing finished support records is not counted as remaining work saved.

The proof uses the existing checked constructors and pointwise theorems, not a new compiler receipt. The source bindings and original accepted run authorities are recorded separately. No fresh Lean build, cache admission or new axiom audit is claimed by this metadata reconstruction. The original blueprint validator, exact source hashes, target prerequisite closure, statuses, unchanged-node geometry and new edge inventory are checked. The broader formalization goal remains paused apart from this requested reconstruction and merge.
'''

def sha(b): return hashlib.sha256(b).hexdigest()
def dump(p,d):
 p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def read(p): return json.loads(p.read_text())
def digest(n):
 return sha(json.dumps({k:v for k,v in n.items() if k not in {'sources','mathReferences','mathContext','mathReferenceNote'}},ensure_ascii=False,sort_keys=True).encode())
def unique(xs): return list(dict.fromkeys(xs))
def descendants(n):
 yield n
 for c in n.get('children',[]): yield from descendants(c)
def title(g):
 return next((c['text'] for c in g['children'] if c['tag']==SVG+'title'),None)
def shape(g):
 return next(x for x in descendants(g) if x['tag'] in [SVG+'ellipse',SVG+'polygon'])
def centre(g):
 s=shape(g)['attributes']
 if 'cx' in s: return tuple(float(s[k]) for k in ['cx','cy','rx','ry'])
 pts=[tuple(map(float,p.split(','))) for p in s['points'].split()]
 xs,ys=zip(*pts);return ((min(xs)+max(xs))/2,(min(ys)+max(ys))/2,(max(xs)-min(xs))/2,(max(ys)-min(ys))/2)
def item(tag,attr=None,text=None,children=None):
 return dict(tag=SVG+tag,attributes=attr or {},text=text,tail='\n',children=children or [])
def new_edge(a,b,nodes):
 x,y,rx,ry=centre(nodes[a]);u,v,sx,sy=centre(nodes[b])
 dx,dy=u-x,v-y;norm=math.hypot(dx,dy);assert norm
 t=1/math.sqrt((dx/rx)**2+(dy/ry)**2)
 q=1/math.sqrt((dx/sx)**2+(dy/sy)**2)
 start=(x+t*dx,y+t*dy);end=(u-q*dx,v-q*dy)
 nx,ny=dx/norm,dy/norm
 tip=end;stop=(end[0]-5*nx,end[1]-5*ny)
 c1=(start[0]+dx/3,start[1]+dy/3)
 c2=(stop[0]-dx/3,stop[1]-dy/3)
 d='M%.2f,%.2f C%.2f,%.2f %.2f,%.2f %.2f,%.2f'%(*start,*c1,*c2,*stop)
 points='%.2f,%.2f %.2f,%.2f %.2f,%.2f'%(tip[0],tip[1],stop[0]-2*ny,stop[1]+2*nx,stop[0]+2*ny,stop[1]-2*nx)
 return item('g',{'id':'edge-reconstruction-'+sha((a+'->'+b).encode())[:16],'class':'edge'},children=[
  item('title',text=a+'->'+b), item('path',{'fill':'none','stroke':'#999999','stroke-width':'0.7','d':d}),
  item('polygon',{'fill':'#999999','stroke':'#999999','stroke-width':'0.7','points':points})])

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);args=ap.parse_args()
 root=args.repo.resolve();b=root/'blueprint';out=root/PACKET
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip()==BASE
 old=read(b/'milestones.json');data=copy.deepcopy(old);before={n['id']:n for n in old['nodes']}
 removed=OPEN_REMOVALS|PROVED_REMOVALS
 assert all(before[k]['status']=='open' for k in OPEN_REMOVALS)
 assert all(before[k]['status']=='proved' for k in PROVED_REMOVALS)
 assert all(before[k]['status']=='open' for k in PROMOTIONS)
 assert all(before[k]['status']=='conditional' for k in RELEASED)
 data['nodes']=[n for n in data['nodes'] if n['id'] not in removed];N={n['id']:n for n in data['nodes']}
 for alias,targets in list(data['meta'].get('aliases',{}).items()):
  updated=unique([r for k in targets for r in REPLACE.get(k,[k])])
  if updated:data['meta']['aliases'][alias]=updated
  else:del data['meta']['aliases'][alias]
 for n in N.values():
  n['needs']=unique([r for k in n['needs'] for r in REPLACE.get(k,[k])])
  if n.get('witnesses',{}).get('collarRealization') in removed:
   del n['witnesses']['collarRealization']
   if not n['witnesses']:del n['witnesses']
 for key in PROMOTIONS+RELEASED:
  N[key]['status']='proved';N[key].pop('conditionalOn',None)
  N[key]['evidence']='The same supplied constructors and their existing accepted proofs apply after the explicit identity-face contract correction. See '+PACKET+'/mathematical-reconstruction.md and source-bindings.json. The original record and earlier qualification are preserved at '+HISTORY+'. '+(
   'The previous Conditional proof had no other unfinished premise; its original statement and all selected witnesses remain unchanged.' if key in RELEASED else
   'No new source, compiler receipt, regular selection, compactification or gluing acceptance is claimed.')
 family=N[PROMOTIONS[0]]
 family['statement']='Construct the relative inverse homotopy H_{T,c} on every nonnegative neck, with the literal original identity datum at T=0 and the same two selected comparisons at the broken T→∞ end.'
 family['assumptions']=family['assumptions'].replace(
  'Its finite boundary data are exactly the already selected K and the required literal identity data; its infinite-neck composition limits are the matched buildings of those same selected K maps, not a finite continuation datum equated to an algebraic composition operator.',
  'Its finite geometric boundary is the literal identity datum at T=0. Its infinite-neck limits are the ordered broken buildings of the same already selected forward and reverse comparison members. No additional finite comparison-map face is required. The relative perturbation vanishes at zero neck and in the broken limit; the original endpoint data and both selected comparison parameters remain fixed.')
 family['files']=unique(family['files']+[
  'JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean',
  'JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean',
  'JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean',
  'JainFirst/Pairwise/NativeRelativeContinuationMovingJets.lean'])
 analytic=N[PROMOTIONS[3]]
 analytic['statement']='On every prechosen bounded ball of relative perturbations, the ordered Hamiltonian end-integral difference minus integrated curvature of the same retained full-product comparison family has one upper bound at every nonnegative neck.'
 analytic['assumptions']+=' Choose the perturbation radius before the neck and select the eventual relative regular parameter within that ball. The allowance may depend on this radius and the fixed original data, and is uniform over all parameters in the ball, full endpoint paths and nonnegative necks. No bound over unbounded perturbation parameters is asserted.'
 analytic['files']=unique(analytic['files']+[
  'JainFirst/Pairwise/NativeRelativeContinuationCompactCorrectionBound.lean',
  'JainFirst/Pairwise/NativeRelativeContinuationMovingCorrectionBound.lean'])
 regular=N['continuation-analysis--parameter-regularity']
 regular['assumptions']+=' Choose the single retained regular relative parameter c* inside a preassigned open ball of positive radius about zero. Use the same radius for the closed-ball analytic allowance and retain that same c* thereafter. This local choice within an open ball is part of the existing relative genericity obligation, not a new selected family.'
 regular['evidence']+=' The parameter must lie in the preassigned positive-radius ball used by the same-family all-neck curvature bound; the relative regularity action remains Open. See '+PACKET+'/mathematical-reconstruction.md.'
 param=N['collar-coverage--parameter-full-convergence']
 param['assumptions']=param.get('assumptions','').replace('Retain their actual Sobolev/frame realizations', 'Retain the original internal weighted correction sources and frames')
 param['assumptions']+=' Internal source/frame data here are those used to construct the same native correction collars; no extra polygon SobolevRealization or discarded norm-transport acceptance is required.'
 param['evidence']+=' The required comparison is native physical convergence to the designated face and the same collar parameter. The original internal weighted frames remain fixed; the discarded polygon Sobolev acceptance interface is not an input. See '+PACKET+'/mathematical-reconstruction.md.'
 comp=N['ordinary-low-dimensional-compactification']
 comp['needs']=unique(comp['needs']+['face-list--breaking-limits','face-list--face-building-injectivity'])
 comp['statement']='For every required pair and full endpoint/class fibre, construct a compact Hausdorff one-manifold with boundary on the original native one-dimensional quotient disjoint-union its finite tagged broken-strip and minimal-disc faces, extending the original quotient topology and realizing convergence to those designated interior points and face buildings.'
 comp['assumptions']='Use the same original Q, positive weight, native quotient topology, full chord paths, original labelled integral class and chosen corrections. Retain the complete tagged geometric face carrier, including multiplicities. Prove designated subsequence existence for every interior sequence, uniqueness among designated points, interior convergence equivalence, and designated face convergence if and only if eventual membership in every tail of the same chosen collar for arbitrary native sequences. Preserve the same selected profiles, bubbles, gauges, nodes, maps, class and energy. Do not require exhaustion of arbitrary FullConverges building representatives or invoke the disproved CompactificationFibreAcceptance for these face buildings.'
 comp['evidence']='Still Open: the actual all-stage extraction, designated convergence, unique limits and collar-tail identities must be supplied. FaceCollars.exists_compactification in JainFirst/Unconditional/Gluing/CollarAssembly.lean already assembles the topology, compactness, Hausdorffness and boundary charts from exactly those hypotheses, the original Lindelof locally-real interior and finite tagged face carrier. Existing generic topology does not supply the geometric hypotheses. See '+PACKET+'/mathematical-reconstruction.md.'
 comp['files']=unique(comp['files']+['JainFirst/Unconditional/Gluing/CollarAssembly.lean','JainFirst/PSSClassCounts.lean'])
 fit=N['strip-gluing']
 fit['assumptions']='Use the same native geometries, full endpoints, chosen recovered collars and original labelled class. Identify the actual finite tagged ends with the boundary carrier of the retained compactification by a class-preserving equivalence, retaining multiplicities. Native collar transport uses ClassFibreCollar.ofStrip on those exact maps and class identities. No polygon Sobolev realization or arbitrary-building exhaustion is an input.'
 fit['evidence']='Still Open for the actual labelled boundary/count correspondence. The native collar-to-class-fibre transport is the existing ClassFibreCollar.ofStrip with its literal radius, strip, native and passage readbacks; positive-face multiplicities use the existing isolatedOrbitTriplePositiveFaceEquiv. The parent compactification must supply all designated extraction, uniqueness and arbitrary-sequence collar-tail hypotheses. The heavier NativeEndGluingAcceptance and its Sobolev clauses are preserved outside this route. See '+PACKET+'/mathematical-reconstruction.md.'
 fit['files']=unique(fit['files']+['JainFirst/Unconditional/BrokenEndAcceptance/FibreCollar.lean','JainFirst/Unconditional/NativeClassFibreBrokenAcceptance/PositiveFaceMultiplicityCore.lean','JainFirst/PSSClassCounts.lean'])
 for key in ['pair-square--curved-identity','pair-square--local-height-curvature']:
  N[key]['files']=unique(N[key]['files']+['JainFirst/PSSClassCounts.lean'])
  N[key]['evidence']+=' Apply PSS.boundaryEven_of_compactification and classCount_zero_of_boundaryEven to the same required fixed-endpoint/class fibres, using their actual class-preserving tagged-end identification. No all-arity or stronger native Sobolev acceptance is assumed. See '+PACKET+'/mathematical-reconstruction.md.'
 # Record the same-threshold deductions at every retained consumer of those conclusions.
 index_files=['JainFirst/Unconditional/DiscFaceIndex/SmoothingBaseIndex.lean','JainFirst/Unconditional/DiscFaceIndex/SmoothingTrineIndex.lean']
 energy_files=['JainFirst/Pairwise/MixedStageSelectedEnergyDegree.lean','JainFirst/Pairwise/NativeSelectedStageEnergyDegree.lean','JainFirst/Unconditional/DiscFaceIndex/ClassIndexTwo.lean','JainFirst/Unconditional/DiscFaceIndex/SmoothingTrineIndex.lean','JainFirst/Unconditional/OrderedLevels/Nondegenerate.lean','JainFirst/Floer/HamiltonianStationaryStripCore.lean']
 for key,n in N.items():
  idx='collar-coverage--disc-recovered-index-two' in before[key]['needs']
  eng='collar-coverage--disc-total-energy' in before[key]['needs']
  if idx or eng:
   n['files']=unique(n['files']+(index_files if idx else [])+(energy_files if eng else []))
   n['evidence']+=' The discarded separate '+('index and energy' if idx and eng else 'index' if idx else 'energy')+' obligation is a pointwise consequence of the same disc-class-addition identity below its existing common threshold, with the original packet, delta, supplied base charts and relative law retained. No re-selection or additional scale restriction is used. See '+PACKET+'/mathematical-reconstruction.md.'
 # Remove newly redundant direct arrows only at structurally affected targets.
 ancestor_memo={}
 def ancestors(k,trail=()):
  assert k not in trail,('cycle',trail,k)
  if k not in ancestor_memo:
   ancestor_memo[k]=set(N[k]['needs'])|set().union(*(ancestors(d,trail+(k,)) for d in N[k]['needs'])) if N[k]['needs'] else set()
  return ancestor_memo[k]
 for key in N:
  if N[key]['needs']!=before[key]['needs']:
   ancestor_memo.clear()
   needs=N[key]['needs'];N[key]['needs']=[d for d in needs if not any(d in ancestors(other) for other in needs if other!=d)]
 reachable=set()
 def visit(k):
  if k not in reachable:
   reachable.add(k)
   for d in N[k]['needs']:visit(d)
 visit(data['meta']['proofRoot']);assert reachable==set(N),('orphaned',set(N)-reachable)
 assert Counter(n['status'] for n in N.values())=={'proved':615,'open':155,'conditional':9}
 for n in N.values():
  if n['status']=='proved':assert all(N[d]['status']=='proved' for d in n['needs']),n['id']
 changed={k for k in N if N[k]!=before[k]}
 out.mkdir(parents=True,exist_ok=True)
 (out/'mathematical-reconstruction.md').write_text(PROOF)
 # All formerly active records remain byte-value identical in the catalogue if removed.
 catalogue=read(b/'atomic/catalogue.json');decisions=read(b/'atomic/decisions.json');refs=read(b/'math-references.json');audit=read(b/data['meta']['sourceAudit'])
 history={'baseCommit':BASE,'reason':'Owner requested reconstructing and merging the latest fourteen-obligation simplification; no relayout.', 'originalAliases':old['meta'].get('aliases',{}),
  'originalNodes':{k:before[k] for k in sorted(changed|set(removed))},
  'originalDecisions':{k:decisions['nodes'][k] for k in sorted(changed|set(removed))},
  'originalMathReferences':{k:refs['nodes'][k] for k in sorted(changed|set(removed))},
  'originalSourceReviews':{k:audit['activeContracts'][k] for k in sorted(changed|set(removed))},
  'frozenFileSha256':{p:sha((b/p).read_bytes()) for p in ['frozen.json','frozen.lock.json','frozen_layout.json','layout_areas.json']}}
 dump(root/HISTORY,history)
 for i,n in enumerate(catalogue['nodes']):
  if n['id'] in N:catalogue['nodes'][i]=N[n['id']]
 for k,reason in removed.items():decisions['nodes'][k]={'action':'preserve-only','reason':reason+' See '+PACKET+'/mathematical-reconstruction.md.'}
 for k in changed:decisions['nodes'][k]={'action':'keep','reason':'Required by the reconstructed original proof; same selected witnesses and actual native counting route. See '+PACKET+'/mathematical-reconstruction.md.'}
 support_changes=[]
 for key,p in catalogue.get('sourceEvidence',{}).items():
  if p.get('current'):
   for r in p.get('records',[]):
    if set(r.get('activeSupport',[]))&set(removed):
     support_changes.append({'packet':key,'path':r['path'],'before':r['activeSupport'][:]})
     r['activeSupport']=[x for x in r['activeSupport'] if x not in removed]
 for k in removed:refs['nodes'].pop(k);audit['activeContracts'].pop(k)
 binding_sources=set()
 specs={
  PROMOTIONS[0]: [
   ('JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean','selectedCompactRelativeData_identity','Literal original identity at T=0 for every supplied relative parameter; selected compact comparisons unchanged.'),
   ('JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean','selectedCompactRelativeData_forward_window','The same supplied selected forward member on its translated window.'),
   ('JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean','selectedCompactRelativeData_reverse_window','The same supplied selected reverse member on its translated window.'),
   ('JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean','translatedData_zero','Literal original identity datum at zero neck, with the supplied Kplus/Kminus and bplus/bminus.'),
   ('JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean','translatedData_left_limit','At each fixed relative parameter the original selected left member is retained in the broken limit; no extra finite member face.'),
   ('JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean','translatedData_right_limit','At each fixed relative parameter the original selected right member is retained in the broken limit; no extra finite member face.')],
  PROMOTIONS[1]: [('JainFirst/Pairwise/NativeRelativeContinuationMovingRelativeGeometry.lean','translatedData_uniform_confinement','Same retained moving family at every nonnegative neck and every relative parameter; original enlarged target window.')],
  PROMOTIONS[3]: [
   ('JainFirst/Pairwise/NativeRelativeContinuationCompactCorrectionBound.lean','selectedCompactRelativeData_exists_uniform_correction_bound','Same selected compact family; radius fixed before arbitrary nonnegative neck, parameter in its ball and native strip.'),
   ('JainFirst/Pairwise/NativeRelativeContinuationMovingCorrectionBound.lean','exists_selected_translatedData_analytic_correction_bound_on_ball','Same selected moving family and full endpoints; uniform over all nonnegative necks on each prechosen bounded ball, not all unbounded parameters.')],
  'ordinary-low-dimensional-compactification': [('JainFirst/Unconditional/Gluing/CollarAssembly.lean','exists_compactification','Finite tagged faces; Lindelof locally-real original interior; designated interior/tail identities, unique limits and subsequence existence are still required, not established here.')],
  'strip-gluing': [
   ('JainFirst/Unconditional/BrokenEndAcceptance/FibreCollar.lean','ClassFibreCollar.ofStrip','Supplied same nonstationary native strips, their original open embedding and integral class; no new extraction, convergence, Sobolev realization or choice.'),
   ('JainFirst/Unconditional/BrokenEndAcceptance/FibreCollar.lean','passage','The transported polygon collar returns exactly the same original StripModuli point.'),
   ('JainFirst/Unconditional/NativeClassFibreBrokenAcceptance/PositiveFaceMultiplicityCore.lean','isolatedOrbitTriplePositiveFaceEquiv','Retain the tagged complete isolated-orbit triples and their original positive faces, including multiplicity.')]
 }
 parity=[('JainFirst/PSSClassCounts.lean','boundaryEven_of_compactification','The fixed original endpoint/class fibres have a genuine compact Hausdorff half-line manifold with boundary exactly their tagged ends.'),('JainFirst/PSSClassCounts.lean','classCount_zero_of_boundaryEven','Finite tagged end carrier and its classwise even boundary; no all-arity compactification or Sobolev acceptance.')]
 idxchecks=[('JainFirst/Unconditional/DiscFaceIndex/SmoothingBaseIndex.lean','retainedIndex_eq_two_of_lowerClass','Same original ordinary data, delta, supplied Q and relative evidence, lower disc class; all stages including empty.'),('JainFirst/Unconditional/DiscFaceIndex/SmoothingBaseIndex.lean','retainedIndex_eq_two_of_upperClass','Same original ordinary data, delta, supplied Q and relative evidence, upper disc class; all stages including empty.'),('JainFirst/Unconditional/DiscFaceIndex/SmoothingTrineIndex.lean','trineFace_nativeIndexTwo_of_class','Same local-S datum, acceptance and relative-chain law at the original delta, supplied face and recovered strip class.')]
 engchecks=[('JainFirst/Pairwise/MixedStageSelectedEnergyDegree.lean','mixedStage_energy_sub_eq_two_pi_mul_graphDegree','Two supplied same-ended strips of the same original nondegenerate datum, including empty stage; no extraction hypothesis.'),('JainFirst/Pairwise/NativeSelectedStageEnergyDegree.lean','nativeSelectedStage_closedMaslov_eq_two_sum_graphDegree','Same closed native class difference and original graph degrees.'),('JainFirst/Unconditional/DiscFaceIndex/ClassIndexTwo.lean','mixedStageClosedDeterminantMaslov_lowerFace','The class identity of the same supplied lower face and strip gives Maslov two.'),('JainFirst/Unconditional/DiscFaceIndex/ClassIndexTwo.lean','mixedStageClosedDeterminantMaslov_upperFace','The class identity of the same supplied upper face and strip gives Maslov two.'),('JainFirst/Unconditional/DiscFaceIndex/SmoothingTrineIndex.lean','trineSameEnd_classArea_eq_energy','Original first-height datum with 0<epsilonL<pi and same full ends.'),('JainFirst/Unconditional/DiscFaceIndex/SmoothingTrineIndex.lean','trineFace_classArea','Original stationary-plus-attached-disc class has area 2*pi.')]
 for k in changed:
  n=N[k];previous=audit['activeContracts'][k];checks=copy.deepcopy(previous['sourceChecks'])
  if k in ['ordinary-low-dimensional-compactification','strip-gluing','pair-square--curved-identity','pair-square--local-height-curvature']:checks=[]
  rows=specs.get(k,[])
  if k in ['pair-square--curved-identity','pair-square--local-height-curvature']:rows=rows+parity
  if 'collar-coverage--disc-recovered-index-two' in before[k]['needs']:rows=rows+idxchecks
  if 'collar-coverage--disc-total-energy' in before[k]['needs']:rows=rows+engchecks
  for file,name,hyp in rows:
   source=(root/file).read_text();m=re.search(r'\b(?:theorem|def|abbrev|structure)\s+'+re.escape(name)+r'\b',source);assert m,(file,name)
   checks.append({'path':file,'declaration':name,'line':source.count('\n',0,m.start())+1,'materialHypotheses':hyp})
  binding_sources.update(n['files']);binding_sources.update(c['path'] for c in checks)
  audit['activeContracts'][k]={'nodeSha256':digest(n),'reviewBasis':[PACKET+'/mathematical-reconstruction.md',HISTORY],
    'sourceChecks':checks,'previousReview':HISTORY+'#/originalSourceReviews/'+k}
  if refs['nodes'][k].get('context'):
   refs['nodes'][k]['note']=refs['nodes'][k].get('note','')+' Reconstructed direct native collar/count route: '+PACKET+'/mathematical-reconstruction.md.'
 for file in binding_sources:audit['sourceSha256'][file]=sha((root/file).read_bytes())
 audit['activeNodeCount']=len(N);audit['activeEdgeCount']=sum(len(n['needs']) for n in N.values());audit['statusCounts']=dict(Counter(n['status'] for n in N.values()))
 audit['openObligationReduction20261210']={'baseCommit':BASE,'removedOpen':list(OPEN_REMOVALS),'removedProved':list(PROVED_REMOVALS),'promotedOpen':PROMOTIONS,'releasedConditional':RELEASED,'history':HISTORY,'review':PACKET+'/mathematical-reconstruction.md','newLeanSources':0,'freshCompilationClaimed':False}
 # Verify source identity against the original accepted inventories.
 authorities=[]
 for file,key in [('blueprint/evidence/native-relative-continuation-curvature/parent-reviewed-sources.json','source_sha256'),('blueprint/evidence/native-relative-continuation-curvature/reviewed-sources.json','source_sha256'),('blueprint/evidence/continuation-boundary-collar/acceptance.json','ownedSourceSha256')]:
  packet=read(root/file);hashes=packet[key]
  assert all(sha((root/p).read_bytes())==h for p,h in hashes.items()),file
  authorities.append({'path':file,'sha256':sha((root/file).read_bytes()),'sourceCount':len(hashes),'allCurrentSourcesMatch':True})
 dump(out/'source-bindings.json',{'baseCommit':BASE,'sources':{p:sha((root/p).read_bytes()) for p in sorted(binding_sources)},'acceptedAuthorities':authorities,'runs':[47782169343,47806765541,47818700065],'newLeanSourceCount':0,'freshCompilationClaimed':False})
 dump(b/'milestones.json',data);dump(b/'atomic/catalogue.json',catalogue);dump(b/'atomic/decisions.json',decisions);dump(b/'math-references.json',refs);dump(b/data['meta']['sourceAudit'],audit)
 # Structural pruning, while preserving all surviving node/area positions and old edge geometry.
 inventory={'groups':data['meta']['groups'],'nodes':[{k:n[k] for k in ['id','title','group','needs']} for n in N.values()]}
 dump(b/'frozen.json',inventory)
 areas=read(b/'layout_areas.json')
 for area in areas['areas']:
  for panel in area['panels']:panel['nodeIds']=[k for k in panel['nodeIds'] if k not in removed]
 dump(b/'layout_areas.json',areas)
 layout=read(b/'frozen_layout.json');graph=next(g for g in layout['children'] if g['attributes'].get('id')=='graph0')
 nodes={g['attributes']['id'][5:]:g for g in graph['children'] if g['attributes'].get('class')=='node'}
 old_edges={title(g):g for g in graph['children'] if g['attributes'].get('class')=='edge'}
 edges={d+'->'+n['id'] for n in N.values() for d in n['needs']}
 graph['children']=[g for g in graph['children'] if not (g['attributes'].get('class')=='node' and g['attributes']['id'][5:] in removed) and not (g['attributes'].get('class')=='edge' and title(g) not in edges)]
 added=sorted(edges-old_edges.keys())
 for e in added:
  a,c=e.split('->');graph['children'].insert(0,new_edge(a,c,nodes))
 dump(b/'frozen_layout.json',layout)
 lock=read(b/'frozen.lock.json');lock.update(date='2026-12-10',reason='Owner requested reconstructing and merging the latest simplification: prune unused proof obligations and reuse existing exact proofs; preserve every surviving frozen position and old surviving arrow path.',nodes=len(N),edges=len(edges))
 for p in ['frozen.json','frozen_layout.json','layout_areas.json']:lock['files'][p]=sha((b/p).read_bytes())
 dump(b/'frozen.lock.json',lock)
 ledger={'baseCommit':BASE,'baseline':dict(Counter(n['status'] for n in before.values())),'after':dict(Counter(n['status'] for n in N.values())),
  'removedOpen':OPEN_REMOVALS,'removedProved':PROVED_REMOVALS,'promotedOpen':PROMOTIONS,'releasedConditional':RELEASED,'newOpen':[],
  'changedSurvivingNodes':sorted(changed),'unchangedSurvivingNodes':len(N)-len(changed),'sourceSupportChanges':support_changes,
  'arrows':{'before':len(old_edges),'after':len(edges),'added':added,'removed':sorted(old_edges.keys()-edges)},
  'layoutPolicy':'No Graphviz, freeze or relayout invocation. Every surviving node and every surviving old edge remains identical in frozen_layout.json.',
  'oldClaimedBaseline':{'commit':'14389c1b','proved':608,'open':172,'conditional':11,'after':{'proved':615,'open':158,'conditional':6}},
  'reconstructionIdentity':'Semantic reconstruction from supplied transcript and existing checked repository sources; original partial upload unavailable.'}
 dump(out/'ledger.json',ledger)
 print(json.dumps({k:ledger[k] for k in ['baseline','after','unchangedSurvivingNodes']},indent=2));print('Changed records:',len(changed),'new arrows:',len(added))

if __name__=='__main__':main()
