#!/usr/bin/env python3
"""Apply eight reviewed native-proof corollaries without changing frozen geometry."""
import argparse,copy,hashlib,importlib.util,json,re,subprocess
from collections import Counter
from pathlib import Path
BASE='1d8a17ec916043f8c7684540c8d99a6339b47725'
PACKET='blueprint/evidence/native-proof-simplification-round2-20261210'
RESEARCH='docs/research/native-proof-simplification-round2-20261210'
HISTORY='blueprint/atomic/history/native-proof-simplification-round2-20261210-before.json'
REMOVALS={
 'uniform-right-inverse':'The full all-node uniform bound is an unused stronger requirement. The fixed-assignment normalized inverse, all actual splice/representative/source transports and the known measured-row obstruction remain explicit.',
 'face-pregluing--disc-corrections':'Strip.mk packages the identical regional maps using the already required full ends, branes, smoothness, physical equation and finite energy; no new native map or correction is selected.',
 'collar-coverage--disc-native-continuity':'The accepted DiscScaleFrameFamily.map_continuous applies to the same coherent regional states under the retained local source identifications, without an auxiliary common-ball premise.',
 'collar-coverage--disc-recovery-smoothing':'The accepted uniform physical fibre FORWARD difference bounds, source-to-value control and the retained correction/residual bounds give uniform compactified-map distance tending to zero.',
 'continuation-homotopies--parameter-fixed-index-energy':'At the same geometric Maslov attachment, a single reference in the entire fixed-index H fibre fixes its degree offset across all necks; the uniform energy producer gives the bound.',
 'continuation-homotopies--parameter-compactification':'The existing metrizable convergence topology is compact by retained extraction and finiteness of the tagged added faces. Density and manifold charts remain downstream collar duties.',
 'continuation-analysis--parameter-chart-cover':'Second countability and countable_cover_nhds select a subcover of the same joint open native neighborhoods already owed by parameter-sections and native-local-zeros; no H chart is credited here.',
 'continuation-homotopies--composition-total-energy':'Required compactness/extraction and recovered index zero supply subsequential energy convergence; the canonical fixed-window physical jets identify the literal supplied K1/K2 pair, yielding the full limit.',
}
WORDS={
 'uniform-right-inverse':'the still required fixed-assignment normalized inverse',
 'face-pregluing--disc-corrections':'the native Strip record assembled from the same correction maps',
 'collar-coverage--disc-native-continuity':'the same-map continuity deduction from the retained scale frames',
 'collar-coverage--disc-recovery-smoothing':'the same-map smoothing deduction from the uniform forward tube bounds',
 'continuation-homotopies--parameter-fixed-index-energy':'the fixed-state-index H energy deduction',
 'continuation-homotopies--parameter-compactification':'the retained metrizable convergence space with its derived compactness',
 'continuation-analysis--parameter-chart-cover':'the countable-subcover deduction from the same joint native neighborhoods',
 'continuation-homotopies--composition-total-energy':'the composition-energy deduction by retained extraction and fixed-window jets',
}
SPECS={
 'uniform-right-inverse':[
  ('JainFirst/Unconditional/Gluing/SliceCoverage.lean','sliceRightInverse_spec','Only a generic restriction recipe; the actual normalization, inverse/splice/transport and continuity remain Open.'),
  ('JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperApplication.lean','ordinaryWholeSquareClose_of_suppliedReading','Physical reanchoring at any supplied fixed ordinary node, without assuming weighted translation is isometric.'),
  ('JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperApplication.lean','trineWholeSquareClose_of_suppliedReading','The identical local-S supplied physical reading and marked representative are retained.')],
 'face-pregluing--disc-corrections':[
  ('JainFirst/Floer/StripCore.lean','Strip','The constructor uses the same compactified map; all other fields are exactly the retained ends, branes, smoothness, equation and energy proofs.'),
  ('JainFirst/Unconditional/DiscFiniteEnergy/Consumer.lean','ordinaryFamily_finiteEnergy','Same supplied correction states, regions, scale and node assignment for all ordinary stages including empty.'),
  ('JainFirst/Unconditional/DiscFiniteEnergy/Consumer.lean','trineFamily_finiteEnergy','Same local-S regional zeros and original full carrier, with unchanged scale and nodes.')],
 'collar-coverage--disc-native-continuity':[
  ('JainFirst/Unconditional/DiscScaleFrames/LocalChart.lean','map_continuous','ANY continuous state family in the original regions under the same retained identifications; no common auxiliary-ball restriction.'),
  ('JainFirst/Unconditional/DiscScaleFrames/Main.lean','ordinaryFrames','Actual original ordinary compactified tube continuity at each positive reference scale.'),
  ('JainFirst/Unconditional/DiscScaleFrames/Main.lean','trineFrames','Actual original local-S compactified tube continuity at each positive reference scale.')],
 'collar-coverage--disc-recovery-smoothing':[
  ('JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWUniformFrames.lean','RetainedJointOriginalUniformFrames','The already accepted ordinaryInverse/trineInverse fields include uniform FORWARD fibre difference bounds on one positive physical radius.'),
  ('JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWOrdinaryUniformFramePacket.lean','OrdinaryPhysicalFibreInverseAt','Use the forward direction with the other fibre value zero; no PDE inverse follows.'),
  ('JainFirst/Unconditional/DiscNonlinear/CompletedTrineFaceWAmbientBiLipschitzLiteral.lean','TrinePhysicalFibreDifferenceBound','Same actual local-S tube/inclusion, every node and positive scale, on the uniform physical sub-ball.'),
  ('JainFirst/Unconditional/DiscNonlinear/RetainedNativeDiscMeasuredData.lean','map_centre','The same zero state is exactly the published preglue; full ends are unchanged.')],
 'continuation-homotopies--parameter-fixed-index-energy':[
  ('JainFirst/Unconditional/ContinuationCollaredMaslov/SelectedRelativeApplication.lean','selectedRelativeContinuation_geometricMaslov_of_originalPacketWeight','One endpoint chart pair before both independent necks and parameters; same genuine closed difference and tangent-determinant character.'),
  ('JainFirst/Unconditional/ContinuationCollaredAreaDegree/SelectedRelativeApplication.lean','selectedRelativeContinuation_actualCollaredArea_eq_originalDegree','Same original genuine pair, full endpoints and independently varying necks; no coefficient-label lift or absolute-degree assertion.')],
 'continuation-analysis--parameter-chart-cover':[
  ('JainFirst/Analysis/SeparableHilbertParameters.lean','secondCountableTopology_hilbertParameters','Actual original Hilbert parameter topology.'),
  ('JainFirst/Pairwise/CobordismFixedBoundaryFiniteJointSeparable.lean','cobordismFixedBoundary_finiteJointStripW1p_secondCountable','Actual original weighted state, exponent and trace planes; products do not replace the norm.'),
  ('JainFirst/Pairwise/NativeSelectedContinuationRegularityGlobal.lean','nativeCarrier_secondCountable','Existing native continuous-map product/subtype pattern; genuine joint H neighborhoods are still owed by the Open sections producer.')],
 'continuation-homotopies--composition-total-energy':[
  ('JainFirst/Unconditional/ContinuationLimitUniqueness/Central.lean','central_full_ends_eq','Equality of the full actual component maps determines the full parametrized chord paths, not just intersection points.'),
  ('JainFirst/Unconditional/ContinuationLimitUniqueness/Central.lean','continuation_eq_of_map_eq','Same actual native strip after the exact endpoint transport; no building-image quotient or tag collapse.')],
}
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);a=ap.parse_args();r=a.repo.resolve();b=r/'blueprint';out=r/PACKET
 sp=importlib.util.spec_from_file_location('preserved_helpers',b/'evidence/open-obligation-reduction-20261210/checkers/reconstruct.py');h=importlib.util.module_from_spec(sp);sp.loader.exec_module(h)
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=r,text=True).strip()==BASE
 read,dump,sha,unique=h.read,h.dump,h.sha,h.unique
 old=read(b/'milestones.json');data=copy.deepcopy(old);A={n['id']:n for n in old['nodes']};assert Counter(n['status'] for n in A.values())=={'proved':615,'open':146,'conditional':10};assert all(A[k]['status']=='open' for k in REMOVALS)
 replacements={k:A[k]['needs'][:] for k in REMOVALS}
 def expand(k):return unique([x for d in replacements[k] for x in expand(d)]) if k in REMOVALS else [k]
 data['nodes']=[n for n in data['nodes'] if n['id'] not in REMOVALS];N={n['id']:n for n in data['nodes']}
 for k,targets in list(data['meta'].get('aliases',{}).items()):
  xs=unique([x for d in targets for x in expand(d)])
  if xs:data['meta']['aliases'][k]=xs
  else:del data['meta']['aliases'][k]
 affected={}
 for k,n in N.items():
  affected[k]=[d for d in A[k]['needs'] if d in REMOVALS];n['needs']=unique([x for d in n['needs'] for x in expand(d)])
  for field in ['statement','assumptions','evidence']:
   if field in n:
    for key,value in WORDS.items():n[field]=re.sub(r'(?<![\w-])'+re.escape(key)+r'(?![\w-])',lambda _:value,n[field])
  if n!=A[k]:
   n['evidence']+=' Same-witness direct deductions and unchanged unfinished producers: '+PACKET+'/mathematics.md.'
   n['files']=unique(n['files']+[f for d in affected[k] for f,_,_ in SPECS.get(d,[])])
 norm=N['face-pregluing--disc-slice-inverse'];norm['assumptions']='Use the same retained W and local trivializations. For each fixed finite assignment of attaching nodes, construct the physical normalizations and the actual restricted inverse with common constants before scale. Use the original mixed regularity and nodal component inverses as available inputs; no full preglue inverse, completed-source/representative transport or small splice commutator is supplied. Every needed geometric kernel, normalization, splicing, transversality and source/frame readback must still be proved in this unchanged normalized-inverse construction. Do not exchange the fixed-assignment quantifiers for a bound before all unbounded nodes, change the original norm or treat weighted translation as an isometry. The normalization may depend on epsilon.'
 norm['evidence']+=' The discarded stronger all-node intermediate is not marked proved. The recorded fixed-node measured-row obstruction remains; this pruning supplies no scale-uniform inverse on that row.'
 regular=N['continuation-analysis--parameter-regularity'];regular['assumptions']+=' Countable selection uses only the same jointly OPEN native neighborhoods and parameter/map-preserving homeomorphisms already required by parameter-sections together with native-local-zeros, restricted to positive neck. That realization remains Open: smooth residuals or a setwise zero/PDE equivalence alone are insufficient. Apply second countability of the original global real/Hilbert/continuous-map carrier and the actual weighted chart sources, then countable_cover_nhds and the existing finite endpoint/stage union. No new charts or parameters are selected independently.'
 for k,n in N.items():
  if 'continuation-homotopies--parameter-compactification' in affected[k]:n['assumptions']=n.get('assumptions','')+' Use the SAME metrizable topology of parameter-convergence-topology. Compactness is the retained-extraction/finite-tagged-face deduction in '+PACKET+'/mathematics.md. Early density or a boundary atlas is not assumed; the required actual endpoint collars and parameter-boundary-topology supply those later. No topology or extraction producer is enlarged.'
 # Inline only ALREADY CHECKED conditional applications at the two map interfaces.
 inline={
  'collar-coverage--disc-class-addition':{'face-pregluing--disc-coherent-finite-energy','face-pregluing--disc-coherent-physical-equation'},
  'collar-coverage--disc-physical-jets':{'face-pregluing--disc-coherent-finite-energy'},
 }
 for key,skip in inline.items():
  def bypass(d):return [x for e in A[d]['needs'] for x in bypass(e)] if d in skip else [d]
  N[key]['needs']=unique([x for d in N[key]['needs'] for x in bypass(d)])
  N[key]['evidence']+=' Apply the already checked same-state physical-equation/finite-energy consumer implications directly from their unchanged prerequisites; the Conditional application records remain unchanged and are used at the native quotient interface.'
 N['collar-coverage--disc-injectivity']['needs']=unique(N['collar-coverage--disc-injectivity']['needs']+['face-pregluing--disc-coherent-finite-energy'])
 N['collar-coverage--disc-injectivity']['evidence']+=' Native StripModuli membership uses the unchanged same-family finite-energy action; class-addition and local jet conclusions use the same maps.'
 N['collar-coverage--disc-class-addition']['evidence']=N['collar-coverage--disc-class-addition']['evidence'].replace('Missing: the same-map smoothing deduction from the uniform forward tube bounds, which places the recoveries in that neighbourhood.','The actual coherent correction and smooth-recovery inputs remain unconstructed; once supplied, the accepted forward tube bounds give the same-map smoothing comparison. Apply the existing class-neighbourhood theorem to that same family.')
 # Preserve every Open prerequisite; the exact checked-application bypasses are recorded.
 memo={}
 def ancestors(k,trail=()):
  assert k not in trail,('cycle',trail,k)
  if k not in memo:memo[k]=set(N[k]['needs'])|set().union(*(ancestors(d,trail+(k,)) for d in N[k]['needs'])) if N[k]['needs'] else set()
  return memo[k]
 for k,n in N.items():
  if n['needs']!=A[k]['needs']:
   memo.clear();mandatory={x['node'] for x in n.get('conditionalOn',[])};ds=n['needs'];n['needs']=[d for d in ds if d in mandatory or not any(d in ancestors(e) for e in ds if e!=d)]
 memo.clear();assert ancestors(data['meta']['proofRoot'])|{data['meta']['proofRoot']}==N.keys()
 om={}
 def oldanc(k):
  if k not in om:om[k]=set(A[k]['needs'])|set().union(*(oldanc(d) for d in A[k]['needs'])) if A[k]['needs'] else set()
  return om[k]
 for k in N:
  oldsurv=oldanc(k)-REMOVALS.keys();now=ancestors(k)
  assert not now-oldsurv,(k,'unexpected new ancestor',now-oldsurv)
  assert oldsurv-now==inline.get(k,set()),(k,'unexpected omitted ancestor',oldsurv-now)
  assert all(A[x]['status']=='conditional' for x in oldsurv-now)
  assert {x for x in oldsurv if A[x]['status']=='open'}<={x for x in now if N[x]['status']=='open'}
 assert Counter(n['status'] for n in N.values())=={'proved':615,'open':138,'conditional':10}
 assert N['continuation-analysis--parameter-sections']==A['continuation-analysis--parameter-sections'];assert N['continuation-analysis--native-local-zeros']==A['continuation-analysis--native-local-zeros'];assert N['continuation-homotopies--parameter-convergence-topology']==A['continuation-homotopies--parameter-convergence-topology']
 changed={k for k in N if N[k]!=A[k]};cat=read(b/'atomic/catalogue.json');dec=read(b/'atomic/decisions.json');refs=read(b/'math-references.json');audit=read(b/data['meta']['sourceAudit'])
 hist={'baseCommit':BASE,'reason':'Second owner-requested simplification pass; eight redundant/stronger Open requirements, no added action or promotion.','originalAliases':old['meta'].get('aliases',{}),'originalNodes':{k:A[k] for k in sorted(changed|REMOVALS.keys())},'originalDecisions':{k:dec['nodes'][k] for k in sorted(changed|REMOVALS.keys())},'originalMathReferences':{k:refs['nodes'][k] for k in sorted(changed|REMOVALS.keys())},'originalSourceReviews':{k:audit['activeContracts'][k] for k in sorted(changed|REMOVALS.keys())},'frozenFileSha256':{f:sha((b/f).read_bytes()) for f in ['frozen.json','frozen.lock.json','frozen_layout.json','layout_areas.json']}}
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
 reviews=[RESEARCH+'/agents/'+x+'/report.md' for x in ['inverse-referee','compactness-referee','composition-energy-referee','disc-consequences-referee','fixed-index-energy-referee']]
 for k in changed:
  n=N[k];dec['nodes'][k]={'action':'keep','reason':'Required unchanged full proof with direct same-witness deductions. See '+PACKET+'/mathematics.md.'};checks=copy.deepcopy(hist['originalSourceReviews'][k]['sourceChecks'])
  for d in affected[k]:
   for f,name,hyp in SPECS.get(d,[]):
    t=(r/f).read_text();m=re.search(r'\b(?:theorem|def|abbrev|structure|instance)\s+'+re.escape(name)+r'\b',t);assert m,(f,name)
    row={'path':f,'declaration':name,'line':t.count('\n',0,m.start())+1,'materialHypotheses':hyp}
    if row not in checks:checks.append(row)
  if k in inline or k=='collar-coverage--disc-injectivity':
   rows=[('JainFirst/Unconditional/DiscFiniteEnergy/Consumer.lean','ordinaryFamily_finiteEnergy'),('JainFirst/Unconditional/DiscFiniteEnergy/Consumer.lean','trineFamily_finiteEnergy')]
   if k=='collar-coverage--disc-class-addition':rows += [('JainFirst/Unconditional/DiscPhysicalEquation/Ordinary.lean','ordinary_regional_zero_equation'),('JainFirst/Unconditional/DiscPhysicalEquation/Trine.lean','localS_regional_zero_equation')]
   for f,name in rows:
    t=(r/f).read_text();m=re.search(r'\btheorem\s+'+re.escape(name)+r'\b',t);assert m,(f,name)
    checks.append({'path':f,'declaration':name,'line':t.count('\n',0,m.start())+1,'materialHypotheses':'Already checked implication applied to the identical C regional states and original smooth/equation inputs; no new native estimate, family selection or combined compilation is claimed.'})
    n['files']=unique(n['files']+[f])
  audit['activeContracts'][k]={'nodeSha256':h.digest(n),'reviewBasis':[PACKET+'/mathematics.md',HISTORY]+reviews,'sourceChecks':checks,'previousReview':HISTORY+'#/originalSourceReviews/'+k};binding.update(n['files']);binding.update(x['path'] for x in checks)
 for i,n in enumerate(cat['nodes']):
  if n['id'] in N:cat['nodes'][i]=N[n['id']]
 for f in binding:audit['sourceSha256'][f]=sha((r/f).read_bytes())
 summary={'baseCommit':BASE,'review':PACKET+'/mathematics.md','history':HISTORY,'removedOpen':list(REMOVALS),'newActions':[],'freshCompilationClaimed':False,'originalNativeSectionsAndTopologyContractsUnchanged':True}
 data['meta']['nativeProofSimplificationRound2_20261210']=summary;audit['nativeProofSimplificationRound2_20261210']=summary;audit['activeNodeCount']=len(N);audit['activeEdgeCount']=sum(len(n['needs']) for n in N.values());audit['statusCounts']=dict(Counter(n['status'] for n in N.values()))
 for p,d in [('milestones.json',data),('atomic/catalogue.json',cat),('atomic/decisions.json',dec),('math-references.json',refs),(data['meta']['sourceAudit'],audit)]:dump(b/p,d)
 dump(b/'frozen.json',{'groups':data['meta']['groups'],'nodes':[{k:n[k] for k in ['id','title','group','needs']} for n in N.values()]})
 areas=read(b/'layout_areas.json')
 for area in areas['areas']:
  for panel in area['panels']:panel['nodeIds']=[k for k in panel['nodeIds'] if k not in REMOVALS]
 dump(b/'layout_areas.json',areas)
 layout=read(b/'frozen_layout.json');g=next(x for x in layout['children'] if x['attributes'].get('id')=='graph0');nodes={x['attributes']['id'][5:]:x for x in g['children'] if x['attributes'].get('class')=='node'};oldedges={h.title(x):x for x in g['children'] if x['attributes'].get('class')=='edge'};edges={d+'->'+n['id'] for n in N.values() for d in n['needs']}
 g['children']=[x for x in g['children'] if not(x['attributes'].get('class')=='node' and x['attributes']['id'][5:] in REMOVALS) and not(x['attributes'].get('class')=='edge' and h.title(x) not in edges)]
 for e in sorted(edges-oldedges.keys()):
  u,v=e.split('->');edge=h.new_edge(u,v,nodes);edge['attributes']['id']='edge-native-round2-'+sha(e.encode())[:16];g['children'].insert(0,edge)
 dump(b/'frozen_layout.json',layout)
 lock=read(b/'frozen.lock.json');lock.update(date='2026-12-10',reason='Owner-requested second mathematical pruning; all surviving node and old surviving arrow geometry preserved.',nodes=len(N),edges=len(edges))
 for f in ['frozen.json','frozen_layout.json','layout_areas.json']:lock['files'][f]=sha((b/f).read_bytes())
 dump(b/'frozen.lock.json',lock)
 dump(out/'source-bindings.json',{'baseCommit':BASE,'sources':{f:sha((r/f).read_bytes()) for f in sorted(binding)},'mathematicalReviewSha256':sha((out/'mathematics.md').read_bytes()),'freshCompilationClaimed':False,'newLeanSources':0})
 ledger={'baseCommit':BASE,'before':dict(Counter(n['status'] for n in A.values())),'after':dict(Counter(n['status'] for n in N.values())),'removedOpen':REMOVALS,'newOpen':[],'promotedOpen':[],'changedSurvivingNodes':sorted(changed),'unchangedSurvivingNodes':len(N)-len(changed),'sourceSupportChanges':supports,'arrows':{'before':len(oldedges),'after':len(edges),'added':sorted(edges-oldedges.keys()),'removed':sorted(oldedges.keys()-edges)},'allOpenPrerequisitesExactlyPreserved':True,'inlinedCheckedApplications':{k:sorted(v) for k,v in inline.items()},'newGeometricAssumptions':[],'nativeSectionsAndTopologyProducerRecordsUnchanged':True,'layoutPolicy':'No relayout; all surviving node and old surviving edge objects unchanged.'}
 dump(out/'ledger.json',ledger);print(json.dumps({k:ledger[k] for k in ['before','after','unchangedSurvivingNodes','allOpenPrerequisitesExactlyPreserved']},indent=2));print('changed',len(changed),'edges',len(edges))
if __name__=='__main__':main()
