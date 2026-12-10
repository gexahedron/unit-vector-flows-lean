#!/usr/bin/env python3
"""Read-only source/proof-contract audit; writes only this agent's inventory."""
import collections,hashlib,json,pathlib,subprocess
BASE='82ac107abaf37ef4eb8740863f12d5bd90cf1bfd'
ROOT=pathlib.Path('/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1')
OUT=pathlib.Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
def gitread(p):
 return subprocess.check_output(['git','-C',str(ROOT),'show',BASE+':'+p])
def readj(p): return json.loads(gitread(p))
bluebytes=gitread('blueprint/milestones.json');data=json.loads(bluebytes)
nodes={n['id']:n for n in data['nodes']}
def anc(k):
 r=set();todo=list(nodes[k]['needs'])
 while todo:
  x=todo.pop()
  if x not in r:r.add(x);todo.extend(nodes[x]['needs'])
 return r
nine=['collar-coverage--disc-collar','collar-coverage--disc-injectivity','collar-coverage--disc-local-fullness','continuation-homotopies--end-breaking-collar','continuation-homotopies--end-breaking-injectivity','continuation-homotopies--end-breaking-local-fullness','continuation-maps--breaking-collar','continuation-maps--breaking-injectivity','continuation-maps--breaking-local-fullness']
parents=['ordinary-low-dimensional-compactification--native-geometry','ordinary-low-dimensional-compactification--boundary-interior-identity','ordinary-low-dimensional-compactification--boundary-interior-charts','ordinary-low-dimensional-compactification--limit-uniqueness','face-pregluing--disc-scale-continuous-frames']
ordering={k:sorted(set(nine)&anc(k)) for k in parents}
assert not any(ordering.values()),ordering
ids=nine+parents+['face-pregluing--disc-coherent-corrections','face-pregluing--disc-coherent-smooth-recovery','face-pregluing--disc-coherent-physical-equation','face-pregluing--disc-coherent-finite-energy','collar-coverage--disc-class-addition','collar-coverage--disc-physical-jets','collar-coverage--disc-collar-full-convergence','collar-coverage--disc-coverage']
src=[
'JainFirst/Floer/PolygonGluing.lean','JainFirst/Floer/StripTopologyCore.lean','JainFirst/Native/StripShiftQuotientTopology.lean',
'JainFirst/NativeInterface/V2/UnaryConfigurationStripTopology.lean',
'JainFirst/Unconditional/Gluing/CollarAssembly.lean','JainFirst/Unconditional/Gluing/CollarAcceptance.lean',
'JainFirst/Unconditional/NativeInteriorLimitIdentity/Paper.lean','JainFirst/Unconditional/NativeInteriorLimitIdentity/FibreReadback.lean','JainFirst/Unconditional/NativeInteriorLimitIdentity/Equivalence.lean','JainFirst/Unconditional/NativeInteriorLimitIdentity/QuotientLift.lean','JainFirst/Unconditional/NativeInteriorLimitIdentity/NativeReverse.lean',
'JainFirst/Unconditional/NativeInteriorCharts/Selected.lean','JainFirst/Unconditional/NativeInteriorCharts/ConsumerD032.lean',
'JainFirst/Unconditional/NativeLimitUniqueness/Main.lean','JainFirst/Unconditional/NativeLimitUniqueness/FamilyConsumers.lean','JainFirst/Unconditional/NativeLimitUniqueness/Consumer.lean','JainFirst/Unconditional/NativeLimitUniqueness/Audit.lean',
'JainFirst/Unconditional/NativeRetainedUnaryGeometry/Stage.lean','JainFirst/Unconditional/NativeRetainedUnaryGeometry/Trine.lean',
'JainFirst/Unconditional/DiscScaleFrames/LocalChart.lean','JainFirst/Unconditional/DiscScaleFrames/Main.lean','JainFirst/Unconditional/DiscScaleFrames/Audit.lean',
'JainFirst/Unconditional/NativeClassFibreBrokenAcceptance/Cofinal.lean']
evidence=['blueprint/evidence/native-one-level-interior-identity.json','blueprint/evidence/native-interior-charts-d032/acceptance.json','blueprint/evidence/native-limit-uniqueness-ba51/acceptance.json','blueprint/evidence/native-limit-uniqueness-ba51/compiled-source-sha256.json','blueprint/evidence/disc-scale-frames-accepted-31c2/acceptance.json','blueprint/evidence/native-proof-simplification-round2-20261210/mathematics.md','docs/research/boundary-weight-simplification-20261210/agents/proper-ray-referee/report.md','docs/research/boundary-weight-simplification-20261210/agents/proper-ray-referee/dependency-inventory.json']
complete=readj('blueprint/evidence/complete-source-audit.json')
pins=complete['sourceSha256']
bindings={}
for f in src+evidence:
 b=gitread(f);now=(ROOT/f).read_bytes();assert now==b,f
 h=sha(b);pin=pins.get(f)
 if pin: assert h==pin,(f,h,pin)
 bindings[f]={'sha256':h,'current_equals_baseline':True,'existing_global_pin':pin}
identity=readj(evidence[0]);chart=readj(evidence[1]);unique=readj(evidence[2]);unique_inventory=readj(evidence[3]);disc=complete['discScaleFramesAccepted31c2']
def checkpins(pairs):
 for f,h in pairs.items():
  assert sha(gitread(f))==h,(f,h)
  assert (ROOT/f).read_bytes()==gitread(f),f
 return {'owned_sources_checked':len(pairs),'all_recorded_hashes_match':True,'source_sha256':pairs}
identity_pins={d['path']:d['sourceSha256'] for d in identity['declarations']}
chart_pins={p:h for p,h in chart['source_and_review_sha256'].items() if p.endswith('.lean')}
unique_pins={p:h for p,h in unique_inventory.items() if p.startswith('JainFirst/Unconditional/NativeLimitUniqueness/')}
assert isinstance(next(iter(unique_pins.values())),str)
accepted={'one_level_interior_identity':checkpins(identity_pins),'native_interior_charts':checkpins(chart_pins),'native_limit_uniqueness':checkpins(unique_pins),'disc_scale_frames':checkpins(disc['sourceSha256'])}
accepted['one_level_interior_identity'].update({'status':identity['status'],'verifiedSourceCommit':identity['verifiedSourceCommit'],'verification':identity['verification']})
accepted['native_interior_charts'].update({'status':chart['status'],'accepted_scope':chart['accepted_scope'],'conditionalOn':chart['conditionalOn'],'limits':chart['limits'],'scope_correction':'Use exact accepted Selected/ConsumerD032 source types; supplied original packet, same P/delta/Qbase remain hypotheses. No stronger three-cap guard is required by these types.'})
accepted['native_limit_uniqueness'].update({k:unique[k] for k in ['status','proofCommit','freshRoots','implementationOrigins','requiredPublicHeads','allOriginDeclarations','privateDeclarations','distinctRecursiveAxioms','scope','scopeLimits']})
accepted['disc_scale_frames'].update({k:disc[k] for k in ['action','proofSourceCommit','run','attempt','acceptance','acceptanceSha256','independentReviews','scope']})
out={'baseline':BASE,'baseline_milestones_sha256':sha(bluebytes),'counts':dict(collections.Counter(n['status'] for n in nodes.values())),'canonical_changes_applied':False,'original_contracts':{k:nodes[k] for k in ids},'upstream_no_old_nine_ancestors':ordering,'current_disc_forward_collar_cycle':[nine[0],'collar-coverage--disc-collar-full-convergence',nine[0]],'source_and_evidence_bindings':bindings,'accepted_sources':accepted,'verdict':'ESTABLISHED_T2_SOURCE_SUPPORTED_ORDINARY_APPLICATION; no fresh Lean acceptance','independent_new_ordinary_topology_bridge_charge':0,'independent_new_disc_continuity_charge':0,'raw_disc_forward_slot':'Existing Open collar-coverage--disc-collar-full-convergence must be retargeted to original raw epsilon-sequences before constructing collar; no status promotion or premise credit.','implementation_scope':'Proof/readout only; no generic proper-ray/escape source implementation claimed. Retain three charged shared topological actions and unchanged native collar applications.','campaign_ledger_ordinary_scope_only':{'retired_physical_injectivity_and_fullness_Open_slots':6,'new_shared_topological_Open_actions':3,'extra_native_ordinary_bridges':0,'extra_disc_continuity':0,'net_provisional_reduction':3,'K_and_H_native_scope_referee':'outside this report; no blanket campaign approval'}}
(OUT/'inventory.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:out[k] for k in ['baseline','counts','independent_new_ordinary_topology_bridge_charge','independent_new_disc_continuity_charge','upstream_no_old_nine_ancestors','campaign_ledger_ordinary_scope_only']},indent=2))
print('ACCEPTED_OWNED_SOURCE_COUNTS', {k:v['owned_sources_checked'] for k,v in accepted.items()})
