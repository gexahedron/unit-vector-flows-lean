import copy,hashlib,json
from pathlib import Path
r=Path('/Users/n.ulyanov/.codex/worktrees/proof-reduction-20261211-b3c/unit-vector-flows-lean')
sp=Path('/private/tmp/proof-reduction-b3c-final-spec.json');pp=Path('/private/tmp/proof-reduction-b3c-final-plan.json');s=json.loads(sp.read_text());p=json.loads(pp.read_text());old={n['id']:n for n in json.loads((r/'blueprint/milestones.json').read_text())['nodes']};ret=set(s['retirements']);after={k:copy.deepcopy(n) for k,n in old.items() if k not in ret}
def ex(k,stack=()):
 assert k not in stack
 return [v for dep in s['retirements'][k]['suppliers'] for v in ex(dep,stack+(k,))] if k in ret else [k]
for n in after.values():n['needs']=list(dict.fromkeys(x for dep in n['needs'] for x in ex(dep)))
for k,v in s['nodePatches'].items():after[k].update(copy.deepcopy(v))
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
b,a=ancestors(old),ancestors(after);delta={k:{'removed':sorted(b[k]-a[k]),'added':sorted(a[k]-b[k])} for k in sorted(after) if b[k]!=a[k]}
assert delta==p['ancestorDeltas'];assert all(set(v['removed'])<=ret and not v['added'] for v in delta.values());assert a['target']|{'target'}==set(after)
assert len(after)==639 and sum(n['status']=='open' for n in after.values())==30 and sum(n['status']=='proved' for n in after.values())==609
assert not s['newActions'];assert set(s['promotions'])=={'generic-topology--proper-ray'}
assert all(after[k]['status']==old[k]['status'] for k in after if k!='generic-topology--proper-ray')
for v in s['metaPatch']['derivedWitnessBindings'].values():
 for field in ['inputs','consumers']:
  assert not (set(v.get(field,[]))&ret)
fields=['id','title','group','statement','assumptions','needs','status','conditionalOn','witnesses']
contract=[{k:n[k] for k in fields if k in n} for n in sorted(after.values(),key=lambda n:n['id'])]
sha=lambda x:hashlib.sha256(x).hexdigest()
review={'schema':1,'verdict':'APPROVE','baseline':s['baseline'],'reviewedSpecSha256':sha(sp.read_bytes()),'reviewedPlanSha256':sha(pp.read_bytes()),'graphContractSha256':sha(json.dumps(contract,ensure_ascii=False,sort_keys=True).encode()),'beforeCounts':p['beforeCounts'],'afterCounts':p['afterCounts'],'retireOpen':sorted(ret),'newActions':[],'statusPromotions':['generic-topology--proper-ray'],'netOpenDecrease':22,'expectedAncestorDeltas':delta,'independentChecks':{'fullTargetClosure':True,'acyclic':True,'removedAncestorsAreExactlyReviewedRetirements':True,'noSurvivingAncestorGainedOrLost':True,'survivingWitnessAndIdentityFieldsPreserved':all(all(after[k].get(f)==old[k].get(f) for f in ['id','title','group','witnesses','conditionalOn']) for k in after),'fixedKPhaseConditionalProsePreservedVerbatim':True,'signedDiscClassCommonCStillRequired':True,'equationPassageKeptOpen':True,'allNineFixedKConstructorsRetainedByIndexDeduction':True,'compactEndpointComparisonsRemainAtOriginalStrictEndpointTarget':True,'noNewRetiredCurrentBindingPointers':True,'staticSamePanelPrerequisiteClearanceDefects':0},'sourceAcceptanceBoundary':'Integration and source-scope review only. No Lean execution, cache replay, new axiom audit or independent compiler acceptance performed by this reviewer. Proper-ray promotion relies solely on the explicitly supplied prior exact acceptance dossier and parent parity/replay review. All other retirements are reviewed mathematical dependency deductions, not new Formalized nodes.','packagingRequirement':'The referenced docs/validation/proper-ray-270/accepted-run-48569965869/mechanical-acceptance.json is ignored by /docs/* and must be explicitly staged with its scoped supporting receipts; do not publish a promotion citing absent acceptance evidence.','editorialNotes':['Point phase evidence to frozen-referee-report.md and describe local smoothness in the frozen original Banach source.','Make the fixed-K all-eight-compact-plus-selectedMoving same-map index conclusion explicit at identify-end-complexes, retaining the one production withGeometry tuple and its own native zero homeomorphism.'],'writesPerformed':'Only this /private/tmp review packet; no canonical changes, routing, builds or Git writes.'}
Path('/private/tmp/final-integration-review-b3c/report.json').write_text(json.dumps(review,ensure_ascii=False,indent=2)+'\n')
Path('/private/tmp/final-integration-review-b3c/expected-ancestor-deltas.json').write_text(json.dumps(delta,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:review[k] for k in ['verdict','reviewedSpecSha256','graphContractSha256','netOpenDecrease']}))
