#!/usr/bin/env python3
"""Read-only reconstruction of b3c spec against pinned peer main; writes /tmp only."""
import copy,hashlib,importlib.util,json,subprocess,sys
from collections import Counter
from pathlib import Path
R=Path('/Users/n.ulyanov/.codex/worktrees/proof-reduction-20261211-b3c/unit-vector-flows-lean')
OUT=Path('/private/tmp/reconciliation-b3c-0c2');OUT.mkdir(exist_ok=True)
BASE='52a746cbe2a533a1d96a929e53d2f4c67a8ec024';NEW='0c258c123bd967353161a9765d81e59d5897c792';OURS='092363d20af3d24b4b6242ae34da4f0a655e6b72'
sha=lambda b:hashlib.sha256(b).hexdigest()
def raw(ref,p):return subprocess.check_output(['git','show',ref+':'+p],cwd=R)
def get(ref,p):return json.loads(raw(ref,p))
oldspec=get(OURS,'blueprint/evidence/proof-reduction-20261211-b3c/reconciliation-52a/spec.json')
olddata=get(BASE,'blueprint/milestones.json');data=get(NEW,'blueprint/milestones.json');old={n['id']:n for n in olddata['nodes']};current={n['id']:n for n in data['nodes']}
s=copy.deepcopy(oldspec);s['baseline']=NEW;s['baselineCounts']={'nodes':649,'proved':609,'open':40,'conditional':0};s['targetCounts']={'nodes':633,'proved':609,'open':24,'conditional':0};s['promotions']={};s['newActions']={};s.pop('expectedAncestorDeltas',None)
ret=set(oldspec['retirements'])&current.keys();assert len(ret)==16
s['retirements']={k:copy.deepcopy(v) for k,v in oldspec['retirements'].items() if k in ret}
value_jets={'continuation-homotopies--'+side+'-'+kind for side in ['composition','end-breaking'] for kind in ['physical-jets','value-uniqueness']}
for k,v in s['retirements'].items():
 v['suppliers']=list(current[k]['needs'])
 if k in value_jets:v['suppliers']=[d for d in v['suppliers'] if d!='continuation-homotopies--'+('composition' if '--composition-' in k else 'end-breaking')+'-equation-continuity']
# Preserve every current contract field. Carry only nonconflicting original text changes.
patches={};conflicts=[]
for k,patch in oldspec['nodePatches'].items():
 if k not in current or k=='generic-topology--proper-ray':continue
 out={}
 for field,value in patch.items():
  if field=='needs':continue
  if current[k].get(field)==old[k].get(field):out[field]=copy.deepcopy(value)
  elif current[k].get(field)==value:continue
  else:conflicts.append({'node':k,'field':field,'baseline':old[k].get(field),'peer':current[k].get(field),'ours':value})
 if out:patches[k]=out
s['nodePatches']=patches
# Current mathematical supplier closure, never the older explicit dependency lists.
def ex(k,stack=()):
 assert k not in stack
 return [v for dep in s['retirements'][k]['suppliers'] for v in ex(dep,stack+(k,))] if k in ret else [k]
after={k:copy.deepcopy(v) for k,v in current.items() if k not in ret}
for n in after.values():n['needs']=list(dict.fromkeys(x for dep in n['needs'] for x in ex(dep)))
for k,v in patches.items():after[k].update(copy.deepcopy(v))
# Preserve all CURRENT chosen binding fields; only substitute newly retired pointers.
bind=copy.deepcopy(data['meta']['derivedWitnessBindings']);reverse={k:[] for k in current}
for k,n in current.items():
 for dep in n['needs']:reverse[dep].append(k)
def consumers(k,stack=()):
 assert k not in stack
 return [leaf for child in reverse[k] for leaf in consumers(child,stack+(k,))] if k in ret else [k]
for key,v in bind.items():
 if 'inputs' in v:v['inputs']=list(dict.fromkeys(x for dep in v['inputs'] for x in ex(dep)))
 if 'consumers' in v:v['consumers']=list(dict.fromkeys(x for c in v['consumers'] for x in consumers(c)))
 if 'genericInputStatuses' in v:
  for k in v['genericInputStatuses']:
   if k in current:v['genericInputStatuses'][k]=current[k]['status']
if 'discCofinalCollars' in bind:
 bind['discCofinalCollars'].pop('rawDiscFullConvergenceRemainsOpen',None)
 bind['discCofinalCollars']['rawDiscFullConvergenceScope']=oldspec['metaPatch']['derivedWitnessBindings']['discCofinalCollars']['rawDiscFullConvergenceScope']
s['metaPatch']={'derivedWitnessBindings':bind}
review_path='blueprint/evidence/proof-reduction-20261211-b3c/reconciliation-0c2/review.md'
s['reviews']=list(dict.fromkeys(s['reviews']+[review_path]))
audit_name='blueprint/'+data['meta']['sourceAudit'];audit=get(NEW,audit_name)
changed={k for k in after if after[k]!=current[k]}
s['consumerReviews']={k:{'reviewBasis':s['reviews'],'sourceChecks':[copy.deepcopy(audit['activeContracts'][k]['sourceChecks'][0])]} for k in sorted(changed)}
s['directory']='blueprint/evidence/proof-reduction-20261211-b3c/reconciliation-0c2'
s['history']='blueprint/atomic/history/proof-reduction-20261211-b3c-0c2-before.json'
s['entryKey']='proofReduction20261211B3c0c2'
s['layoutReason']='User-authorized proof reduction b3c reconciled on0c2: preserve all current surviving node/panel/area/viewport geometry and every peer mathematical contribution; remove only16 additional reviewed Open deductions; route arrows with unchanged shared geometry.'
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
b,a=ancestors(current),ancestors(after);delta={k:{'removed':sorted(b[k]-a[k]),'added':sorted(a[k]-b[k])} for k in sorted(after) if b[k]!=a[k]}
assert all(set(v['removed'])<=ret and not v['added'] for v in delta.values());assert a['target']|{'target'}==set(after)
assert {k:sum(n['status']==k for n in after.values()) for k in ['proved','open','conditional']}=={'proved':609,'open':24,'conditional':0};assert len(after)==633
assert all(after[k]['status']==current[k]['status'] for k in after)
assert not any(set(v.get(f,[]))&ret for v in bind.values() for f in ['inputs','consumers'])
# Validate the identical unchanged builder's action/witness rules; no publication build.
sys.path.insert(0,str(R/'blueprint'));import build
payload=copy.deepcopy(data);payload['nodes']=[after[n['id']] for n in data['nodes'] if n['id'] in after];build.validate_action_inputs(payload)
e=lambda ns:{(d,k) for k,n in ns.items() for d in n['needs']}
plan={'schema':1,'baseline':NEW,'beforeCounts':s['baselineCounts'],'afterCounts':s['targetCounts'],'beforeEdges':len(e(current)),'afterEdges':len(e(after)),'retired':sorted(ret),'addedOpen':[],'changedConsumers':sorted(changed),'ancestorDeltas':delta,'newActionAncestors':{},'addedEdges':sorted(e(after)-e(current)),'removedEdges':sorted(e(current)-e(after)),'leanCompilationClaimed':False,'statusPromotions':[],'noWrites':True,'missingReviews':[p for p in s['reviews'] if not (R/p).is_file()]}
# Supply current metadata snapshots and hashes for parent inspection only.
files=['blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/atomic/decisions.json','blueprint/atomic/manifest.json','blueprint/math-references.json','blueprint/layout_areas.json','blueprint/frozen.json','blueprint/frozen_layout.json','blueprint/frozen.lock.json',audit_name]
hashes={}
for name in files:
 bs=raw(NEW,name);hashes[name]=sha(bs);p=OUT/'current-snapshot'/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(bs)
peer_removed=sorted(old.keys()-current.keys());peer_changed={k:[f for f in set(old[k])|set(current[k]) if old[k].get(f)!=current[k].get(f)] for k in old.keys()&current.keys() if old[k]!=current[k]}
report={'schema':1,'baseline':NEW,'oldCampaignBaseline':BASE,'peerRemoved':peer_removed,'peerPromoted':[],'overlapRetirements':sorted(set(oldspec['retirements'])-ret),'additionalRetirements':sorted(ret),'additionalOpenDecrease':16,'conflicts':conflicts,'peerChangedFields':peer_changed,'currentMetadataSha256':hashes,'unchangedNodeIdentitiesStatusesWitnessesConditions':all(all(after[k].get(f)==current[k].get(f) for f in ['id','title','status','group','witnesses','conditionalOn']) for k in after),'allSurvivingAncestorsPreserved':True,'onlyNewRetirementsLost':True,'peerMetaOtherThanDerivedBindingsPreserved':True,'sourcePromotionDropped':True,'incomingCompositionPreglueEquationAndBubbleRetirementsPreserved':True,'note':'This is a graph/data reconciliation proposal only. Actual overlapping current evidence is reported verbatim; peer text is retained pending root stringmerge. Deleted equation-passage and bubble-extraction actions remain absent, not restored. Final root evidence-only merge should not change graph deltas.'}
for name,val in [('spec.json',s),('plan.json',plan),('reconciliation.json',report),('conflicts.json',conflicts),('expected-ancestor-deltas.json',delta)]:
 (OUT/name).write_text(json.dumps(val,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'counts':s['targetCounts'],'edges':[plan['beforeEdges'],plan['afterEdges']],'retirements':len(ret),'changedConsumers':len(changed),'ancestorDeltas':len(delta),'conflicts':[(v['node'],v['field']) for v in conflicts],'onlyReviewMissing':plan['missingReviews']},indent=2))
