#!/usr/bin/env python3
"""Independent read-only graph check for two exact prerequisite substitutions."""
import collections,copy,hashlib,json,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[5]
BASE='1d8a17ec916043f8c7684540c8d99a6339b47725'
REMOVED={'continuation-homotopies--parameter-compactification','continuation-analysis--parameter-chart-cover'}
raw=subprocess.check_output(['git','show',BASE+':blueprint/milestones.json'],cwd=ROOT)
data=json.loads(raw);before={n['id']:n for n in data['nodes']}
assert all(before[k]['status']=='open' for k in REMOVED)
replacements={k:before[k]['needs'] for k in REMOVED}
def expansion(k):
 return [x for d in replacements[k] for x in expansion(d)] if k in REMOVED else [k]
after={}
for k,n in before.items():
 if k in REMOVED:continue
 m=copy.deepcopy(n);m['needs']=list(dict.fromkeys(x for d in n['needs'] for x in expansion(d)));after[k]=m

def ancestry(nodes):
 memo={};active=set()
 def visit(k):
  assert k in nodes and k not in active,(k,active)
  if k not in memo:
   active.add(k);result=set(nodes[k]['needs'])
   for d in nodes[k]['needs']:result.update(visit(d))
   active.remove(k);memo[k]=result
  return memo[k]
 for k in nodes:visit(k)
 return memo
A=ancestry(before);B=ancestry(after);root=data['meta']['proofRoot']
assert A[root]|{root}==before.keys()
assert B[root]|{root}==after.keys()
assert all(A[k]-REMOVED<=B[k] for k in after)
assert not any(c['node'] in REMOVED for n in after.values() for c in n.get('conditionalOn',[]))
producer_ids=['continuation-homotopies--parameter-convergence-topology','continuation-analysis--parameter-sections','continuation-analysis--native-local-zeros']
assert all(before[k]==after[k] for k in producer_ids)
report={'baseCommit':BASE,'baselineMilestonesSha256':hashlib.sha256(raw).hexdigest(),'removedOpen':sorted(REMOVED),'newActions':[],'beforeCounts':dict(collections.Counter(n['status'] for n in before.values())),'afterCounts':dict(collections.Counter(n['status'] for n in after.values())),'beforeNodes':len(before),'afterNodes':len(after),'oldSurvivingPrerequisitesPreserved':True,'targetClosureAndDag':True,'originalProducerRecordsUnchanged':producer_ids,'conditionalReferencesIntact':True,'compactificationDirectConsumers':[n['id'] for n in before.values() if 'continuation-homotopies--parameter-compactification' in n['needs']],'chartCoverDirectConsumers':[n['id'] for n in before.values() if 'continuation-analysis--parameter-chart-cover' in n['needs']],'scope':'Read-only exact prerequisite expansion on baseline Git JSON; no mathematical truth or new compilation is inferred from this graph check.'}
Path(__file__).with_name('verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
