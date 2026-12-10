#!/usr/bin/env python3
"""Independent immutable-baseline graph audit for inverse-scope retirement.

This does not run the author's migration and writes only this referee's output.
It simulates one deletion, expands all original prerequisites at both consumers,
then removes redundant direct arrows at those two consumers. It checks every
prior surviving ancestor, exact target closure, statuses and acyclicity.
"""
import collections,copy,hashlib,json,subprocess
from pathlib import Path
BASE='1d8a17ec916043f8c7684540c8d99a6339b47725'
ROOT=Path(__file__).resolve().parents[5]
HERE=Path(__file__).resolve().parent
raw=subprocess.check_output(['git','show',BASE+':blueprint/milestones.json'],cwd=ROOT)
A={n['id']:n for n in json.loads(raw)['nodes']}
N=copy.deepcopy(A);retired='uniform-right-inverse'
assert A[retired]['status']=='open'
consumers=[k for k,n in A.items() if retired in n['needs']]
assert set(consumers)=={'face-pregluing--disc-slice-inverse','face-pregluing--disc-corrections'}
replacements=A[retired]['needs'][:]
del N[retired]
for k in consumers:
 N[k]['needs']=list(dict.fromkeys(x for d in N[k]['needs'] for x in (replacements if d==retired else [d])))
def all_ancestors(D):
 memo={};active=set()
 def f(k):
  assert k in D and k not in active,('cycle or dangling reference',k)
  if k in memo:return memo[k]
  active.add(k);out=set(D[k]['needs'])
  for x in D[k]['needs']:out.update(f(x))
  active.remove(k);memo[k]=out;return out
 for k in D:f(k)
 return memo
old_anc=all_ancestors(A);mid=all_ancestors(N)
for k in consumers:
 ds=N[k]['needs'];N[k]['needs']=[x for x in ds if not any(x in mid[y] for y in ds if y!=x)]
new_anc=all_ancestors(N)
assert new_anc['target']|{'target'}==N.keys()
assert all(old_anc[k]-{retired} <= new_anc[k] for k in N)
counts=dict(collections.Counter(n['status'] for n in N.values()))
assert counts=={'proved':615,'open':145,'conditional':10}
assert all(N[k]['status']==A[k]['status'] for k in N)
paths=[
 'JainFirst/Unconditional/Gluing/SliceCoverage.lean',
 'JainFirst/Unconditional/DiscRightInverse/Canonical.lean',
 'JainFirst/Unconditional/DiscRightInverse/Selection.lean',
 'JainFirst/Unconditional/DiscCollarPreglueCloseness/OriginalConvergence.lean',
 'JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperApplication.lean',
 'JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean',
 'JainFirst/Unconditional/DiscNonlinear/RetainedNativeDiscMeasuredOperator.lean',
 'JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscW.lean',
 'JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWExistenceWithDomains.lean',
 'JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWMeasuredSourceBallRemainder.lean',
 'JainFirst/Unconditional/Polygon/Close/SliceValueClose.lean',
 'JainFirst/Unconditional/StageGluing/Nonlinear/ConsumerFit.lean']
out={'verdict':'PASS for one-node structural pruning only','baseline':BASE,
 'baselineMilestonesSha256':hashlib.sha256(raw).hexdigest(),
 'removedOpen':[retired],'newActions':[],'survivingStatusChanges':[],
 'countsBefore':dict(collections.Counter(n['status'] for n in A.values())),
 'countsAfter':counts,'nodesAfter':len(N),
 'edgesBefore':sum(len(n['needs']) for n in A.values()),
 'edgesAfter':sum(len(n['needs']) for n in N.values()),
 'expandedInputs':replacements,'rewiredConsumers':{k:N[k]['needs'] for k in consumers},
 'allPriorSurvivingAncestorsPreserved':True,'exactTargetClosure':True,'acyclic':True,
 'citedSourceSha256':{f:hashlib.sha256((ROOT/f).read_bytes()).hexdigest() for f in paths},
 'limits':'No migration, proof completion, source compilation, artifact acceptance or norm repair claimed.'}
(HERE/'verification.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='citedSourceSha256'},indent=2))
