#!/usr/bin/env python3
"""Reconstruct the exact pre-offline applicability JSON; never accept a changed byte."""
import argparse
import hashlib
import json
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--repo", type=Path, default=Path.cwd())
parser.add_argument("--output", type=Path, required=True)
args = parser.parse_args()
repo, out = args.repo.resolve(), args.output
inv=json.loads((repo/'docs/validation/native-interior-charts-d032/audit-inventory-d032.json').read_text())
roots=['JainFirst.Pairwise.NativeBaseStageOriginalPacket','JainFirst.Unconditional.StageRegularity.Main.AllStrips']+inv['implementation_origins']
symbols=['RetainedJointOriginalDiscW','FaceConformalW1p','faceConformalMeasure','ordinaryMeasured','ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face']
cache={}; import_ambiguities=[]
def source(m):
 if m not in cache:
  p=repo/Path(*m.split('.')).with_suffix('.lean'); raw=p.read_bytes();t=raw.decode()
  ims=[]
  for line_no,line in enumerate(t.splitlines(),1):
   x=re.match(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)(.*)$',line)
   if x:
    tail=x.group(2).strip()
    if tail and not tail.startswith('--'):import_ambiguities.append([m,line_no,tail])
    if x.group(1).startswith('JainFirst.'):ims.append(x.group(1))
  cache[m]=(hashlib.sha256(raw).hexdigest(),ims,[s for s in symbols if s in t])
 return cache[m]
def closure(root):
 seen=set();todo=[root]
 while todo:
  m=todo.pop()
  if m in seen:continue
  seen.add(m);todo.extend(source(m)[1])
 return seen
def digest_map(mods):return hashlib.sha256(json.dumps({m:source(m)[0] for m in sorted(mods)},sort_keys=True,separators=(',',':')).encode()).hexdigest()
results={};union=set()
for root in roots:
 c=closure(root)
 results[root]={'project_modules':len(c),'source_map_sha256':digest_map(c),'disc_nonlinear_modules':sorted(m for m in c if m.startswith('JainFirst.Unconditional.DiscNonlinear.')),'symbol_hits':{s:sorted(m for m in c if s in source(m)[2]) for s in symbols}}
 if root in inv['implementation_origins']:union|=c
if import_ambiguities:raise RuntimeError('Unparsed import tails: '+repr(import_ambiguities[:8]))
checks={
 'peer_review':(repo/'docs/validation/continuation-recovered-index-9cb29c/disc-norm-review.md','655d46b4f700e1875f269519a975ced74f587599','docs/validation/continuation-recovered-index-9cb29c/disc-norm-review.md'),
 'peer_obstruction':(repo/'JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean','4be10f6aadda010774e18843d90265c632be42a6','JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean')}
refs={}
for name,(p,gitsha,rel) in checks.items():
 raw=p.read_bytes();actual=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
 if actual!=gitsha:raise RuntimeError('Peer fetched/local bytes differ: '+name)
 refs[name]={'path':rel,'git_blob_sha1':gitsha,'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'commit':'3b140f25c19b00b2156d21ca736dd4842cf9663c'}
critical=['JainFirst/Pairwise/NativeBaseStageOriginalPacket.lean','JainFirst/Unconditional/StageRegularity/Main/AllStrips.lean','JainFirst/NativeInterface/V2/Strips.lean','JainFirst/Pairwise/TrineSpatialOffCenterRegularity.lean','JainFirst/Pairwise/TrineHeightGluingInverse.lean','JainFirst/Pairwise/TrineHeightGluingFiniteFamily.lean','JainFirst/Pairwise/TrineHeightGluingSplicedFinite.lean','JainFirst/Pairwise/TrineHeightGluingSplicedSource.lean','JainFirst/Unconditional/NativeInteriorCharts/RetainedTrineChart.lean','JainFirst/Unconditional/NativeInteriorCharts/RetainedTrineStratum.lean','JainFirst/Unconditional/NativeInteriorCharts/ProperSlice.lean','JainFirst/Unconditional/NativeInteriorCharts/ChartIndex.lean','JainFirst/Unconditional/NativeInteriorCharts/Selected.lean','JainFirst/Unconditional/SelectedWeight/Interfaces.lean','JainFirst/Pairwise/NativeBaseStageRetainedInverseWeight.lean','JainFirst/Pairwise/NativeBaseStageRetainedProductChoice.lean','paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex']
report={'schema':'native-interior-disc-norm-applicability-d032/v1','scope':'Read-only source/dependency and original-premise review; no Lean compilation, peer action claim, mathematical-source change, or blueprint status change.','verdict':'The stated ordinary measured-disc uniform inverse obstruction does not apply to the hypotheses or derivative models used by these interior-chart proofs.','implementation_origin_count':18,'implementation_source_union_count':len(union),'implementation_source_union_sha256':digest_map(union),'import_ambiguities':import_ambiguities,'peer_sources':refs,'roots':results,'critical_source_sha256':{p:hashlib.sha256((repo/p).read_bytes()).hexdigest() for p in critical},'mathematical_limits':['AllStripsRegular asserts onto linearizations at each fixed strip, without an inverse norm bound uniform over a disc degeneration.','OriginalLocalPacket retains a trine strip-gluing family with uniform StripLp-to-StripW1p inverse estimates. It does not assert the contradicted FaceConformalW1p-to-measured-Lp disc estimate.','The interior proof directly projects pair/end/decay and off-center onto data; the whole packet remains retained, with no hypothesis weakening.','This source review is separate from pending fresh compiler and exhaustive audit acceptance. The action stays Open; its original trine-compactness-selection dependency is retained.']}
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
expected='dbce3ae03daf4cd41ac24df432a19c8863e29d015581e6b4a4461221e4d0745e'
if len(raw)!=14114 or hashlib.sha256(raw).hexdigest()!=expected:
 raise RuntimeError("Reconstruction does not match the exact pre-offline original")
if out.exists():
 raise RuntimeError("Refusing to overwrite an existing recovery output")
out.parent.mkdir(parents=True,exist_ok=True)
out.write_bytes(raw)
print(json.dumps({'exact_original_recovered':True,'bytes':len(raw),'sha256':expected}))
