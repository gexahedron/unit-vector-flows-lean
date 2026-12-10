#!/usr/bin/env python3
"""Read-only additive-peer/index preservation check; no artifact blobs opened."""
import collections, hashlib, json, subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parents[5];HERE=Path(__file__).resolve().parent
BASE="82ac107abaf37ef4eb8740863f12d5bd90cf1bfd"
PEER="57900090806fc390bb84298dbe5ea437a659ea89"
SAVED=Path("/private/tmp/jain-proper-ray-staged-tree-before-peer-20261210.txt")
def git(*args):return subprocess.check_output(["git",*args],cwd=ROOT)
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(j):return (json.dumps(j,ensure_ascii=False,indent=2)+"\n").encode()
def objoid(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def tree(ref):
 out={}
 for row in git("ls-tree","-r","-z",ref).split(b"\0"):
  if not row:continue
  left,path=row.split(b"\t",1);mode,kind,oid=left.decode().split();out[path.decode()]={"mode":mode,"type":kind,"oid":oid}
 return out
def index():
 out={}
 for row in git("ls-files","--stage","-z").split(b"\0"):
  if not row:continue
  left,path=row.split(b"\t",1);mode,oid,stage=left.decode().split();assert stage=="0"
  out[path.decode()]={"mode":mode,"type":"commit" if mode=="160000" else "blob","oid":oid}
 return out
def tree_oid(entries):
 trie={}
 for path,row in entries.items():
  q=trie;parts=path.split("/")
  for n in parts[:-1]:q=q.setdefault(n,{})
  q[parts[-1]]=row
 def digest(q):
  entries=[]
  for name,row in q.items():
   directory="oid" not in row
   mode="40000" if directory else row["mode"]
   oid=digest(row) if directory else row["oid"]
   entries.append((name.encode()+(b"/" if directory else b""),mode.encode()+b" "+name.encode()+b"\0"+bytes.fromhex(oid)))
  payload=b"".join(v for _,v in sorted(entries))
  return hashlib.sha1(b"tree "+str(len(payload)).encode()+b"\0"+payload).hexdigest()
 return digest(trie)
PRE=SAVED.read_text().strip();assert len(PRE)==40
assert git("rev-parse","HEAD").decode().strip()==PEER
b,h,pre,idx=tree(BASE),tree(PEER),tree(PRE),index()
for ref,entries in [(BASE,b),(PEER,h),(PRE,pre)]:assert tree_oid(entries)==git("rev-parse",ref+"^{tree}").decode().strip()
added={p:h[p] for p in set(h)-set(b)}
assert len(added)==376 and not (set(b)-set(h))
assert all(h[p]==row for p,row in b.items())
overlay={p:pre.get(p) for p in set(b)|set(pre) if b.get(p)!=pre.get(p)}
assert len(overlay)==84 and not (set(added)&set(overlay))
expected=dict(h)
for p,row in overlay.items():
 if row is None:expected.pop(p,None)
 else:expected[p]=row
assert idx==expected
assert all(idx[p]==row for p,row in added.items())
assert all(idx[p]==row for p,row in b.items() if p not in overlay)
worktree={}
for p,row in overlay.items():
 assert row is not None and row["type"]=="blob"
 data=(ROOT/p).read_bytes();assert objoid(data)==row["oid"]
 worktree[p]={**row,"sha256":sha(data),"bytes":len(data)}
# No owned source, paper, build config or production-controller overlay.
def protected(p):
 return p.endswith((".lean",".tex",".bib")) or p.startswith(("JainFirst/","TauCeti/","Mathlib/","tools/lean/","ci/",".github/","paper/","manuscript/")) or p in {"lean-toolchain","lakefile.lean","lakefile.toml","lake-manifest.json"}
assert not [p for p in overlay if protected(p)]
lean={p:row for p,row in added.items() if p.endswith(".lean")};assert len(lean)==11
new_source={}
for p,row in sorted(lean.items()):
 data=(ROOT/p).read_bytes();assert objoid(data)==row["oid"]
 new_source[p]={**row,"sha256":sha(data),"bytes":len(data)}
# Bind the previous 46-check outcome and all its frozen canonical JSON inputs.
f=ROOT/"docs/research/proper-ray-native-simplification-20261210/agents/final-preservation"
final=json.loads((f/"final-summary.json").read_bytes());v=json.loads((f/"verification.json").read_bytes());cfg=json.loads((f/"reviewed-config.json").read_bytes())
assert final["verdict"]=="PASS" and final["checks"]==46 and final["failed_checks"]==0
assert v["pass"] and len(v["checks"])==46 and all(x["pass"] for x in v["checks"])
assert sha((f/"verification.json").read_bytes())==final["verification_sha256"]
assert sha((f/"reviewed-config.json").read_bytes())==final["configuration_sha256"]
assert sha((f/"reviewed-mathematical-config.json").read_bytes())==final["frozen_mathematical_config_sha256"]
assert sha((f/"verify.py").read_bytes())==final["checker_sha256"]
assert sha((f/"report.md").read_bytes())==final["report_sha256"]
canonical=["blueprint/milestones.json","blueprint/atomic/catalogue.json","blueprint/atomic/decisions.json","blueprint/math-references.json","blueprint/evidence/complete-source-audit.json","blueprint/atomic/history/proper-ray-native-simplification-20261210-before.json","blueprint/frozen.json","blueprint/frozen_layout.json","blueprint/layout_areas.json","blueprint/atomic/manifest.json","blueprint/frozen.lock.json"]
canonical_checks={}
for p in canonical:
 data=(ROOT/p).read_bytes();assert sha(data)==cfg["candidate_sha256"][p]
 assert idx[p]==pre[p] and objoid(data)==pre[p]["oid"]
 canonical_checks[p]={"sha256":sha(data),"git_oid":pre[p]["oid"]}
rendered={}
for p in ["blueprint/index.html","blueprint/dependency_graph.svg","blueprint/archived.html"]:
 data=(ROOT/p).read_bytes();assert idx[p]==pre[p] and objoid(data)==pre[p]["oid"]
 rendered[p]={"sha256":sha(data),"git_oid":pre[p]["oid"]}
source_audit="blueprint/evidence/complete-source-audit.json"
a0=json.loads(git("show",BASE+":"+source_audit));a=json.loads((ROOT/source_audit).read_bytes())
p0=a0["sourceSha256"];pins=a["sourceSha256"]
assert len(p0)==3157 and all(pins.get(p)==v for p,v in p0.items())
cg="JainFirst/Unconditional/Gluing/CollarGluing.lean";cgpin="7b639bb714e131ae2e7c0a67d27875668a7b8f5b67e13267ba46e0d10e29b95b"
assert set(pins)-set(p0)=={cg} and pins[cg]==cgpin
assert sha((ROOT/cg).read_bytes())==cgpin and b[cg]==h[cg]==idx[cg]
assert a["checkedConditionalProperties"]==a0["checkedConditionalProperties"]
old_nodes={n["id"]:n for n in json.loads(git("show",BASE+":blueprint/milestones.json"))["nodes"]}
nodes=json.loads((ROOT/"blueprint/milestones.json").read_bytes())["nodes"];by={n["id"]:n for n in nodes}
conds={i:n for i,n in old_nodes.items() if n["status"]=="conditional"};assert len(conds)==9 and all(by[i]==n for i,n in conds.items())
counts=dict(collections.Counter(n["status"] for n in nodes));edges=sum(len(n.get("needs",[])) for n in nodes)
assert len(nodes)==748 and counts=={"proved":610,"open":129,"conditional":9} and edges==2022
assert "continuation-analysis--parameter-chart-cover" not in by
assert not a["properRayNativeSimplification20261210"]["newTheoremOrCompilerAcceptance"]
assert index()==idx and git("rev-parse","HEAD").decode().strip()==PEER
inventory={"baseline":BASE,"peer_parent":PEER,"saved_prepeer_index_tree":PRE,"peer_additions":dict(sorted(added.items())),"approved_prepeer_overlay":dict(sorted(worktree.items())),"new_peer_lean_source_bytes":new_source}
(HERE/"peer-and-overlay-entries.json").write_bytes(enc(inventory))
result={"schema":"proper-ray-additive-peer-preservation/v1","reviewer":"/root/trine_artifact_review","verdict":"PASS_ADDITIVE_PEER_INTEGRATION_PRESERVATION_ONLY","baseline":BASE,"new_peer_parent":PEER,"saved_prepeer_index_tree":PRE,"actual_index_tree_computed_without_git_mutation":tree_oid(idx),"formula":"I_after = T_57900090 overlaid with the exact 84 reviewed I_before versus T_82ac107a entries; the 376 additive peer entries are disjoint from that overlay.","base_entries":len(b),"peer_parent_entries":len(h),"current_index_entries":len(idx),"peer_additions":len(added),"peer_modified_old_entries":0,"peer_removed_old_entries":0,"peer_overlay_path_overlap":[],"approved_staged_overlay_entries_preserved":len(overlay),"approved_staged_worktree_bytes_preserved":True,"all_peer_oid_modes_types_preserved":True,"old_main_nonoverlay_oid_modes_types_preserved":True,"all_11_canonical_json_frozen_pins":canonical_checks,"rendered_prepeer_oid_and_worktree_bytes_preserved":rendered,"original_46_checks_preserved_by_exact_input_and_rendered_byte_identity":True,"original_verification_sha256":sha((f/"verification.json").read_bytes()),"original_final_summary_sha256":sha((f/"final-summary.json").read_bytes()),"frozen_mathematical_config_sha256":sha((f/"reviewed-mathematical-config.json").read_bytes()),"old_source_pins_preserved":len(p0),"only_existing_CollarGluing_source_pin_addition":{cg:cgpin},"conditional_full_records_and_guards_preserved":len(conds),"graph_nodes":len(nodes),"graph_statuses":counts,"graph_edges":edges,"source_paper_config_controller_overlay":[],"new_peer_lean_files_hashed":len(new_source),"retired_peer_action_not_reactivated":"continuation-analysis--parameter-chart-cover","new_proof_qualification":False,"new_status_or_count_credit":False,"large_artifact_payloads_read_or_reaudited":False,"inventory_sha256":sha((HERE/"peer-and-overlay-entries.json").read_bytes()),"operations":"Read Git tree/index OIDs/modes/types, 84 owned staged working files, small canonical JSON and 11 additive Lean sources; write only owned peer-integration reports. No Git mutation, artifact-chunk read, proof requalification, build, Lean, network or consultation."}
(HERE/"review.json").write_bytes(enc(result))
print(json.dumps({k:result[k] for k in ["verdict","peer_additions","approved_staged_overlay_entries_preserved","actual_index_tree_computed_without_git_mutation","graph_nodes","graph_statuses","graph_edges"]},indent=2))
