#!/usr/bin/env python3
"""One-run bounded provider ZIP/checkpoint verifier; never restores a cache."""
import collections, hashlib, io, json, os, re, struct, tarfile, time, zipfile, zlib
from pathlib import Path, PurePosixPath
HERE=Path(__file__).resolve().parent
TEMP=Path("/private/tmp/compact-escape-hosted-48524277770-attempt1")
FINAL=TEMP/"provider-artifact.zip";PENDING=TEMP/"provider-artifact.zip.pending"
ZIP_SIZE=2555689044;ZIP_SHA="bb767abbd0770333bd6f3e848496a1ad1a3f20d8cd35a4f11d26967e885e99eb"
INNER_SIZE=2555688686;INNER_SHA="59ce368dbbb6dc2c6e5b77ca0014360c52bd5c631224e53af6fc3eca6e3d0515"
PRODUCER="818bc7a947782ee0f68fa9088523a7cf434eecb2";HEAD="8e342f9580bfc4bb190da0c334ca77a512af7f0f"
RUN="1796899554105920714";PREFIX="runs/"+RUN+"/";ABI="46bc52e7df9951794fac271d46a5013a"
ROOTS=["JainFirst.Analysis.CompactEscape","JainFirst.Analysis.CompactEscapeAudit"]
CAP=128*1024**2
sha=lambda b:hashlib.sha256(b).hexdigest()
def enc(j):return (json.dumps(j,ensure_ascii=False,indent=2)+"\n").encode()
def load(p):return json.loads(p.read_bytes())
def unique_pairs(pairs):
 d={}
 for k,v in pairs:
  if k in d:raise ValueError("Duplicate JSON key")
  d[k]=v
 return d
class GrowingInner:
 def __init__(self):
  self.file=(FINAL if FINAL.exists() else PENDING).open("rb");h=self.file.read(30);v=struct.unpack("<IHHHHHIIIHH",h)
  assert v[0]==0x04034b50 and v[3]==0
  name=self.file.read(v[-2]);self.file.read(v[-1]);assert name==b"checkpoint.tar.gz" and self.file.tell()==47
  self.remaining=INNER_SIZE;self.hash=hashlib.sha256();self.crc=0;self.stalled=time.monotonic()
 def read(self,n=-1):
  target=self.remaining if n<0 else min(n,self.remaining)
  chunks=[];have=0
  while have<target:
   data=self.file.read(target-have)
   if data:
    chunks.append(data);have+=len(data);self.remaining-=len(data);self.hash.update(data);self.crc=zlib.crc32(data,self.crc);self.stalled=time.monotonic()
   else:
    if time.monotonic()-self.stalled>900:raise TimeoutError("Provider stream stopped growing for15minutes")
    if FINAL.exists():raise ValueError("Verified ZIP unexpectedly ends inside checkpoint")
    time.sleep(.2)
  return b"".join(chunks)
reader=GrowingInner();seen=set();verified={};selected_bytes=0;total_bytes=0;start=time.time();marker=None;expected=None
with tarfile.open(fileobj=reader,mode="r|gz") as tf:
 for member in tf:
  name=member.name;path=PurePosixPath(name)
  assert str(path)==name and not path.is_absolute() and '..' not in path.parts and '\\' not in name and name not in seen
  assert member.isfile() and 0<=member.size<=1024**3
  seen.add(name)
  if len(seen)==1:
   assert name=="checkpoint.json" and member.size<64*1024**2
   data=tf.extractfile(member).read();marker=json.loads(data,object_pairs_hook=unique_pairs);expected=marker["files_sha256"]
   assert marker["schema"]=="jain-lean-checkpoint-v1" and marker["source_commit"]==PRODUCER and marker["acceptance"]=="cache-and-progress-only"
   assert marker["identity"]["platform"]=="Linux" and marker["identity"]["architecture"]=="x86_64"
   assert hashlib.sha256(json.dumps(marker["identity"],sort_keys=True).encode()).hexdigest()[:32]==ABI
   assert marker["producer"]=={"GITHUB_REPOSITORY":"gexahedron/unit-vector-flows-lean","GITHUB_RUN_ID":"48524277770","GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW_SHA":PRODUCER,"GITHUB_EVENT_NAME":"pull_request","GITHUB_SHA":PRODUCER}
   assert len(expected)==77597 and all(re.fullmatch(r"[0-9a-f]{64}",h) for h in expected.values())
   for p in expected:
    assert p.startswith("cache/"+ABI+"/") or p.startswith(PREFIX)
    q=PurePosixPath(p);assert str(q)==p and not q.is_absolute() and '..' not in q.parts and '\\' not in p
   dest=HERE/"checkpoint/checkpoint.json";dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);selected_bytes+=len(data)
   continue
  assert name in expected
  keep=name.startswith(PREFIX)
  if keep:assert member.size<16*1024**2
  h=hashlib.sha256();data_parts=[] if keep else None;stream=tf.extractfile(member);read=0
  while True:
   data=stream.read(1024*1024)
   if not data:break
   h.update(data);read+=len(data)
   if keep:data_parts.append(data)
  assert read==member.size and h.hexdigest()==expected[name]
  total_bytes+=read;assert total_bytes<=64*1024**3
  verified[name]={"sha256":h.hexdigest(),"bytes":read}
  if keep:
   data=b"".join(data_parts);selected_bytes+=len(data);assert selected_bytes<CAP
   dest=HERE/"checkpoint"/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
  if len(verified)%4096==0:print(json.dumps({"verified_members":len(verified),"total":len(expected),"streamed_unpacked_bytes":total_bytes,"selected_bytes":selected_bytes,"elapsed_seconds":round(time.time()-start,1)}),flush=True)
assert set(verified)==set(expected) and seen==set(expected)|{"checkpoint.json"}
while reader.remaining:reader.read(min(reader.remaining,4*1024**2))
assert reader.hash.hexdigest()==INNER_SHA
# Await the downloader's size/digest-verified rename, without another download.
wait=time.monotonic()
while not FINAL.exists():
 assert time.monotonic()-wait<900;time.sleep(.2)
assert FINAL.stat().st_size==ZIP_SIZE
zsha=hashlib.sha256()
with FINAL.open("rb") as f:
 for data in iter(lambda:f.read(4*1024**2),b""):zsha.update(data)
assert zsha.hexdigest()==ZIP_SHA
with zipfile.ZipFile(FINAL) as z:
 members=z.infolist();assert len(members)==2 and {m.filename for m in members}=={"checkpoint.tar.gz","checkpoint.sha256"}
 assert all(not m.is_dir() and m.compress_type==zipfile.ZIP_STORED and not (m.flag_bits&1) for m in members)
 inner=z.getinfo("checkpoint.tar.gz");assert inner.header_offset==0 and inner.file_size==INNER_SIZE and inner.compress_size==INNER_SIZE and inner.CRC==reader.crc
 check=z.read("checkpoint.sha256");assert check.decode().split()==[INNER_SHA,"checkpoint.tar.gz"]
 (HERE/"checkpoint/checkpoint.sha256").write_bytes(check)
# Actual selected fresh checks.
run=HERE/"checkpoint"/PREFIX;plan=load(run/"plan.json");summary=load(run/"summary.json");results=load(run/"strict-results.json");inherited=load(run/"strict-inherited.json")
assert plan["source_commit"]==PRODUCER and plan["roots"]==ROOTS and plan["audits"]==[ROOTS[1]] and not plan["whole_project"] and plan["action"]=="generic-topology--escape-from-unique-limits"
assert plan["source_sha256"]=={ROOTS[0]:"5c8201a5b8b3e91e79dd2ebe56ae2f13124998328fd36edbc8a451cf6cea32ae",ROOTS[1]:"e685d176c945af5950d50f7c6d0eff3066222495fbf5f032047e2a87287a4690"}
assert summary["plan"]==plan and summary["identity"]==marker["identity"] and summary["exit_code"]==0 and summary["status"]=="strict-roots-passed-review-required" and summary["acceptance"]=="none"
assert inherited["owned_roots"]==ROOTS and inherited["borrowed"]=={} and inherited["inputs_stable"]
records=results["records"];assert [x["module"] for x in records]==ROOTS
expected_outputs={};inputs={}
for row in records:
 assert row["status"]=="passed" and row["exit_code"]==0 and row["inputs_stable"] and row["source_sha256"]==plan["source_sha256"][row["module"]]
 assert row["compiler_sha256"]==marker["identity"]["compiler_sha256"]
 assert all(v in row["compiler_command"] for v in ["-DwarningAsError=true","-j1","-M10000"])
 assert len(row["outputs_sha256"])==6
 log="logs/"+row["module"]+".log";assert sha((run/log).read_bytes())==row["log_sha256"]
 for p,h in row["outputs_sha256"].items():
  assert verified[PREFIX+p]["sha256"]==h and sha((run/p).read_bytes())==h;expected_outputs[p]=h
 inputs.update(row["imports_sha256"])
assert len(expected_outputs)==12
actual_strict={p[len(PREFIX):] for p in verified if p.startswith(PREFIX+"strict/")};assert actual_strict==set(expected_outputs)
for p,h in records[0]["outputs_sha256"].items():
 actual_source=next(k for k in records[1]["imports_sha256"] if k.endswith("/.lean-ci/"+PREFIX+p))
 assert records[1]["imports_sha256"][actual_source]==h
lookup=collections.defaultdict(list)
for p,row in verified.items():lookup[row["sha256"]].append(p)
input_roles={}
for p,h in sorted(inputs.items()):
 matches=lookup.get(h,[])
 role="fresh-owned-output" if "/.lean-ci/"+PREFIX+"strict/" in p else "official-toolchain-distribution" if "/.elan/toolchains/" in p else "official-mathlib-cache-component"
 auxiliary=p.endswith((".hash",".trace"))
 input_roles[p]={"sha256":h,"role":role,"auxiliary_recipe_metadata_not_kernel_input":auxiliary,"independently_verified_checkpoint_byte_matches":matches}
# Preserve complete verified inventory; data/cache bytes themselves are never unpacked.
(HERE/"verified-checkpoint-file-inventory.json").write_bytes(enc(verified))
(HERE/"actual-import-input-roles.json").write_bytes(enc(input_roles))
result={"status":"PASS_PROVIDER_ZIP_AND_COMPLETE_CHECKPOINT_STREAM","run":48524277770,"attempt":1,"job":149074769662,"artifact_id":16398398050,"artifact_zip":{"path":str(FINAL),"bytes":ZIP_SIZE,"sha256":ZIP_SHA},"inner_archive":{"bytes":INNER_SIZE,"sha256":INNER_SHA,"crc32":reader.crc},"checkpoint_metadata_sha256":sha((HERE/"checkpoint/checkpoint.json").read_bytes()),"inventoried_files_verified":len(verified),"unpacked_bytes_streamed_not_materialized":total_bytes,"selected_bytes_materialized":selected_bytes,"actual_plan_source_commit":PRODUCER,"contribution_source_commit":HEAD,"actual_workflow_commit":marker["producer"]["GITHUB_WORKFLOW_SHA"],"identity":marker["identity"],"strict_roots":ROOTS,"owned_fresh_companions_verified":12,"recorded_direct_input_files":len(inputs),"direct_inputs_with_checkpoint_byte_matches":sum(bool(v["independently_verified_checkpoint_byte_matches"]) for v in input_roles.values()),"nonowned_Jain_borrowed":[],"all_original_metadata_acceptance_labels_preserved":True,"cache_or_checkpoint_restored":False,"inventory_sha256":sha((HERE/"verified-checkpoint-file-inventory.json").read_bytes()),"selected_run":"checkpoint/"+PREFIX,"local_review_unchanged_pending_final_check":True}
(HERE/"checkpoint-stream-review.json").write_bytes(enc(result))
assert sum(p.stat().st_size for p in HERE.rglob("*") if p.is_file())<CAP
print(json.dumps(result,indent=2),flush=True)
