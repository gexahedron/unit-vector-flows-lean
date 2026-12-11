#!/usr/bin/env python3
"""Supply exact main/history inputs and run the unmodified candidate builder.

This verifies blueprint consistency only. All runtime acceptance markers stay
pending; no repository file, ref, index or publication is changed.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--repo",required=True,type=Path)
p.add_argument("--draft-root",required=True,type=Path)
a=p.parse_args()
REPO,ROOT=a.repo.resolve(),a.draft_root.resolve()
assert not ROOT.is_relative_to(REPO)
BASE,OUT=ROOT/"baseline",ROOT/"candidate"
proposal=json.loads((ROOT/"proposal.json").read_text())
MAIN=proposal["baseline"]


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()


def dump(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(value,ensure_ascii=False,indent=2)+"\n")


entries=subprocess.check_output(["git","ls-tree","-r","-z",MAIN],cwd=REPO)
blobs={}
for entry in entries.split(b"\0"):
    if entry:
        head,name=entry.split(b"\t",1)
        _,kind,oid=head.decode().split()
        if kind=="blob":blobs[name.decode()]=oid
reader=subprocess.Popen(["git","cat-file","--batch"],cwd=REPO,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
written=[]


def get_main(name):
    expected=blobs[name]
    for existing in (BASE/name,REPO/name):
        if existing.is_file():
            raw=existing.read_bytes()
            if blob(raw)==expected:return raw
    reader.stdin.write((expected+"\n").encode());reader.stdin.flush()
    header=reader.stdout.readline().decode().strip().split()
    assert len(header)==3 and header[0]==expected and header[1]=="blob",header
    raw=reader.stdout.read(int(header[2]));assert reader.stdout.read(1)==b"\n"
    assert blob(raw)==expected
    return raw


def main_file(name):
    dst=OUT/name
    if dst.exists():return
    raw=get_main(name);dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(raw);written.append(name)
    if len(written)%500==0:print(f"Materialized {len(written)} exact main inputs",flush=True)


manifest=json.loads((OUT/"blueprint/atomic/manifest.json").read_text())
required={"blueprint/atomic/before-milestones.json","blueprint/atomic/before-math-references.json",
    "blueprint/atomic/coverage.json","blueprint/pruning/catalogue.json","blueprint/pruning/catalogue-math-references.json",
    "blueprint/pruning/decisions.json","blueprint/pruning/manifest.json","blueprint/archived.json","blueprint/archive_template.html"}
required.update("blueprint/"+name for name in manifest["preserved"])
for name in sorted(required):main_file(name)
pruning=json.loads((OUT/"blueprint/pruning/manifest.json").read_text())
required.update("blueprint/pruning/"+name for name in pruning["before"])
for name in sorted(required):main_file(name)
for name in ["blueprint/atomic/before-milestones.json","blueprint/atomic/catalogue.json","blueprint/pruning/catalogue.json","blueprint/archived.json"]:
    d=json.loads((OUT/name).read_text())
    for node in d["nodes"]:required.update(node.get("files",[]))
    for packet in d.get("sourceEvidence",{}).values():
        required.update(record["path"] for record in packet.get("records",[]))
audit=json.loads((OUT/"blueprint/evidence/complete-source-audit.json").read_text())
required.update(audit["sourceSha256"])
for review in audit["activeContracts"].values():required.update(check["path"] for check in review["sourceChecks"])
refs=json.loads((OUT/"blueprint/math-references.json").read_text())
for source in refs["sources"].values():required.update(source[k] for k in ("path","tex") if source.get(k))

owned=set()
for record in proposal["sourceFiles"]:
    name=record["path"];raw=(REPO/name).read_bytes()
    assert sha(raw)==record["sourceSha256"] and blob(raw)==record["gitBlob"],("own source drift",name)
    dst=OUT/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(raw);owned.add(name)
for name in sorted(required-owned):main_file(name)
reader.stdin.close();assert reader.wait()==0
materialization={"main":MAIN,"ownedSource":proposal["sourceCommit"],"mainFilesMaterialized":len(written),
    "mainBytesMaterialized":sum((OUT/name).stat().st_size for name in written),"ownedFiles":sorted(owned),
    "peerSourceOverlay":False,"peerDependenciesAlreadyOnMain":True,"sharedWritableSources":False,
    "leanRuntimeAcceptanceClaimed":False}
dump(ROOT/"materialization.json",materialization)
result=subprocess.run(["python3","blueprint/build.py"],cwd=OUT,text=True,capture_output=True)
receipt={"kind":"unapplied-blueprint-candidate-full-builder-check","publicationBlocked":True,
    "leanRuntimeAcceptanceClaimed":False,"baseline":MAIN,"ownedSource":proposal["sourceCommit"],
    "command":["python3","blueprint/build.py"],"cwd":str(OUT),"exitCode":result.returncode,
    "stdout":result.stdout,"stderr":result.stderr,
    "builderSha256":sha((OUT/"blueprint/build.py").read_bytes()),
    "unchangedByteFiles":{name:sha((OUT/"blueprint"/name).read_bytes())==sha((BASE/"blueprint"/name).read_bytes())
        for name in ["build.py","template.html","math-references.json","layout_areas.json"]},
    "pendingRuntimeMarkerPreserved":"PENDING_RUNTIME_ACCEPTANCE_DO_NOT_PUBLISH" in (OUT/"blueprint/milestones.json").read_text()}
dump(ROOT/"builder-check.json",receipt)
assert all(receipt["unchangedByteFiles"].values()) and receipt["pendingRuntimeMarkerPreserved"]
if result.returncode:
    print(result.stdout);print(result.stderr);raise SystemExit(result.returncode)
proposal["checksPassed"].append("complete unmodified blueprint/build.py with all immutable source/history assets")
proposal["checksStillRequired"]=[x for x in proposal["checksStillRequired"] if not x.startswith("complete original builder")]
proposal["checksStillRequired"].append("rerun complete builder after final accepted evidence bindings on then-current main")
proposal["builderCheck"]="builder-check.json"
changed=["milestones.json","atomic/catalogue.json","atomic/decisions.json","atomic/manifest.json",
    "evidence/complete-source-audit.json","frozen.json","frozen.lock.json","frozen_layout.json",
    "math-references.json","layout_areas.json","template.html","build.py"]
proposal["fileHashes"]={name:{"before":sha((BASE/"blueprint"/name).read_bytes()),
    "candidate":sha((OUT/"blueprint"/name).read_bytes())} for name in changed}
for name in ["index.html","dependency_graph.svg","archived.html","bundled.html"]:
    proposal["fileHashes"][name]={"candidate":sha((OUT/"blueprint"/name).read_bytes())}
dump(ROOT/"proposal.json",proposal)
print(json.dumps(receipt,indent=2))
