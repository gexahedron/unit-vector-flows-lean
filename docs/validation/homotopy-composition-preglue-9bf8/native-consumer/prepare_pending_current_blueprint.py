#!/usr/bin/env python3
"""Prepare one unpublished conditional blueprint change; preserve fixed geometry."""
import copy
import hashlib
import json
import math
from pathlib import Path
import shutil
import subprocess
import sys

BASE = Path("/tmp/paper-audit-9bf8-blueprint")
ROOT = BASE / "snapshot"
BLUE = ROOT / "blueprint"
STATE = BASE / "state"
OWNED = BASE / "owned"
proposal = json.loads((BASE / "proposal.json").read_text())
assert proposal["publicationAllowed"] is False
TARGET = proposal["target"]
HISTORY = "blueprint/atomic/history/homotopy-composition-preglue-9bf8-before.json"
PACKET = "homotopyCompositionPreglue9bf8"
SVG = "{http://www.w3.org/2000/svg}"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path):
    return json.loads((ROOT / path).read_text())

def write(path, value):
    out = ROOT / path
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")

def walk(node):
    yield node
    for child in node["children"]:
        yield from walk(child)

def reviewed_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return sha(json.dumps({k:v for k,v in node.items() if k not in generated},
                         ensure_ascii=False, sort_keys=True).encode())

def counts(data):
    return {s:sum(n["status"]==s for n in data["nodes"])
            for s in ("proved","open","conditional")}

inventory = json.loads((STATE / "inventory.json").read_text())
for path, row in inventory.items():
    assert sha((ROOT / path).read_bytes()) == row["sha256"], path
assert json.loads((STATE / "receipt.json").read_text())["missing_files"] == 0
assert not (ROOT / HISTORY).exists(), "Do not overwrite historical record"
data = read("blueprint/milestones.json")
catalogue = read("blueprint/atomic/catalogue.json")
audit_path = "blueprint/" + data["meta"]["sourceAudit"]
audit = read(audit_path)
frozen = read("blueprint/frozen.json")
layout = read("blueprint/frozen_layout.json")
lock = read("blueprint/frozen.lock.json")
original_data = copy.deepcopy(data)
original_catalogue = copy.deepcopy(catalogue)
original_audit = copy.deepcopy(audit)
original_frozen = copy.deepcopy(frozen)
original_layout = copy.deepcopy(layout)
original_lock = copy.deepcopy(lock)
live = {n["id"]:n for n in data["nodes"]}
node = live[TARGET]
assert node["status"] == "open" and counts(data) == proposal["expectedCountsBefore"]
assert len(live) == proposal["expectedNodes"]
assert sum(len(n["needs"]) for n in data["nodes"]) == proposal["expectedEdgesBefore"]
original_node = copy.deepcopy(node)
original_contract = copy.deepcopy(audit["activeContracts"][TARGET])
assert audit["activeContracts"][TARGET]["nodeSha256"] == reviewed_digest(node)
for need in proposal["addedDirectNeeds"]:
    assert need in live and need not in node["needs"] and live[need]["status"] == "open"
for expected in proposal["implementationAndAudit"]:
    raw = (OWNED / expected["path"]).read_bytes()
    assert sha(raw) == expected["sha256"], expected["path"]
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == expected["blob"]

# Copy only this contribution's authenticated eight sources and reviewer records.
new_paths = []
for path in sorted(OWNED.rglob("*")):
    if path.is_file():
        relative = path.relative_to(OWNED).as_posix()
        destination = ROOT / relative
        assert not destination.exists(), relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, destination)
        new_paths.append(relative)
node["status"] = "conditional"
node["needs"].extend(proposal["addedDirectNeeds"])
node["conditionalOn"] = proposal["conditionalOn"]
replace = proposal["assumptionReplacement"]
assert node["assumptions"].count(replace["old"]) == 1
node["assumptions"] = node["assumptions"].replace(replace["old"], replace["new"])
node["evidence"] = proposal["evidence"]
node["files"] += [x["path"] for x in proposal["implementationAndAudit"]]
assert node["statement"] == original_node["statement"]
assert node["needs"][:len(original_node["needs"])] == original_node["needs"]
assert {x["node"] for x in node["conditionalOn"]} <= set(node["needs"])
assert "continuation-maps--finite-counts" not in json.dumps(node)
for i, old in enumerate(catalogue["nodes"]):
    if old["id"] == TARGET:
        assert old == original_node
        catalogue["nodes"][i] = copy.deepcopy(node)
        break
else:
    raise AssertionError("Catalogue target missing")
assert PACKET not in catalogue.get("sourceEvidence", {})
catalogue.setdefault("sourceEvidence", {})[PACKET] = {
    "current": True, "sourceCommit": proposal["sourceCandidate"],
    "publicationAllowed": False, "acceptanceStatus": proposal["acceptanceStatus"],
    "records": [{"path":path, "sourceSha256":sha((ROOT/path).read_bytes()),
                 "activeSupport":[TARGET]} for path in new_paths]}
review = audit["activeContracts"][TARGET]
review["nodeSha256"] = reviewed_digest(node)
review["reviewBasis"] += proposal["reviewBasis"]
review["sourceChecks"] += proposal["sourceChecks"]
for path in new_paths:
    assert path not in audit["sourceSha256"]
    audit["sourceSha256"][path] = sha((ROOT/path).read_bytes())

# Change only the target's two additional genuine prerequisite entries.
frozen_nodes = {n["id"]:n for n in frozen["nodes"]}
assert frozen_nodes[TARGET]["needs"] == original_node["needs"]
frozen_nodes[TARGET]["needs"] = node["needs"].copy()
before_nodes = {x["attributes"]["id"]:x for x in walk(layout)
                if x["attributes"].get("class")=="node"}
before_edges = {next(y["text"] for y in x["children"] if y["tag"]==SVG+"title"):x
                for x in walk(layout) if x["attributes"].get("class")=="edge"}
assert len(before_nodes)==733 and len(before_edges)==1875
assert not any("edge-composition-9bf8-" in x["attributes"].get("id","") for x in walk(layout))

def centre(key):
    shape = next(x for x in walk(before_nodes["node-"+key]) if x["tag"]==SVG+"ellipse")
    a=shape["attributes"]
    return tuple(float(a[k]) for k in ("cx","cy","rx","ry"))

def element(tag, attributes=None, text=None):
    return {"tag":SVG+tag,"attributes":attributes or {},"text":text,"tail":"\n","children":[]}

def new_edge(source, ordinal):
    sx,sy,srx,sry=centre(source)
    tx,ty,trx,try_=centre(TARGET)
    assert sy < ty, "Every newly explicit prerequisite remains geometrically above target"
    # Attach each arrow to distinct points on the same target ellipse.
    angle=math.radians(-135 if ordinal==0 else -45)
    ex,ey=tx+trx*math.cos(angle),ty+try_*math.sin(angle)
    dx,dy=ex-sx,ey-sy
    factor=1/math.sqrt((dx/srx)**2+(dy/sry)**2)
    ax,ay=sx+factor*dx,sy+factor*dy
    c1=(ax,ay+(ey-ay)*0.38)
    c2=(ex,ey-90)
    length=6.0
    bx,by=ex,ey-length
    path=f"M {ax:.6f} {ay:.6f} C {c1[0]:.6f} {c1[1]:.6f} {c2[0]:.6f} {c2[1]:.6f} {bx:.6f} {by:.6f}"
    group=element("g",{"id":"edge-composition-9bf8-"+str(ordinal),
                      "class":"edge","opacity":".28",
                      "data-cross-area":"false","data-cross-panel":"true"})
    group["text"]="\n"
    group["children"]=[
        element("title",text=source+"->"+TARGET),
        element("path",{"fill":"none","stroke":"#aebbc6","stroke-width":"0.6","d":path}),
        element("polygon",{"fill":"#aebbc6","stroke":"#aebbc6","stroke-width":"0.6",
                          "points":f"{ex:.6f},{ey:.6f} {ex-2.1:.6f},{by:.6f} {ex+2.1:.6f},{by:.6f} {ex:.6f},{ey:.6f}"})]
    return group

# Insert in the existing graph container before the first node; old children unchanged.
containers=[x for x in walk(layout) if any(c["attributes"].get("class")=="node" for c in x["children"])]
assert len(containers)==1
container=containers[0]
position=next(i for i,c in enumerate(container["children"]) if c["attributes"].get("class")=="node")
container["children"][position:position]=[new_edge(source,i) for i,source in enumerate(proposal["addedDirectNeeds"])]
after_nodes={x["attributes"]["id"]:x for x in walk(layout) if x["attributes"].get("class")=="node"}
after_edges={next(y["text"] for y in x["children"] if y["tag"]==SVG+"title"):x
             for x in walk(layout) if x["attributes"].get("class")=="edge"}
assert after_nodes==before_nodes and len(after_edges)==1877
assert all(after_edges[name]==value for name,value in before_edges.items())
reversed_layout=copy.deepcopy(layout)
for x in walk(reversed_layout):
    x["children"]=[c for c in x["children"]
                   if not c["attributes"].get("id","").startswith("edge-composition-9bf8-")]
assert reversed_layout==original_layout, "Any unrelated frozen layout object changed"

write("blueprint/milestones.json",data)
write("blueprint/atomic/catalogue.json",catalogue)
write(audit_path,audit)
write("blueprint/frozen.json",frozen)
write("blueprint/frozen_layout.json",layout)
lock["edges"]=1877
lock["reason"] += (" Reviewed user-authorized composition-preglue formalization: make the existing "
    "actual-index-attachment and fixed-index-energy premises explicit as two direct inputs. "
    "Preserve every original node object, every existing arrow subtree, all panels and viewport. "
    "No new action and no layout regeneration; pending Conditional publication remains disabled "
    "until complete standard fresh and exhaustive executed-Audit acceptance.")
for name in lock["files"]:
    lock["files"][name]=sha((BLUE/name).read_bytes())
write("blueprint/frozen.lock.json",lock)
history={"schema":"composition-preglue-original-record-history-v2",
         "baseMain":proposal["baseMain"],"target":TARGET,"originalNode":original_node,
         "originalSourceReview":original_contract,"originalFrozenLock":original_lock,
         "originalCounts":counts(original_data),"originalNodes":733,"originalEdges":1875,
         "newNeeds":proposal["addedDirectNeeds"],"originalStatementPreserved":True,
         "originalFullCarrierAndSelectedWitnessesPreserved":True,
         "publicationAllowed":False,"acceptanceStatus":proposal["acceptanceStatus"]}
write(HISTORY,history)

# Exhaustive peer-record/source preservation checks before running the unchanged builder.
assert [n for n in data["nodes"] if n["id"]!=TARGET] == [n for n in original_data["nodes"] if n["id"]!=TARGET]
assert data["meta"]==original_data["meta"]
assert {k:v for k,v in catalogue.items() if k not in ("nodes","sourceEvidence")} == {
    k:v for k,v in original_catalogue.items() if k not in ("nodes","sourceEvidence")}
assert [n for n in catalogue["nodes"] if n["id"]!=TARGET] == [
    n for n in original_catalogue["nodes"] if n["id"]!=TARGET]
assert {k:v for k,v in catalogue["sourceEvidence"].items() if k!=PACKET}==original_catalogue["sourceEvidence"]
assert {k:v for k,v in audit["activeContracts"].items() if k!=TARGET}=={
    k:v for k,v in original_audit["activeContracts"].items() if k!=TARGET}
assert all(audit["sourceSha256"][k]==v for k,v in original_audit["sourceSha256"].items())
assert [n for n in frozen["nodes"] if n["id"]!=TARGET]==[
    n for n in original_frozen["nodes"] if n["id"]!=TARGET]
assert counts(data)==proposal["expectedCountsAfter"]
allowed_changed={"blueprint/milestones.json","blueprint/atomic/catalogue.json",audit_path,
    "blueprint/frozen.json","blueprint/frozen_layout.json","blueprint/frozen.lock.json",
    "blueprint/index.html","blueprint/README.md","blueprint/dependency_graph.svg",
    "blueprint/archived.html","blueprint/bundled.html"}
for path,row in inventory.items():
    if path not in allowed_changed:
        assert sha((ROOT/path).read_bytes())==row["sha256"],path
log=STATE/"pending-normal-builder.log"
with log.open("wb") as stream:
    run=subprocess.run([sys.executable,str(BLUE/"build.py")],cwd=ROOT,
                       stdout=stream,stderr=subprocess.STDOUT)
assert run.returncode==0, log.read_text()
changed=[path for path,row in inventory.items()
         if sha((ROOT/path).read_bytes())!=row["sha256"]]
assert set(changed)<=allowed_changed
for path,row in inventory.items():
    if path not in allowed_changed:
        assert sha((ROOT/path).read_bytes())==row["sha256"],path
receipt={"schema":"composition-preglue-current-pending-render-v1",
    "baseMain":proposal["baseMain"],"sourceCandidate":proposal["sourceCandidate"],
    "publicationAllowed":False,"acceptanceStatus":proposal["acceptanceStatus"],
    "normalBuilderCommand":[sys.executable,str(BLUE/"build.py")],
    "normalBuilderExit":run.returncode,"builderSha256":inventory["blueprint/build.py"]["sha256"],
    "builderLogSha256":sha(log.read_bytes()),"nodes":733,"edgesBefore":1875,"edgesAfter":1877,
    "countsBefore":counts(original_data),"countsAfter":counts(data),
    "originalNodeObjectsExactlyPreserved":733,"originalEdgeObjectsExactlyPreserved":1875,
    "newDirectArrows":[x+"->"+TARGET for x in proposal["addedDirectNeeds"]],
    "allOtherFrozenObjectsPreservedByExactReverse":True,
    "peerNodeCatalogueReviewAndSourceHashRecordsPreserved":True,
    "changedExistingPaths":changed,"newOwnedPaths":new_paths+[HISTORY],
    "outputSha256":{path:sha((ROOT/path).read_bytes()) for path in changed+[HISTORY]},
    "noBuilderControlEdits":True,"noFreezeOrRelayoutCommand":True,"noSharedWrites":True,
    "noLeanCompilationClaim":True,"proposalSha256":sha((BASE/"proposal.json").read_bytes()),
    "helperSha256":sha(Path(__file__).read_bytes())}
(STATE/"pending-render-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt))
