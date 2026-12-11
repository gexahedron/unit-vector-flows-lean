#!/usr/bin/env python3
"""Reconstruct and check a prospective count-only blueprint update.

Writes only --draft-root. The active checkout is read-only. Pending runtime
markers are deliberate, and a passing blueprint builder is not Lean acceptance.
"""
import argparse
import copy
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import re
import subprocess
from collections import Counter

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--repo", required=True, type=Path)
parser.add_argument("--draft-root", required=True, type=Path)
args = parser.parse_args()
REPO, ROOT = args.repo.resolve(), args.draft_root.resolve()
assert not ROOT.is_relative_to(REPO), "Keep the reproducible draft outside the active checkout"
BASE, OUT = ROOT / "baseline", ROOT / "candidate"
MAIN = "188fe6093c418124f56034e20da6e59f71b024e6"
ID = "continuation-homotopies--identity-face-count"
PREFIX = "JainFirst/Unconditional/ContinuationIdentityFace/"
MODULES = ["Index", "Stationary", "Weights", "Count", "Selected", "FrameGauge",
    "ExactConjugacy", "PrescribedNormalizer", "SameCompactTube", "RetainedComparison",
    "NativeWeight", "NativeCount", "Audit"]
NEEDS = ["cylindrical-test-curves--all-strip-regularity",
    "cylindrical-test-curves--selected-comparison-endpoints", "continuation-analysis--parameter-data",
    "continuation-analysis--common-weight", "capped-weights--continuation-moving-track-labels",
    "cylindrical-comparison--autonomous-continuation-weights"]
PENDING = "PENDING_RUNTIME_ACCEPTANCE_DO_NOT_PUBLISH"
NS = "{http://www.w3.org/2000/svg}"


def git(*argv):
    return subprocess.check_output(["git", *argv], cwd=REPO)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def read(name):
    return json.loads((BASE / "blueprint" / name).read_text())


def write(name, value):
    dump(OUT / "blueprint" / name, value)


def walk(n):
    yield n
    for c in n["children"]:
        yield from walk(c)


def shapes(layout):
    return {n["attributes"]["id"].removeprefix("node-"): n
            for n in walk(layout) if n["attributes"].get("class") == "node"}


def title(e):
    return next(c["text"] for c in e["children"] if c["tag"] == NS + "title")


def edges(layout):
    return {title(n): n for n in walk(layout) if n["attributes"].get("class") == "edge"}


def geometry(n):
    a = next(c["attributes"] for c in walk(n) if c["tag"] == NS + "ellipse")
    return {k: float(a[k]) for k in ("cx", "cy", "rx", "ry")}


def element(tag, attributes=None, text=None):
    return {"tag": NS + tag, "attributes": attributes or {}, "text": text, "tail": "\n", "children": []}


def arrow(source, target, nodes, panel, area):
    a, b = geometry(nodes[source]), geometry(nodes[target])
    dx, dy = b["cx"] - a["cx"], b["cy"] - a["cy"]
    start_t = 1 / math.sqrt((dx/a["rx"])**2 + (dy/a["ry"])**2)
    end_t = 1 / math.sqrt((dx/b["rx"])**2 + (dy/b["ry"])**2)
    start = (a["cx"] + start_t*dx, a["cy"] + start_t*dy)
    tip = (b["cx"] - end_t*dx, b["cy"] - end_t*dy)
    ux, uy = dx/math.hypot(dx, dy), dy/math.hypot(dx, dy)
    end = (tip[0]-5.5*ux, tip[1]-5.5*uy)
    wing1, wing2 = (end[0]-1.925*uy, end[1]+1.925*ux), (end[0]+1.925*uy, end[1]-1.925*ux)
    local = panel[source] == panel[target]
    stroke, width = ("#8c98a2", "0.7") if local else ("#aebbc6", "0.6")
    label = source + "->" + target
    e = element("g", {"id": "edge-identity-count-"+sha(label.encode())[:20], "class": "edge",
        "opacity": ".72" if local else ".28", "data-cross-area": str(area[source] != area[target]).lower(),
        "data-cross-panel": str(not local).lower()})
    e["children"] = [element("title", text=label), element("path", {"fill": "none", "stroke": stroke,
        "stroke-width": width, "d": f"M {start[0]:.6f},{start[1]:.6f} L {end[0]:.6f},{end[1]:.6f}"}),
        element("polygon", {"fill": stroke, "stroke": stroke, "stroke-width": width,
        "points": " ".join(f"{x:.6f},{y:.6f}" for x, y in (tip, wing1, wing2, tip))})]
    return e


def action_digest(n):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return sha(json.dumps({k:v for k,v in n.items() if k not in generated}, ensure_ascii=False, sort_keys=True).encode())


core = ["milestones.json", "atomic/catalogue.json", "atomic/decisions.json", "atomic/manifest.json",
    "math-references.json", "evidence/complete-source-audit.json", "frozen.json", "frozen.lock.json",
    "frozen_layout.json", "layout_areas.json", "template.html", "build.py"]
for name in core:
    raw = git("show", MAIN + ":blueprint/" + name)
    p = BASE / "blueprint" / name
    p.parent.mkdir(parents=True, exist_ok=True)
    if p.exists():
        assert p.read_bytes() == raw, ("immutable baseline drift", name)
    p.write_bytes(raw)
    q = OUT / "blueprint" / name
    q.parent.mkdir(parents=True, exist_ok=True)
    q.write_bytes(raw)

head = git("rev-parse", "HEAD").decode().strip()
modified = git("diff", "--name-only", "HEAD", "--", PREFIX).decode().splitlines()
source = head if not modified else "UNCOMMITTED_WORKING_TREE_AFTER_" + head
data = read("milestones.json")
before = copy.deepcopy(data)
node = next(n for n in data["nodes"] if n["id"] == ID)
old_node = copy.deepcopy(node)
assert action_digest(node) == "f46b44f09305bb3c41ab657273455029f38e644673a370dc90ee67099ff60456"
assert all(next(n for n in data["nodes"] if n["id"] == key)["status"] == "proved" for key in NEEDS)
node.update(status="proved", needs=NEEDS, files=list(dict.fromkeys(node["files"] + [PREFIX+m+".lean" for m in MODULES])),
    evidence=PENDING + ". Proposed original-contract completion. NativeCount's four selectedNativeIdentity_* "
    "theorems apply to the literal existing select_retainedStageSection at the original common weight, for "
    "every ordered pair of complete chords, every proper stage including the empty stage, both original "
    "profiles/comparison members and every relative parameter. RetainedComparison derives Fredholmness and "
    "the full index of any originally supplied native packet's actual stateDerivative from its physical "
    "readout and original ordinary certificate. FrameGauge, ExactConjugacy, PrescribedNormalizer and "
    "SameCompactTube establish the bounded full first-jet gauge and exact derivative comparison, without a "
    "target Fredholm/index premise or replacement selector. Ordinary regularity excludes nonstationary "
    "index zero; retained stationary strips have index zero. NativeWeight evaluates the original installed "
    "coefficient on the stationary zero class to one. The proof does not require the general parameter-"
    "Fredholm/section realization or a finite continuation operator. This unapplied draft asserts no complete "
    "runtime acceptance; insert the exact independently accepted twelve-root/Audit evidence before publishing.")
binding = data["meta"]["derivedWitnessBindings"]["canonicalContinuationOperator"]
binding["consumers"].remove(ID)
binding["construction"] = binding["construction"].replace("all nine consumers", "all eight consumers")
write("milestones.json", data)

records = [{"path": PREFIX+m+".lean", "gitBlob": blob((REPO/(PREFIX+m+".lean")).read_bytes()),
    "sourceSha256": sha((REPO/(PREFIX+m+".lean")).read_bytes()), "activeSupport": [ID]} for m in MODULES]
catalogue = read("atomic/catalogue.json")
catalogue["nodes"] = [copy.deepcopy(node) if n["id"] == ID else n for n in catalogue["nodes"]]
catalogue["sourceEvidence"]["identityFaceCount969b"] = {"current": True, "runtimeAcceptance": PENDING,
    "sourceCommit": source, "records": records, "peerDependenciesAlreadyOnMain": True,
    "peerMerge": "188fe6093c418124f56034e20da6e59f71b024e6"}
write("atomic/catalogue.json", catalogue)
decisions = read("atomic/decisions.json")
decisions["nodes"][ID]["reason"] += " Proposed original-selector count completion; statement and assumptions unchanged, actual six proved inputs retained. " + PENDING + "."
write("atomic/decisions.json", decisions)

audit = read("evidence/complete-source-audit.json")
review = audit["activeContracts"][ID]
review["nodeSha256"] = action_digest(node)
review["reviewBasis"] += ["docs/validation/identity-face-count-969b/source-review.md", PENDING]
checks = [("RetainedComparison", "retainedNativeSection_fredholm_index", "Any original supplied native packet; exact physical readout and original ordinary regularity, with no supplied target index or Fredholm hypothesis."),
    ("FrameGauge", "fredholm_index_of_exact_fibreGauge", "Explicit inverse bounded maps on the full weighted raw first jets; only original ordinary Fredholmness."),
    ("ExactConjugacy", "linearizations_fredholm_index_eq_of_same_normalization", "Same physical zero-H strip and prescribed normalizer; exact coefficient conjugacy."),
    ("SameCompactTube", "identity_fderiv_eq_certifiedLinearization_of_same_compactTube_planes", "Literal identity readout and continuity on the same compact tube; original completed planes retained."),
    ("NativeWeight", "nativeZero_stationary_installedWeight_eq_one", "Same-square labelled-class equality and the unchanged installed character; stationary class zero gives one."),
    ("NativeCount", "selectedNativeIdentity_index_zero_iff_stationary", "Literal old selector and original packet S/hStage/hIncoming, unchanged weight and both-profile rates."),
    ("NativeCount", "selectedNativeIdentity_fibre_subsingleton", "Entire original native fixed-endpoint fibre, without selecting a component or representative."),
    ("NativeCount", "selectedNativeIdentity_fibre_isEmpty_of_ne", "Every ordered pair of distinct complete original chords."),
    ("NativeCount", "selectedNativeIdentity_existsUnique_with_weight", "Every original complete chord, both original profiles, unchanged comparison and relative parameters, original selector, original coefficient units; unique stationary strip and weight one.")]
for module, declaration, hypotheses in checks:
    p = PREFIX+module+".lean"
    line = next(i for i,t in enumerate((REPO/p).read_text().splitlines(),1) if re.match(r"(?:theorem|def) "+re.escape(declaration)+r"\b",t))
    review["sourceChecks"].append({"path":p,"declaration":declaration,"line":line,"materialHypotheses":hypotheses,"role":"proof"})
audit["sourceSha256"].update({r["path"]:r["sourceSha256"] for r in records})
audit["activeEdgeCount"] = sum(len(n["needs"]) for n in data["nodes"])
audit["statusCounts"] = dict(Counter(n["status"] for n in data["nodes"]))
summary = {"runtimeAcceptance":PENDING,"baseline":MAIN,"sourceCommit":source,"action":ID,
    "originalStatementAndAssumptionsUnchanged":True,"peerStatusAndEvidencePreserved":True,
    "beforeCounts":dict(Counter(n["status"] for n in before["nodes"])),"afterCounts":audit["statusCounts"],
    "nodes":len(data["nodes"]),"beforeEdges":sum(len(n["needs"]) for n in before["nodes"]),"afterEdges":audit["activeEdgeCount"]}
audit["identityFaceCount969b"] = summary
write("evidence/complete-source-audit.json", audit)
manifest = read("atomic/manifest.json")
manifest["identityFaceCount969b"] = summary
write("atomic/manifest.json", manifest)

layout = read("frozen_layout.json")
old_layout = copy.deepcopy(layout)
nodes = shapes(layout)
for c in walk(nodes[ID]):
    key = "cy" if c["tag"] == NS+"ellipse" else "y" if c["tag"] == NS+"text" else None
    if key:
        c["attributes"][key] = f"{float(c['attributes'][key])+16:.2f}"
removed = {key+"->"+ID for key in old_node["needs"]}
for e in walk(layout):
    e["children"] = [c for c in e["children"] if not(c["attributes"].get("class")=="edge" and title(c) in removed)]
outgoing = next(e for key,e in edges(layout).items() if key.startswith(ID+"->"))
path = next(c for c in outgoing["children"] if c["tag"] == NS+"path")
m = re.fullmatch(r"M([-.\d]+),([-.\d]+)C([-.\d]+),([-.\d]+)(.*)",path["attributes"]["d"])
assert m
x0,y0,x1,y1,rest=m.groups()
path["attributes"]["d"] = f"M{x0},{float(y0)+16:g}C{x1},{float(y1)+16:g}{rest}"
areas = read("layout_areas.json")["areas"]
panel = {key:p["id"] for a in areas for p in a["panels"] for key in p["nodeIds"]}
area = {key:a["id"] for a in areas for p in a["panels"] for key in p["nodeIds"]}
container = next(e for e in walk(layout) if outgoing in e["children"])
at = next(i for i,c in enumerate(container["children"]) if c["attributes"].get("class")=="node")
container["children"][at:at] = [arrow(key,ID,nodes,panel,area) for key in NEEDS]
write("frozen_layout.json",layout)
write("frozen.json",{"groups":data["meta"]["groups"],"nodes":[{k:n[k] for k in ("id","title","group","needs")} for n in data["nodes"]]})
lock = read("frozen.lock.json")
lock["reason"] += " Prospective identity-face-count update under the user's authorization to formalize, reduce to established prerequisites and publish repository progress. Runtime acceptance remains pending. Only this action's four incoming arrows become its six actual proved inputs. To retain the unmodified strict within-panel ordering check, only this target moves down sixteen SVG units, with its text baselines and outgoing arrow start adjusted; all other node objects, unrelated edge objects, panels, areas, viewport and page template remain exact. No broad freeze/relayout command or builder exception is used."
lock["edges"] = audit["activeEdgeCount"]
lock["files"] = {name:sha((OUT/"blueprint"/name).read_bytes()) for name in lock["files"]}
write("frozen.lock.json",lock)

spec=importlib.util.spec_from_file_location("candidate_builder",OUT/"blueprint/build.py")
builder=importlib.util.module_from_spec(spec);spec.loader.exec_module(builder)
builder.validate_action_inputs(data)
builder.fixed_graph(data)
live={n["id"]:n for n in data["nodes"]}
assert all(n==live[n["id"]] for n in before["nodes"] if n["id"]!=ID)
assert node["statement"]==old_node["statement"] and node["assumptions"]==old_node["assumptions"]
assert all(n==shapes(layout)[key] for key,n in shapes(old_layout).items() if key!=ID)
old_edges,new_edges=edges(old_layout),edges(layout)
assert all(e==new_edges[key] for key,e in old_edges.items() if key not in removed and key!=title(outgoing))
g=geometry(nodes[ID]);overlaps=[]
for key,n in nodes.items():
    if key==ID or not any(c["tag"]==NS+"ellipse" for c in walk(n)):
        continue
    h=geometry(n)
    if abs(g["cx"]-h["cx"])<g["rx"]+h["rx"] and abs(g["cy"]-h["cy"])<g["ry"]+h["ry"]:
        overlaps.append(key)
assert not overlaps
proposal={**summary,"publicationBlocked":True,"oldNode":old_node,"proposedNode":node,"oldActionDigest":action_digest(old_node),
    "newActionDigest":action_digest(node),"sourceFiles":records,"targetBefore":geometry(shapes(old_layout)[ID]),"targetAfter":g,
    "otherNodesUnchanged":len(nodes)-1,"otherSurvivingEdgesUnchanged":len(old_edges)-len(removed)-1,
    "removedArrows":sorted(removed),"addedArrows":sorted(set(new_edges)-set(old_edges)),"changedSurvivingArrow":title(outgoing),
    "overlaps":overlaps,"successorBoundingBoxGap":37.61,"builderAndTemplateUnchanged":True,
    "checksPassed":["unmodified validate_action_inputs","unmodified fixed_graph","all peer action records exact","all unrelated geometry exact"],
    "checksStillRequired":["complete original builder with all immutable source/history assets","complete fresh twelve-root and Audit Lean acceptance",
        "independent complete public-contract/definition and exhaustive runtime review","replace every pending marker with exact accepted evidence and source bindings"]}
dump(ROOT/"proposal.json",proposal)
print(json.dumps({k:proposal[k] for k in ("baseline","sourceCommit","publicationBlocked","beforeCounts","afterCounts","beforeEdges","afterEdges","targetAfter","otherNodesUnchanged","otherSurvivingEdgesUnchanged")},indent=2))
