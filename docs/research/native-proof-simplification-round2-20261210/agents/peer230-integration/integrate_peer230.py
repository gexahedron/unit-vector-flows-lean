#!/usr/bin/env python3
"""Produce a pinned peer230 metadata packet; never apply to canonical files."""
import argparse
import copy
import hashlib
import json
import math
import subprocess
from collections import Counter
from pathlib import Path

BASE = "7dc2df90075fd297673899d85bc28714c3cb6067"
OURS = "b468b95cadd7f66f22d20f1cc304b3c388cae518"
PEER = "12c328d9fde7d002071c04dbacc8672493899ad8"
PACKET = "blueprint/evidence/native-proof-simplification-round2-20261210"
OWN = "docs/research/native-proof-simplification-round2-20261210/agents/peer230-integration"
HISTORY = "blueprint/atomic/history/native-proof-simplification-round2-peer230-20261210-before.json"
INITIAL_HISTORY = "blueprint/atomic/history/native-proof-simplification-round2-20261210-before.json"
PEER_HISTORY = "blueprint/atomic/history/v2-obligation-reduction-2653-before.json"
AUDIT = "blueprint/evidence/complete-source-audit.json"
REFEREED_NODE = "docs/research/native-proof-simplification-round2-20261210/agents/disc-consequences-referee/peer230-combined-local-fullness.json"
REFEREED_NODE_SHA256 = "194308d5cd55b7bc03bc6b4f4296b4f326b0c6a6e9daf3d78f7b2fb28ec39952"
SHARED = {"collar-coverage--disc-local-fullness", "continuation-analysis--parameter-regularity"}
REMOVALS = {
    "uniform-right-inverse", "face-pregluing--disc-corrections",
    "collar-coverage--disc-native-continuity", "collar-coverage--disc-recovery-smoothing",
    "continuation-homotopies--parameter-fixed-index-energy",
    "continuation-homotopies--parameter-compactification",
    "continuation-analysis--parameter-chart-cover",
    "continuation-homotopies--composition-total-energy",
}
PEER_REMOVALS = {"collar-coverage--disc-collar-parameter-limit"}
BYPASSES = {
    "collar-coverage--disc-class-addition": {
        "face-pregluing--disc-coherent-finite-energy",
        "face-pregluing--disc-coherent-physical-equation"},
    "collar-coverage--disc-physical-jets": {"face-pregluing--disc-coherent-finite-energy"},
}
PROTECTED = {
    "face-pregluing--disc-coherent-corrections",
    "face-pregluing--disc-coherent-smooth-recovery",
    "face-pregluing--disc-coherent-physical-equation",
    "face-pregluing--disc-coherent-finite-energy",
    "continuation-analysis--parameter-sections",
    "continuation-analysis--native-local-zeros",
    "continuation-homotopies--parameter-convergence-topology",
}
SVG = "{http://www.w3.org/2000/svg}"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def digest(node):
    return sha(json.dumps({k: v for k, v in node.items()
        if k not in {"sources", "mathReferences", "mathContext", "mathReferenceNote"}},
        ensure_ascii=False, sort_keys=True).encode())


def unique(values):
    out = []
    for value in values:
        if value not in out:
            out.append(copy.deepcopy(value))
    return out


def ancestors(nodes):
    memo = {}
    def visit(key, trail=()):
        assert key in nodes, ("missing prerequisite", key)
        assert key not in trail, ("cycle", trail, key)
        if key not in memo:
            memo[key] = set(nodes[key]["needs"])
            for dep in nodes[key]["needs"]:
                memo[key].update(visit(dep, trail + (key,)))
        return memo[key]
    for key in nodes:
        visit(key)
    return memo


def descendants(node):
    yield node
    for child in node.get("children", []):
        yield from descendants(child)


def title(group):
    return next((x["text"] for x in group["children"] if x["tag"] == SVG + "title"), None)


def centre(group):
    attr = next(x for x in descendants(group)
        if x["tag"] in {SVG + "ellipse", SVG + "polygon"})["attributes"]
    if "cx" in attr:
        return tuple(float(attr[k]) for k in ("cx", "cy", "rx", "ry"))
    pts = [tuple(map(float, s.split(","))) for s in attr["points"].split()]
    xs, ys = zip(*pts)
    return ((min(xs)+max(xs))/2, (min(ys)+max(ys))/2,
            (max(xs)-min(xs))/2, (max(ys)-min(ys))/2)


def item(tag, attr=None, text=None, children=None):
    return dict(tag=SVG+tag, attributes=attr or {}, text=text, tail="\n", children=children or [])


def new_edge(a, b, nodes):
    # Same geometric helper as the already reviewed reconstruction checker.
    x, y, rx, ry = centre(nodes[a])
    u, v, sx, sy = centre(nodes[b])
    dx, dy = u-x, v-y
    norm = math.hypot(dx, dy)
    assert norm
    t = 1/math.sqrt((dx/rx)**2+(dy/ry)**2)
    q = 1/math.sqrt((dx/sx)**2+(dy/sy)**2)
    start, end = (x+t*dx, y+t*dy), (u-q*dx, v-q*dy)
    nx, ny = dx/norm, dy/norm
    stop = (end[0]-5*nx, end[1]-5*ny)
    c1 = (start[0]+dx/3, start[1]+dy/3)
    c2 = (stop[0]-dx/3, stop[1]-dy/3)
    path = "M%.2f,%.2f C%.2f,%.2f %.2f,%.2f %.2f,%.2f" % (*start, *c1, *c2, *stop)
    points = "%.2f,%.2f %.2f,%.2f %.2f,%.2f" % (
        *end, stop[0]-2*ny, stop[1]+2*nx, stop[0]+2*ny, stop[1]-2*nx)
    return item("g", {"id": "edge-native-round2-peer230-"+sha((a+"->"+b).encode())[:16],
        "class": "edge"}, children=[item("title", text=a+"->"+b),
        item("path", {"fill": "none", "stroke": "#999999", "stroke-width": "0.7", "d": path}),
        item("polygon", {"fill": "#999999", "stroke": "#999999",
            "stroke-width": "0.7", "points": points})])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output-root", type=Path)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    repo = args.repo.resolve()
    cache = {}
    def raw(commit, path):
        key = commit, path
        if key not in cache:
            cache[key] = subprocess.check_output(["git", "show", commit+":"+path], cwd=repo)
        return cache[key]
    def read(commit, path):
        return json.loads(raw(commit, path))
    def node_map(data):
        result = {n["id"]: n for n in data["nodes"]}
        assert len(result) == len(data["nodes"])
        return result
    for commit in (BASE, OURS, PEER):
        assert subprocess.check_output(["git", "rev-parse", commit], cwd=repo,
            text=True).strip() == commit

    path = "blueprint/milestones.json"
    baseline, ours, peer = [read(c, path) for c in (BASE, OURS, PEER)]
    B, O, P = map(node_map, (baseline, ours, peer))
    assert set(B)-set(O) == REMOVALS
    assert set(B)-set(P) == PEER_REMOVALS
    assert not (set(O)-set(B) or set(P)-set(B))
    assert all(P[k]["status"] == "open" for k in REMOVALS)
    changed_ours = {k for k in O if O[k] != B[k]}
    changed_peer = {k for k in P if P[k] != B[k]}
    assert len(changed_ours) == 21 and len(changed_peer) == 7
    assert changed_ours & changed_peer == SHARED
    assert Counter(n["status"] for n in P.values()) == {"proved":616,"open":144,"conditional":10}
    result = copy.deepcopy(peer)
    result["nodes"] = [n for n in result["nodes"] if n["id"] not in REMOVALS]
    N = node_map(result)
    replacements = {k: P[k]["needs"] for k in REMOVALS}
    def expand(key, trail=()):
        assert key not in trail
        if key not in REMOVALS:
            return [key]
        return unique([x for dep in replacements[key] for x in expand(dep, trail+(key,))])

    overlap_log = []
    for key in sorted(changed_ours):
        for field in O[key]:
            bv, ov, pv = B[key].get(field), O[key].get(field), P[key].get(field)
            if ov == bv:
                continue
            if pv == bv or pv == ov:
                N[key][field] = copy.deepcopy(ov)
                continue
            assert key in SHARED, ("unreviewed record conflict", key, field)
            if field == "evidence":
                assert ov.startswith(bv), ("nonadditive evidence", key)
                note = ov[len(bv):]
                N[key][field] = pv + ("" if note in pv else note)
            elif field == "assumptions" and key == "continuation-analysis--parameter-regularity":
                assert ov.startswith(bv), ("nonadditive joint-chart gate", key)
                gate = ov[len(bv):]
                assert "jointly OPEN" in gate and "native-local-zeros" in gate
                N[key][field] = pv + ("" if gate in pv else gate)
            elif field == "needs" and key == "continuation-analysis--parameter-regularity":
                N[key][field] = unique([x for dep in pv for x in expand(dep)])
            else:
                raise AssertionError(("unresolved overlapping field", key, field))
            overlap_log.append({"node": key, "field": field, "resolution": "peer plus reviewed ours delta"})

    for n in N.values():
        n["needs"] = unique([x for dep in n["needs"] for x in expand(dep)])
    for key, values in list(result["meta"].get("aliases", {}).items()):
        result["meta"]["aliases"][key] = unique([x for dep in values for x in expand(dep)])
    # Only reduce direct prerequisites whose integration changed the list.
    for key in N:
        if N[key]["needs"] != P[key]["needs"]:
            anc = ancestors(N)
            direct = N[key]["needs"]
            mandatory = {x["node"] for x in N[key].get("conditionalOn", [])}
            N[key]["needs"] = [d for d in direct if d in mandatory or
                not any(d in anc[e] for e in direct if e != d)]

    # This one independently reviewed research artifact is read under an exact byte pin.
    # No current canonical JSON is read, even during a conflicted merge.
    reviewed_raw = (repo/REFEREED_NODE).read_bytes()
    assert sha(reviewed_raw) == REFEREED_NODE_SHA256, "refereed evidence artifact changed"
    reviewed = json.loads(reviewed_raw)
    evidence_key = "collar-coverage--disc-local-fullness"
    assert {k:v for k,v in reviewed.items() if k != "evidence"} == {
        k:v for k,v in N[evidence_key].items() if k != "evidence"}, "referee changed a non-evidence field"
    editorial_override = {"path":REFEREED_NODE,"sha256":REFEREED_NODE_SHA256,
        "node":evidence_key,"field":"evidence",
        "constructedEvidenceBefore":N[evidence_key]["evidence"]}
    N[evidence_key]["evidence"] = reviewed["evidence"]

    old_anc, now_anc = ancestors(P), ancestors(N)
    omitted = {}
    for key in N:
        prior = old_anc[key] - REMOVALS
        assert not now_anc[key]-prior, (key, "new ancestor", now_anc[key]-prior)
        missing = prior-now_anc[key]
        assert missing == BYPASSES.get(key, set()), (key, "lost ancestor", missing)
        assert all(P[x]["status"] == "conditional" for x in missing)
        assert {x for x in prior if P[x]["status"] == "open"} <= now_anc[key]
        assert N[key]["status"] == P[key]["status"]
        if missing:
            omitted[key] = sorted(missing)
    assert now_anc[result["meta"]["proofRoot"]] | {result["meta"]["proofRoot"]} == set(N)
    assert Counter(n["status"] for n in N.values()) == {"proved":616,"open":136,"conditional":10}
    for key in PROTECTED:
        assert N[key] == P[key], ("protected producer changed", key)
    assert all(N[k] == P[k] for k in P if P[k]["status"] == "conditional")
    changed = {k for k in N if N[k] != P[k]}
    assert changed == changed_ours
    for key in changed_peer-SHARED:
        assert N[key] == P[key]
    assert N["collar-coverage--disc-local-fullness"]["statement"] == P[
        "collar-coverage--disc-local-fullness"]["statement"]
    for field in ("statement", "assumptions"):
        assert N["collar-coverage--disc-coverage"][field] == P[
            "collar-coverage--disc-coverage"][field]

    pins = {"baseCommit":BASE,"ourCommit":OURS,"peerCommit":PEER}
    integration = dict(pins, history=HISTORY, removedOpen=sorted(REMOVALS),
        newActions=[], promotedActions=[], freshCompilationClaimed=False)
    for key, value in ours["meta"].items():
        if key not in peer["meta"]:
            result["meta"][key] = copy.deepcopy(value)
        elif value != baseline["meta"].get(key) and value != peer["meta"][key]:
            assert key == "aliases", ("unresolved metadata conflict", key)
    result["meta"]["nativeProofSimplificationRound2Peer230Integration"] = integration

    catalogue = read(PEER, "blueprint/atomic/catalogue.json")
    decisions = read(PEER, "blueprint/atomic/decisions.json")
    references = read(PEER, "blueprint/math-references.json")
    audit = read(PEER, AUDIT)
    original_audit_order = list(audit)
    ours_audit = read(OURS, AUDIT)
    ours_decisions = read(OURS, "blueprint/atomic/decisions.json")
    base_decisions = read(BASE, "blueprint/atomic/decisions.json")
    history = dict(pins, reason="Immutable field-level integration of the peer230 route and eight independently reviewed round2 cuts.",
        peerRetiredOriginalNodes={k:P[k] for k in sorted(REMOVALS)},
        peerChangedBeforeNodes={k:P[k] for k in sorted(changed)},
        peerOriginalAliases=copy.deepcopy(peer["meta"].get("aliases", {})),
        refereedEvidenceOverride=copy.deepcopy(editorial_override),
        peerOriginalDecisions={k:copy.deepcopy(decisions["nodes"][k]) for k in sorted(changed|REMOVALS)},
        peerOriginalMathReferences={k:copy.deepcopy(references["nodes"][k]) for k in sorted(changed|REMOVALS)},
        peerOriginalSourceReviews={k:copy.deepcopy(audit["activeContracts"][k]) for k in sorted(changed|REMOVALS)},
        overlappingBeforeVersions={k:{"base":B[k],"ours":O[k],"peer":P[k],
            "ourSourceReview":copy.deepcopy(ours_audit["activeContracts"][k]),
            "peerSourceReview":copy.deepcopy(audit["activeContracts"][k])} for k in sorted(SHARED)},
        initialHistory={"path":INITIAL_HISTORY,"sha256":sha(raw(OURS, INITIAL_HISTORY))},
        peerHistory={"path":PEER_HISTORY,"sha256":sha(raw(PEER, PEER_HISTORY))},
        peerFrozenFileSha256={p:sha(raw(PEER,"blueprint/"+p)) for p in
            ("frozen.json","frozen.lock.json","frozen_layout.json","layout_areas.json")})
    for i, record in enumerate(catalogue["nodes"]):
        key = record["id"]
        if key in N:
            catalogue["nodes"][i] = copy.deepcopy(N[key])
        elif key in REMOVALS:
            catalogue["nodes"][i] = copy.deepcopy(P[key])
    support_changes = []
    for packet, support in catalogue.get("sourceEvidence", {}).items():
        if support.get("current"):
            for record in support.get("records", []):
                prior = record.get("activeSupport", [])
                if REMOVALS & set(prior):
                    after = [x for x in prior if x not in REMOVALS]
                    support_changes.append({"packet":packet,"path":record["path"],"before":prior[:],"after":after})
                    record["activeSupport"] = after
    for key in sorted(REMOVALS):
        decisions["nodes"][key] = copy.deepcopy(ours_decisions["nodes"][key])
        references["nodes"].pop(key)
        audit["activeContracts"].pop(key)
    for key in sorted(changed):
        ov, pv, bv = (ours_decisions["nodes"][key], decisions["nodes"][key],
            base_decisions["nodes"][key])
        if pv == bv or pv == ov:
            decisions["nodes"][key] = copy.deepcopy(ov)
        else:
            assert key in SHARED and ov["action"] == pv["action"] == "keep"
            pv["reason"] += " " + ov["reason"]
        # Peer first preserves all reviewed peer check wording and key order.
        entry = audit["activeContracts"][key]
        other = ours_audit["activeContracts"][key]
        allowed = {"nodeSha256","reviewBasis","sourceChecks","previousReview"}
        assert set(entry) <= allowed and set(other) <= allowed, ("unresolved source-review schema", key)
        assert {"nodeSha256","reviewBasis","sourceChecks"} <= set(entry)
        if "previousReview" not in entry and "previousReview" in other:
            entry["previousReview"] = other["previousReview"]
        entry["nodeSha256"] = digest(N[key])
        entry["reviewBasis"] = unique(entry["reviewBasis"] + other["reviewBasis"] + [HISTORY] +
            ([REFEREED_NODE] if key == editorial_override["node"] else []))
        entry["sourceChecks"] = unique(entry["sourceChecks"] + other["sourceChecks"])
        # Peer previousReview is retained; both shared authorities are in immutable history.

    shared_sources = set(audit["sourceSha256"]) & set(ours_audit["sourceSha256"])
    assert all(audit["sourceSha256"][p] == ours_audit["sourceSha256"][p] for p in shared_sources), "source hash conflict"
    added_sources = []
    for path, value in ours_audit["sourceSha256"].items():
        if path not in audit["sourceSha256"]:
            audit["sourceSha256"][path] = value
            added_sources.append(path)
    for key, value in ours_audit.items():
        if key not in audit:
            audit[key] = copy.deepcopy(value)
    audit["nativeProofSimplificationRound2Peer230Integration"] = integration
    audit["activeNodeCount"] = len(N)
    audit["activeEdgeCount"] = sum(len(n["needs"]) for n in N.values())
    audit["statusCounts"] = dict(Counter(n["status"] for n in N.values()))
    assert [k for k in audit if k in original_audit_order] == original_audit_order
    assert set(audit["activeContracts"]) == set(N)
    assert all(audit["activeContracts"][k]["nodeSha256"] == digest(N[k]) for k in N)

    layout = read(PEER, "blueprint/frozen_layout.json")
    graph = next(x for x in layout["children"] if x["attributes"].get("id") == "graph0")
    original_graph = copy.deepcopy(graph)
    frozen_nodes = {x["attributes"]["id"][5:]:x for x in graph["children"]
        if x["attributes"].get("class") == "node"}
    peer_edges = {title(x):x for x in graph["children"] if x["attributes"].get("class") == "edge"}
    own_layout = read(OURS, "blueprint/frozen_layout.json")
    own_graph = next(x for x in own_layout["children"] if x["attributes"].get("id") == "graph0")
    own_edges = {title(x):x for x in own_graph["children"] if x["attributes"].get("class") == "edge"}
    own_nodes = {x["attributes"]["id"][5:]:x for x in own_graph["children"] if x["attributes"].get("class") == "node"}
    final_edges = {dep+"->"+key for key, n in N.items() for dep in n["needs"]}
    graph["children"] = [x for x in graph["children"] if
        not (x["attributes"].get("class") == "node" and x["attributes"]["id"][5:] in REMOVALS)
        and not (x["attributes"].get("class") == "edge" and title(x) not in final_edges)]
    edge_origins = {}
    for edge in sorted(final_edges-set(peer_edges)):
        a, b = edge.split("->")
        if edge in own_edges:
            assert centre(own_nodes[a]) == centre(frozen_nodes[a])
            assert centre(own_nodes[b]) == centre(frozen_nodes[b])
            value = copy.deepcopy(own_edges[edge])
            edge_origins[edge] = "exact our-commit edge object"
        else:
            value = new_edge(a, b, frozen_nodes)
            edge_origins[edge] = "reviewed reconstruction new_edge helper on peer positions"
        graph["children"].insert(0, value)
    resulting_nodes = {x["attributes"]["id"][5:]:x for x in graph["children"] if x["attributes"].get("class") == "node"}
    resulting_edges = {title(x):x for x in graph["children"] if x["attributes"].get("class") == "edge"}
    assert set(resulting_nodes) == set(N) and set(resulting_edges) == final_edges
    assert all(resulting_nodes[k] == frozen_nodes[k] for k in N)
    assert all(resulting_edges[k] == peer_edges[k] for k in final_edges & set(peer_edges))
    assert {k:v for k,v in graph.items() if k != "children"} == {k:v for k,v in original_graph.items() if k != "children"}
    areas = read(PEER, "blueprint/layout_areas.json")
    for area in areas["areas"]:
        for panel in area["panels"]:
            panel["nodeIds"] = [k for k in panel["nodeIds"] if k not in REMOVALS]
    frozen = {"groups":result["meta"]["groups"],"nodes":[
        {k:n[k] for k in ("id","title","group","needs")} for n in result["nodes"]]}
    objects = {
        "blueprint/milestones.json": result,
        "blueprint/atomic/catalogue.json": catalogue,
        "blueprint/atomic/decisions.json": decisions,
        "blueprint/math-references.json": references,
        AUDIT: audit,
        "blueprint/frozen.json": frozen,
        "blueprint/frozen_layout.json": layout,
        "blueprint/layout_areas.json": areas,
        HISTORY: history,
    }
    lock = read(PEER, "blueprint/frozen.lock.json")
    lock.update(date="2026-12-10", reason=lock["reason"]+
        " Integrated the separately reviewed eight round2 retirements; all surviving peer node/old-edge objects retained.",
        nodes=len(N), edges=len(final_edges))
    for file in ("frozen.json","frozen_layout.json","layout_areas.json"):
        lock["files"][file] = sha(encoded(objects["blueprint/"+file]))
    objects["blueprint/frozen.lock.json"] = lock
    binding = read(OURS, PACKET+"/source-bindings.json")
    sources = copy.deepcopy(binding["sources"])
    for key in sorted(SHARED):
        for check in audit["activeContracts"][key]["sourceChecks"]:
            path = check["path"]
            value = audit["sourceSha256"][path]
            assert path not in sources or sources[path] == value
            sources[path] = value
    source_bindings = dict(pins, sources=sources,
        sourceHashUnion={"sharedIdentical":len(shared_sources),"addedFromOurs":added_sources,
            "resultCount":len(audit["sourceSha256"])},
        sharedNodeSha256={k:digest(N[k]) for k in sorted(SHARED)},
        refereedEvidenceArtifact={"path":REFEREED_NODE,"sha256":REFEREED_NODE_SHA256},
        originalBinding={"path":PACKET+"/source-bindings.json","sha256":sha(raw(OURS,PACKET+"/source-bindings.json"))},
        originalReviewSha256=binding["mathematicalReviewSha256"],
        freshCompilationClaimed=False,newLeanSources=0)
    ledger = dict(pins, beforePeer=dict(Counter(n["status"] for n in P.values())),
        after=dict(Counter(n["status"] for n in N.values())), nodes=len(N),
        removedOpen=sorted(REMOVALS), peerRemovalPreserved=sorted(PEER_REMOVALS),
        changedSurvivingNodes=sorted(changed), overlappingFields=overlap_log,
        refereedEvidenceOverride=copy.deepcopy(editorial_override),
        allPeerOnlyRecordsExact=sorted(changed_peer-SHARED),
        protectedProducerRecordsExact=sorted(PROTECTED),
        checkedConditionalBypasses=omitted, allPriorSurvivingOpenPrerequisitesRetained=True,
        noNewAncestors=True, sourceSupportChanges=support_changes,
        sourceHashUnion=source_bindings["sourceHashUnion"],
        arrows={"before":len(peer_edges),"after":len(final_edges),
            "added":sorted(final_edges-set(peer_edges)),
            "removed":sorted(set(peer_edges)-final_edges),"newEdgeOrigins":edge_origins},
        frozenNodeObjectsPreserved=len(N), frozenOldEdgeObjectsPreserved=len(final_edges&set(peer_edges)),
        manuscriptPolicy="No manuscript, generated renderer, Lean source, README or leftover-plan output is written.",
        peerManuscriptSha256={p:sha(raw(PEER,p)) for p in (
            "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex",
            "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf")},
        unresolvedFields=[], freshCompilationClaimed=False)
    own_artifacts = {"ledger-peer230.json":encoded(ledger),
        "source-bindings-peer230.json":encoded(source_bindings)}
    output = {p:encoded(value) for p,value in objects.items()}
    # Preserve both original histories verbatim. Peer atomic manifest is historical metadata.
    for commit, path in ((OURS, INITIAL_HISTORY), (PEER, PEER_HISTORY),
                         (PEER, "blueprint/atomic/manifest.json")):
        output[path] = raw(commit, path)
    assert not any(p.startswith(("paper/","JainFirst/")) for p in output)
    summary = {"pins":pins,"nodes":len(N),"statusCounts":ledger["after"],
        "arrows":len(final_edges),"changedSurvivingNodes":len(changed),
        "sharedNodeSha256":source_bindings["sharedNodeSha256"],
        "reusedOurEdges":sum(v.startswith("exact") for v in edge_origins.values()),
        "createdNewEdges":sum(not v.startswith("exact") for v in edge_origins.values()),
        "unresolvedFields":[], "outputFileCount":len(output),
        "outputSha256":{p:sha(value) for p,value in output.items()},
        "ownArtifactSha256":{p:sha(value) for p,value in own_artifacts.items()}}
    if not args.check_only:
        own_dir = (repo/OWN).resolve()
        target = (args.output_root or own_dir/"packet").resolve()
        assert target.is_relative_to(own_dir) and target != own_dir, (
            "Packet output must stay below this agent's own directory", target)
        for path, value in output.items():
            dest = target/path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(value)
        for name, value in own_artifacts.items():
            (own_dir/name).write_bytes(value)
        summary["packetRoot"] = str(target)
    print(json.dumps(summary,ensure_ascii=False,indent=2))


if __name__ == "__main__":
    main()
