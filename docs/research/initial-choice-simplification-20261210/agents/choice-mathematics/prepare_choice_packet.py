#!/usr/bin/env python3
"""Emit a review packet only; final mode requires merged sources and explicit acceptance."""
import argparse, ast, copy, hashlib, json, math, re, subprocess
from collections import Counter
from pathlib import Path

GRAPH_BASE = "5248247e1a24878df4f141b0153b37a42d0ecb72"
GRAPH_SHA = "3edbcc8c0b9252545ed759b32d11d7c57b13908e037a885e157fffb2fa109258"
PR185_MERGE = "26c3ec3e"
PR185_SOURCE = "70f879b8eedad0d8814643051272a71b029b7fcc"
PR162_AUTHOR = "a50feaf683c5dc5673163447e6b49ac19f1d650d"
REVIEW = "docs/research/initial-choice-simplification-20261210/agents/interior-choice-review/full-choice-ledger-review.json"
REVIEW_SHA = "4a8a3a2ff2e8d1ecf4cf57acfbf0f600bb14a425fc9cb856c21ec09f96de4bbf"
OWN = "docs/research/initial-choice-simplification-20261210/agents/choice-mathematics"
HISTORY = "blueprint/atomic/history/initial-choice-simplification-20261210-before.json"
PACKET = "blueprint/evidence/initial-choice-simplification-20261210"
AUDIT = "blueprint/evidence/complete-source-audit.json"
D032 = "blueprint/evidence/native-interior-charts-d032/acceptance.json"
A185 = "blueprint/evidence/initial-relative-chain-law-20261209/acceptance.json"
HELPERS = "blueprint/evidence/open-obligation-reduction-20261210/checkers/reconstruct.py"
STRONG = "JainFirst/Pairwise/NativeAllStageRetainedConservation.lean"
INITIAL_AUDIT = "JainFirst/Unconditional/InitialRelativeChainLaw/Audit.lean"
BREAKING = "ordinary-low-dimensional-compactification--trine-index-two-breaking"
CHARTS = "ordinary-low-dimensional-compactification--boundary-interior-charts"
RETIRED = "ordinary-low-dimensional-compactification--trine-compactness-selection"
SELECTION = ["varying-vertex-data", "mixed-regularity--selected-weight"]


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2)+"\n").encode()


def closure(nodes):
    done = {}
    def go(key, trail=()):
        assert key in nodes, ("missing prerequisite", key)
        assert key not in trail, ("cycle", trail, key)
        if key not in done:
            value = set(nodes[key]["needs"])
            for dep in nodes[key]["needs"]:
                value.update(go(dep, trail+(key,)))
            done[key] = value
        return done[key]
    for key in nodes:
        go(key)
    return done


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--base", default=GRAPH_BASE, help="Exact merged-main commit; graph bytes must remain baseline")
    parser.add_argument("--plan", action="store_true", help="Unappliable candidate with author-pinned missing sources")
    parser.add_argument("--pr162-review", type=Path)
    parser.add_argument("--pr162-review-sha256")
    parser.add_argument("--output-root", type=Path)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    repo = args.repo.resolve()
    base = subprocess.check_output(["git","rev-parse",args.base], cwd=repo, text=True).strip()
    assert len(base) == 40
    cache = {}
    def maybe_raw(commit, path):
        if (commit,path) not in cache:
            result = subprocess.run(["git","show",commit+":"+path],cwd=repo,capture_output=True)
            cache[(commit,path)] = result.stdout if result.returncode == 0 else None
        return cache[(commit,path)]
    def raw(commit, path):
        value = maybe_raw(commit,path)
        assert value is not None, ("missing Git blob",commit,path)
        return value
    def read(commit, path):
        return json.loads(raw(commit,path))
    def unique(values):
        result = []
        for value in values:
            if value not in result:
                result.append(copy.deepcopy(value))
        return result

    # Load only the already reviewed pure hash/geometry helpers from immutable Git.
    helper_raw = raw(GRAPH_BASE, HELPERS)
    names = {"sha","digest","unique","descendants","title","shape","centre","item","new_edge"}
    definitions = [n for n in ast.parse(helper_raw).body if isinstance(n,ast.FunctionDef) and n.name in names]
    assert {n.name for n in definitions} == names
    env = {"hashlib":hashlib,"json":json,"math":math,"SVG":"{http://www.w3.org/2000/svg}"}
    exec(compile(ast.Module(body=definitions,type_ignores=[]), GRAPH_BASE+":"+HELPERS,"exec"),env)
    digest,title,new_edge = env["digest"],env["title"],env["new_edge"]

    review_raw = (repo/REVIEW).read_bytes()
    assert sha(review_raw) == REVIEW_SHA, "independent exact-record review changed"
    review = json.loads(review_raw)
    assert review["baselineGraphCommit"] == GRAPH_BASE and review["baselineGraphSha256"] == GRAPH_SHA
    assert sha(raw(GRAPH_BASE,"blueprint/milestones.json")) == GRAPH_SHA
    assert raw(base,"blueprint/milestones.json") == raw(GRAPH_BASE,"blueprint/milestones.json"), "base graph drift"
    old = read(base,"blueprint/milestones.json")
    original = {n["id"]:n for n in old["nodes"]}
    assert original[RETIRED] == review["retireRecord"]
    assert Counter(n["status"] for n in original.values()) == {"proved":616,"open":136,"conditional":10}
    proposed = review["proposedRecords"]
    assert set(proposed) == {BREAKING,CHARTS,*SELECTION}
    assert proposed[BREAKING]["statement"] == original[BREAKING]["statement"]
    assert proposed[CHARTS]["statement"] == original[CHARTS]["statement"]
    assert proposed[CHARTS]["assumptions"] == original[CHARTS]["assumptions"]
    for key in SELECTION:
        assert proposed[key]["statement"] == original[key]["statement"]
        assert proposed[key]["needs"] == original[key]["needs"]
        assert "min(originalBeta, kappaCritical)" in proposed[key]["evidence"]

    # Explicit, bounded acceptance gates. No artifact correctness is inferred from source text.
    receipt185_commit = base if maybe_raw(base,A185) is not None else PR185_MERGE
    receipt185_raw = raw(receipt185_commit,A185)
    receipt185 = json.loads(receipt185_raw)
    assert receipt185["status"] == "accepted" and receipt185["sourceCommit"] == PR185_SOURCE
    assert receipt185["independentChecks"] == 32
    assert receipt185["sourceSha256"][STRONG] == sha(raw(base,STRONG))
    gates = {"planOnly":args.plan,"baseCommit":base,
        "pr185":{"status":"accepted","receiptCommit":receipt185_commit,"path":A185,"sha256":sha(receipt185_raw)},
        "pr162":{"status":"PENDING_FINAL_REVIEW_AND_MERGED_SOURCE","authorSourcePin":PR162_AUTHOR},
        "rootMustApproveBeforeApply":True,"canonicalApplySupported":False}
    review162_path = None
    if not args.plan:
        assert receipt185_commit == base, "final base must contain merged PR185 acceptance"
        assert args.pr162_review and args.pr162_review_sha256, "final mode requires explicit PR162 final review + byte hash"
        path162 = args.pr162_review.resolve()
        assert path162.is_relative_to(repo)
        bytes162 = path162.read_bytes()
        assert sha(bytes162) == args.pr162_review_sha256
        verdict162 = json.loads(bytes162)
        assert verdict162["artifact_pass"] is True, "PR162 actual-output review not PASS"
        assert verdict162["checks"] and all(c["pass"] is True for c in verdict162["checks"])
        assert "fatal" not in verdict162.get("facts",{})
        assert verdict162["authorHead"] == PR162_AUTHOR
        review162_path = str(path162.relative_to(repo))
        gates["pr162"].update(status="FINAL_ACTUAL_OUTPUT_REVIEW_PASS",
            path=review162_path,sha256=sha(bytes162),source=verdict162["source"])
    owned162 = set(review["sourceChecks"]["pr162SourceSha256"])
    source_roles = {}
    def source(path):
        value = maybe_raw(base,path)
        if value is not None:
            role = base
        else:
            assert args.plan, ("proof source not merged",path)
            role = PR162_AUTHOR if path in owned162 else PR185_SOURCE
            value = raw(role,path)
        source_roles[path] = role
        return value
    for path,binding in review["sourceChecks"]["mainSourceSha256"].items():
        if path.startswith("JainFirst/"):
            assert sha(source(path)) == binding["sha256"], ("reviewed main source drift",path)
    for path,binding in review["sourceChecks"]["pr162SourceSha256"].items():
        assert sha(source(path)) == binding["sha256"], ("PR162 proof drift",path)
    for path,expected in review["sourceChecks"]["additionalSources"].items():
        assert sha(source(path)) == expected, ("critical/choice adapter drift",path)
    for path,expected in receipt185["sourceSha256"].items():
        assert sha(source(path)) == expected
    assert raw(base,D032) == raw(GRAPH_BASE,D032), "original D032 acceptance changed"

    data = copy.deepcopy(old)
    data["nodes"] = [copy.deepcopy(proposed.get(n["id"],n)) for n in old["nodes"] if n["id"] != RETIRED]
    nodes = {n["id"]:n for n in data["nodes"]}
    for key,values in list(data["meta"].get("aliases",{}).items()):
        data["meta"]["aliases"][key] = unique([x for dep in values
            for x in (original[RETIRED]["needs"] if dep == RETIRED else [dep])])
    before,after = closure(original),closure(nodes)
    for key,n in nodes.items():
        assert after[key] == before[key]-{RETIRED}, ("ancestor change",key,after[key]^(before[key]-{RETIRED}))
        if key not in proposed:
            assert n == original[key], ("unreviewed active record change",key)
    assert after[data["meta"]["proofRoot"]] | {data["meta"]["proofRoot"]} == set(nodes)
    assert Counter(n["status"] for n in nodes.values()) == {"proved":618,"open":134,"conditional":9}

    catalogue = read(base,"blueprint/atomic/catalogue.json")
    decisions = read(base,"blueprint/atomic/decisions.json")
    references = read(base,"blueprint/math-references.json")
    audit = read(base,AUDIT)
    original_audit_keys = list(audit)
    changed = set(proposed)
    history = {"baselineGraphCommit":GRAPH_BASE,"integrationBaseCommit":base,
        "referee":{"path":REVIEW,"sha256":REVIEW_SHA},
        "originalAliases":copy.deepcopy(old["meta"].get("aliases",{})),
        "originalNodes":{k:copy.deepcopy(original[k]) for k in sorted(changed|{RETIRED})},
        "originalDecisions":{k:copy.deepcopy(decisions["nodes"][k]) for k in sorted(changed|{RETIRED})},
        "originalMathReferences":{k:copy.deepcopy(references["nodes"][k]) for k in sorted(changed|{RETIRED})},
        "originalSourceReviews":{k:copy.deepcopy(audit["activeContracts"][k]) for k in sorted(changed|{RETIRED})},
        "originalD032Acceptance":{"path":D032,"sha256":sha(raw(base,D032))},
        "gateBoundary":copy.deepcopy(gates)}
    for index,node in enumerate(catalogue["nodes"]):
        if node["id"] in nodes:
            catalogue["nodes"][index] = copy.deepcopy(nodes[node["id"]])
        elif node["id"] == RETIRED:
            catalogue["nodes"][index] = copy.deepcopy(original[RETIRED])
    for packet in catalogue.get("sourceEvidence",{}).values():
        if packet.get("current"):
            for record in packet.get("records",[]):
                if RETIRED in record.get("activeSupport",[]):
                    record["activeSupport"] = [x for x in record["activeSupport"] if x != RETIRED]
    decisions["nodes"][RETIRED] = {"action":"preserve-only",
        "reason":"The stronger three-cap record is not a consumer prerequisite of the chosen same-profile proof. Keep its exact original and reviews in "+HISTORY+
        "; retain the necessary critical cap in the initial selector external beta before the same one packet call."}
    references["nodes"].pop(RETIRED)
    audit["activeContracts"].pop(RETIRED)

    common_checks = [
        (STRONG,"selectedWeightOrder_with_originalPacket_retainedIndex",
         "The exact one initial F/aL/rate/delta/local-system/relative-law tuple and same gap/hAcc/hOff/base-index readout; no arbitrary preselected packet is upgraded."),
        ("JainFirst/Pairwise/TrineHeightCriticalEnergyCompactness.lean","exists_trineHeight_family_uniform_indexTwo_concentration_alternative",
         "Extract positive datum-independent kappaCritical before F; instantiate external beta=min(originalBeta,kappaCritical) in the sole initial call. No producer-dependency edge is added."),
        ("JainFirst/Unconditional/StageRegularity/Main/AllStrips.lean","mixedRegularityAll",
         "Choose only P within the already fixed F/aL/delta family; do not invoke mixedRegularityAllOrder and repeat the packet selector."),
        ("JainFirst/Pairwise/NativeBaseStageRelativeRetainedRegistration.lean","registerInitialBaseProductChoiceRelativeEvidence",
         "The literal Qbase=retainedBaseProductChoice using the same hAcc/hOff; original charts, maps, full ends and delta remain fixed.")]
    breaking_checks = [
        ("Input","RetainedInput","Only original fixed packet, local system, relative law, gap/hAcc/hOff; no target breaking premise."),
        ("Profiles","selected_profile_accounting","Same caller subsequence, centres and profiles; original conservation and finite-chain index law."),
        ("Isolation","isolated_of_actualIndex_one","Certified full index one and same packet's off-centre regularity/end decay at the original weight."),
        ("Breaking","exists_selectedBreaking","Same sigma/c/p; endpoint casts preserve literal maps, energy, class and actual native indices."),
        ("Check","original_selector_retains_fixed_input","Implemented rfl packing of the exact one initial output, retaining every original graph/base witness."),
        ("Check","original_action_expanded","Full original breaking contract, native quotient isolation and original-centre all-order convergence.")]
    for key in sorted(changed):
        n = nodes[key]
        entry = audit["activeContracts"][key]
        entry["nodeSha256"] = digest(n)
        bases = [REVIEW,HISTORY,OWN+"/report.md",A185]
        if review162_path:
            bases.append(review162_path)
        entry["reviewBasis"] = unique(entry["reviewBasis"] + bases)
        specs = common_checks[:]
        if key == BREAKING:
            specs += [("JainFirst/Unconditional/NativeTrineIndexTwoBreaking/"+module+".lean",decl,hyp)
                for module,decl,hyp in breaking_checks]
        if key == CHARTS:
            specs.append(("JainFirst/Unconditional/NativeInteriorCharts/Selected.lean",
                "retainedSelectedInteriorHomeomorphisms",
                "Exact same P, StageWeight, supplied Qbase, regularity, original packet and base cap; no three compactness caps. Original D032 acceptance remains untouched."))
        for path,decl,hyp in specs:
            text = source(path).decode()
            found = re.search(r"\b(?:theorem|def|abbrev|structure)\s+"+re.escape(decl)+r"\b",text)
            assert found,(path,decl)
            row = {"path":path,"declaration":decl,"line":text.count("\n",0,found.start())+1,
                "materialHypotheses":hyp,"qualificationBoundary":"Existing-source readout; explicit external evidence gates govern the two proposed status changes; no new Lean execution."}
            entry["sourceChecks"] = unique(entry["sourceChecks"]+[row])
        entry["previousReview"] = HISTORY+"#/originalSourceReviews/"+key
        decisions["nodes"][key] = {"action":"keep","reason":"Exact independently reviewed same-initial-choice record; qualification gates and unchanged original contracts are preserved in "+HISTORY+"."}
        for path in n["files"]:
            source(path)
        for check in entry["sourceChecks"]:
            source(check["path"])
    for path,role in source_roles.items():
        value = sha(source(path))
        prior = audit["sourceSha256"].get(path)
        assert prior is None or prior == value, ("source hash replacement forbidden",path)
        audit["sourceSha256"][path] = value
    summary = {"baselineGraphCommit":GRAPH_BASE,"integrationBaseCommit":base,
        "referee":REVIEW,"refereeSha256":REVIEW_SHA,"history":HISTORY,
        "retiredOpen":[RETIRED],"openToProved":[BREAKING],"conditionalToProved":[CHARTS],
        "newActions":[],"sameInitialWitnesses":True,"criticalCapRetainedBeforeSelection":True,
        "acceptanceGates":copy.deepcopy(gates),"freshCompilationClaimed":False}
    data["meta"]["initialChoiceSimplification20261210"] = copy.deepcopy(summary)
    audit["initialChoiceSimplification20261210"] = copy.deepcopy(summary)
    audit["activeNodeCount"] = len(nodes)
    audit["activeEdgeCount"] = sum(len(n["needs"]) for n in nodes.values())
    audit["statusCounts"] = dict(Counter(n["status"] for n in nodes.values()))
    assert [k for k in audit if k in original_audit_keys] == original_audit_keys
    assert set(audit["activeContracts"]) == set(nodes)
    assert all(audit["activeContracts"][k]["nodeSha256"] == digest(n) for k,n in nodes.items())

    layout = read(base,"blueprint/frozen_layout.json")
    graph = next(x for x in layout["children"] if x["attributes"].get("id") == "graph0")
    layout_nodes = {x["attributes"]["id"][5:]:x for x in graph["children"] if x["attributes"].get("class") == "node"}
    old_edges = {title(x):x for x in graph["children"] if x["attributes"].get("class") == "edge"}
    edges = {dep+"->"+key for key,n in nodes.items() for dep in n["needs"]}
    graph["children"] = [x for x in graph["children"]
        if not (x["attributes"].get("class") == "node" and x["attributes"]["id"][5:] == RETIRED)
        and not (x["attributes"].get("class") == "edge" and title(x) not in edges)]
    for edge in sorted(edges-set(old_edges)):
        a,b = edge.split("->")
        value = new_edge(a,b,layout_nodes)
        value["attributes"]["id"] = "edge-initial-choice-"+sha(edge.encode())[:16]
        graph["children"].insert(0,value)
    final_nodes = {x["attributes"]["id"][5:]:x for x in graph["children"] if x["attributes"].get("class") == "node"}
    final_edges = {title(x):x for x in graph["children"] if x["attributes"].get("class") == "edge"}
    assert set(final_nodes) == set(nodes) and set(final_edges) == edges
    assert all(final_nodes[k] == layout_nodes[k] for k in nodes)
    assert all(final_edges[k] == old_edges[k] for k in edges&set(old_edges))
    areas = read(base,"blueprint/layout_areas.json")
    for area in areas["areas"]:
        for panel in area["panels"]:
            panel["nodeIds"] = [k for k in panel["nodeIds"] if k != RETIRED]
    frozen = {"groups":data["meta"]["groups"],"nodes":[
        {k:n[k] for k in ("id","title","group","needs")} for n in data["nodes"]]}
    manifest = read(base,"blueprint/atomic/manifest.json")
    manifest["initialChoiceSimplification20261210"] = copy.deepcopy(summary)
    objects = {"blueprint/milestones.json":data,"blueprint/atomic/catalogue.json":catalogue,
        "blueprint/atomic/decisions.json":decisions,"blueprint/math-references.json":references,
        AUDIT:audit,HISTORY:history,"blueprint/frozen.json":frozen,
        "blueprint/frozen_layout.json":layout,"blueprint/layout_areas.json":areas,
        "blueprint/atomic/manifest.json":manifest}
    lock = read(base,"blueprint/frozen.lock.json")
    lock.update(date="2026-12-10",nodes=len(nodes),edges=len(edges),
        reason=lock["reason"]+" Reviewed initial-choice reduction; all surviving node and old-edge objects preserved.")
    for name in ("frozen.json","frozen_layout.json","layout_areas.json"):
        lock["files"][name] = sha(encode(objects["blueprint/"+name]))
    objects["blueprint/frozen.lock.json"] = lock
    binding = {"baselineGraphCommit":GRAPH_BASE,"baseCommit":base,"review":{"path":REVIEW,"sha256":REVIEW_SHA},
        "helper":{"path":HELPERS,"commit":GRAPH_BASE,"sha256":sha(helper_raw)},
        "acceptanceGates":gates,"sources":{p:{"commit":role,"sha256":sha(source(p))} for p,role in sorted(source_roles.items())},
        "originalD032Acceptance":{"path":D032,"sha256":sha(raw(base,D032)),"unchanged":True},
        "changedNodeSha256":{k:digest(nodes[k]) for k in sorted(changed)},
        "freshCompilationClaimed":False}
    ledger = {"before":dict(Counter(n["status"] for n in original.values())),
        "after":dict(Counter(n["status"] for n in nodes.values())),"nodes":len(nodes),
        "retiredOpen":[RETIRED],"changedSurvivingNodes":sorted(changed),"newActions":[],
        "allOtherRecordsExact":True,"allSurvivingAncestorsPreserved":True,"DAG":True,
        "targetClosureComplete":True,"sameInitialWitnesses":True,"criticalCapRetainedBeforeSelection":True,
        "allSurvivingFrozenNodesExact":len(final_nodes),
        "allRetainedFrozenEdgesExact":len(edges&set(old_edges)),
        "arrows":{"before":len(old_edges),"after":len(edges),"added":sorted(edges-set(old_edges)),
            "removed":sorted(set(old_edges)-edges)},"acceptanceGates":gates}
    outputs = {path:encode(value) for path,value in objects.items()}
    assert not any(p.startswith(("JainFirst/","paper/")) for p in outputs)
    own_files = {"migration-ledger.json":encode(ledger),"migration-source-bindings.json":encode(binding)}
    result = {"nodes":len(nodes),"statusCounts":ledger["after"],"arrows":len(edges),
        "planOnly":args.plan,"acceptanceGates":gates,
        "changedNodeSha256":binding["changedNodeSha256"],
        "outputSha256":{p:sha(b) for p,b in outputs.items()},
        "ownArtifactSha256":{p:sha(b) for p,b in own_files.items()}}
    if not args.check_only:
        own = (repo/OWN).resolve()
        target = (args.output_root or own/"packet-choice").resolve()
        assert target.is_relative_to(own) and target != own, "output must stay inside writer-owned packet directory"
        for path,value in outputs.items():
            dest=target/path;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(value)
        for name,value in own_files.items():
            (own/name).write_bytes(value)
        result["packetRoot"] = str(target)
    print(json.dumps(result,ensure_ascii=False,indent=2))


if __name__ == "__main__":
    main()
