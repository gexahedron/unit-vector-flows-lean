#!/usr/bin/env python3
"""Emit only a SHA-gated review packet for the two minimal boundary-weight cuts.

Reads immutable Git objects and exact referee/current-source bytes. There is no
apply mode, compiler invocation, cache access or Git mutation. All writes stay in
this script's own directory.
"""
import argparse, ast, copy, hashlib, json, subprocess
from collections import Counter
from pathlib import Path

BASE = "58abe02da7f225570adffc57046f083269e20a33"
GRAPH_SHA = "16aadeee805a8ac9f858df602c7aa0dfd97c34be70235faba7f06dc4a3ace903"
OWN = "docs/research/boundary-weight-simplification-20261210/agents/weight-migration"
REFEREE = "docs/research/boundary-weight-simplification-20261210/agents/weight-cuts-referee"
REVIEW_SHA = "071bff261b274404eabe11694427b8e6a95b7ec7fd1cac9a2457a525ef153bc4"
REPORT_SHA = "3794f070bd89f8816c3b345819827568c767db82c2bc42f3782218a6d182840c"
HELPER = "blueprint/evidence/open-obligation-reduction-20261210/checkers/reconstruct.py"
AUDIT = "blueprint/evidence/complete-source-audit.json"
HISTORY = "blueprint/atomic/history/boundary-weight-simplification-20261210-before.json"
CAMPAIGN = "boundaryWeightSimplification20261210"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2)+"\n").encode()


def closure(nodes):
    memo, visiting = {}, set()
    def go(key):
        assert key in nodes, ("dangling prerequisite", key)
        assert key not in visiting, ("cycle", key)
        if key in memo:
            return memo[key]
        visiting.add(key)
        value = set(nodes[key]["needs"])
        for dep in nodes[key]["needs"]:
            value.update(go(dep))
        visiting.remove(key)
        memo[key] = value
        return value
    for key in nodes:
        go(key)
    return memo


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    repo = args.repo.resolve()
    own = (repo/OWN).resolve()
    assert Path(__file__).resolve().parent == own, "script must stay in its owned directory"
    def raw(path):
        return subprocess.check_output(["git", "show", BASE+":"+path], cwd=repo)
    def read(path):
        return json.loads(raw(path))
    def unique(rows):
        result=[]
        for row in rows:
            if row not in result:
                result.append(copy.deepcopy(row))
        return result
    # Reuse only the established pure action-digest and SVG-title helpers.
    helper_raw = raw(HELPER)
    wanted = {"sha", "digest", "title"}
    definitions = [n for n in ast.parse(helper_raw).body
        if isinstance(n, ast.FunctionDef) and n.name in wanted]
    assert {n.name for n in definitions} == wanted
    env = {"hashlib":hashlib, "json":json, "SVG":"{http://www.w3.org/2000/svg}"}
    exec(compile(ast.Module(body=definitions,type_ignores=[]), BASE+":"+HELPER, "exec"), env)
    digest, title = env["digest"], env["title"]

    review_raw = (repo/REFEREE/"verification.json").read_bytes()
    referee_report_raw = (repo/REFEREE/"report.md").read_bytes()
    assert sha(review_raw) == REVIEW_SHA and sha(referee_report_raw) == REPORT_SHA
    review = json.loads(review_raw)
    assert review["baseline"] == BASE and review["baselineMilestonesSha256"] == GRAPH_SHA
    assert review["newActions"] == [] and review["survivingStatusChanges"] == []
    assert review["noLeanCompilationOrNewAcceptanceClaimed"] is True
    assert review["unqualifiedPositiveWeightHeadUsed"] is False
    assert sha(raw("blueprint/milestones.json")) == GRAPH_SHA
    old = read("blueprint/milestones.json")
    originals = {n["id"]:n for n in old["nodes"]}
    assert len(originals) == 761
    assert Counter(n["status"] for n in originals.values()) == review["before"]
    retired = set(review["removedOpen"]+review["removedProvedOnly"])
    proposed = review["proposedConsumerRecords"]
    assert len(retired) == 10 and len(proposed) == 2
    assert set(proposed) == set(review["changedSurvivingNodeIds"])
    assert all(originals[k] == review["oldRecords"][k] for k in retired)
    assert all(originals[k]["status"] == "open" for k in review["removedOpen"])
    assert all(originals[k]["status"] == "proved" for k in review["removedProvedOnly"])
    for key, node in proposed.items():
        assert node["status"] == originals[key]["status"] == "open"
        assert {k:v for k,v in node.items() if k not in {"needs","evidence"}} == {
            k:v for k,v in originals[key].items() if k not in {"needs","evidence"}}
        assert node["needs"] == review["candidateConsumerNeeds"][key]
    assert proposed["pair-square--curved-identity"]["needs"] == ["strip-gluing","canonical-stage-count"]
    assert proposed["pair-square--local-height-curvature"]["needs"] == ["strip-gluing"]

    # All thirty source bytes are provenance bindings; absent acceptance stays absent.
    source_bindings = copy.deepcopy(review["sourceBindings"])
    assert len(source_bindings) == 30
    for path,binding in source_bindings.items():
        baseline_bytes = raw(path)
        assert (repo/path).read_bytes() == baseline_bytes, ("current source drift",path)
        assert sha(baseline_bytes) == binding["sha256"]
        blob = hashlib.sha1(b"blob "+str(len(baseline_bytes)).encode()+b"\0"+baseline_bytes).hexdigest()
        assert blob == binding["gitBlob"]
        assert binding["newAcceptanceClaimed"] is False
    authority_bindings=copy.deepcopy(review["acceptedFullClassPotentialAuthorities"])
    for path,binding in authority_bindings.items():
        current=(repo/path).read_bytes()
        assert current == raw(path) and sha(current) == binding["sha256"]
        authority=json.loads(current)
        assert authority["result"] == "PASS"
        for path2,expected in authority["sources_sha256"].items():
            assert sha((repo/path2).read_bytes()) == expected

    data = copy.deepcopy(old)
    data["nodes"] = [copy.deepcopy(proposed.get(n["id"],n)) for n in old["nodes"] if n["id"] not in retired]
    nodes = {n["id"]:n for n in data["nodes"]}
    for alias,members in data["meta"].get("aliases",{}).items():
        data["meta"]["aliases"][alias] = [k for k in members if k not in retired]
    before, after = closure(originals), closure(nodes)
    for key,n in nodes.items():
        assert after[key] == before[key]-retired, ("surviving ancestor drift",key)
        if key not in proposed:
            assert n == originals[key], ("unreviewed active record change",key)
    assert after[data["meta"]["proofRoot"]] | {data["meta"]["proofRoot"]} == set(nodes)
    assert len(nodes) == 751 and Counter(n["status"] for n in nodes.values()) == {"proved":610,"open":132,"conditional":9}
    edges = {dep+"->"+key for key,n in nodes.items() for dep in n["needs"]}
    old_edges_set = {dep+"->"+key for key,n in originals.items() for dep in n["needs"]}
    assert len(edges) == 2008 and edges <= old_edges_set
    assert all(nodes[k] == originals[k] for k in review["unchangedRequiredGeometricInputs"])

    catalogue = read("blueprint/atomic/catalogue.json")
    decisions = read("blueprint/atomic/decisions.json")
    refs = read("blueprint/math-references.json")
    audit = read(AUDIT)
    audit_order = list(audit)
    initial_source_pins=copy.deepcopy(audit["sourceSha256"])
    touched = retired | set(proposed)
    catalogue_map={n["id"]:n for n in catalogue["nodes"]}
    history={"schema":"boundary-weight-before/v1", "baseline":BASE,
        "referee":{"path":REFEREE+"/verification.json","sha256":REVIEW_SHA,
            "reportPath":REFEREE+"/report.md","reportSha256":REPORT_SHA},
        "originalAliases":copy.deepcopy(old["meta"].get("aliases",{})),
        "originalNodes":{k:copy.deepcopy(originals[k]) for k in sorted(touched)},
        "originalCatalogueRecords":{k:copy.deepcopy(catalogue_map[k]) for k in sorted(touched)},
        "originalDecisions":{k:copy.deepcopy(decisions["nodes"][k]) for k in sorted(touched)},
        "originalMathReferences":{k:copy.deepcopy(refs["nodes"][k]) for k in sorted(touched)},
        "originalSourceReviews":{k:copy.deepcopy(audit["activeContracts"][k]) for k in sorted(touched)},
        "originalActiveSupportRecords":[],
        "proofPreservation":"No Lean source, existing source digest or prior accepted proof JSON is changed or deleted."}
    for i,n in enumerate(catalogue["nodes"]):
        if n["id"] in proposed:
            catalogue["nodes"][i]=copy.deepcopy(proposed[n["id"]])
    for packet_key,packet in catalogue.get("sourceEvidence",{}).items():
        if packet.get("current"):
            for i,record in enumerate(packet.get("records",[])):
                if retired & set(record.get("activeSupport",[])):
                    history["originalActiveSupportRecords"].append({"packet":packet_key,"index":i,"record":copy.deepcopy(record)})
                    record["activeSupport"]=[k for k in record["activeSupport"] if k not in retired]
    for key in sorted(retired):
        assert catalogue_map[key] == originals[key]
        decisions["nodes"][key]={"action":"preserve-only","reason":
            "Retired by the independently reviewed unchanged class-preserving tagged-boundary route; retain the exact original action, source references and acceptance history in "+HISTORY+". No Lean proof is deleted or discredited."}
        refs["nodes"].pop(key)
        audit["activeContracts"].pop(key)

    common=[
        ("JainFirst/Unconditional/DiscFaceBuildings/Face.lean","discFaceBuilding_class",
         "The exact given disc-face class is its stationary principal class zero plus its same full physical disc insertion; actual selected-family collar class attachment remains Open."),
    ]
    ordinary=[
        ("JainFirst/Unconditional/BrokenEndAcceptance/Stage.lean","stripClassWithLabels_stageCollarStrip",
         "Readback of the same chosen coherent ordinary collar, full chords and labelled class; no older pointwise correction family is substituted."),
        ("JainFirst/Unconditional/NativeRetainedUnaryGeometry/Stage.lean","class_transport",
         "Original Dart E ambient, Option(Finset E) labels and same full class, including the empty stage."),
        ("JainFirst/Pairwise/NativeGraphModuli.lean","canonicalStageCounts_matrix",
         "Original complete finite native carrier and original coefficient matrix; tags and multiplicity remain unchanged."),
        ("JainFirst/Pairwise/GraphVertexRoundWeights.lean","stageExponent_vertexDisc",
         "Original inverse-exponent character on every full vertex-boundary disc class, including the empty-stage product."),
        ("JainFirst/Pairwise/GraphStageDiscDegrees.lean","stageExponent_stageDisc",
         "Original inverse-exponent character on every full stage-boundary disc class."),
        ("JainFirst/Pairwise/GraphVertexRoundDiscPotential.lean","unitBranes_evaluate",
         "Existing all-class physical boundary-brane evaluation for the original graph character."),
        ("JainFirst/Pairwise/GraphStageRoundPotential.lean","unitBranes_stage_weight",
         "Same original upper-boundary potential units and full stage disc class; no replacement coefficient gauge."),
    ]
    local=[
        ("JainFirst/Unconditional/BrokenEndAcceptance/Trine.lean","stripClassWithLabels_trineCollarStrip",
         "Same selected local S and coherent recovery; ordered input/output classes retain their original labelled full classes."),
        ("JainFirst/Pairwise/TrineLowEnergyWeights.lean","trineModuliWeight_mk",
         "Original local Fin 3 coefficient units and native quotient weight, separately from graph Dart E coefficients."),
        ("JainFirst/Pairwise/NativeCoefficientAssembly.lean","nativePolygonWeight_add",
         "Original character applied to the signed sum of the same ordered component classes; no quotient of tags by equal weights."),
        ("JainFirst/Pairwise/NativeCoefficientAssembly.lean","nativePolygonWeight_attach_disc",
         "Original local character of the same full disc insertion and stationary principal unit coefficient."),
        ("JainFirst/Pairwise/NativeHeightTrineBoundaryPotentials.lean","boundaryBackground_eq_original",
         "Accepted exact original ambient background for the selected local datum."),
        ("JainFirst/Pairwise/NativeHeightTrineBoundaryPotentials.lean","boundaryBranes_evaluate",
         "Accepted universal physical readback on both boundary sides and every full original relative disc class, at the same local Fin 3 units."),
    ]
    new_checks={}
    import re
    for key in sorted(proposed):
        entry=audit["activeContracts"][key]
        entry["nodeSha256"]=digest(nodes[key])
        entry["reviewBasis"]=unique(entry["reviewBasis"]+[REFEREE+"/verification.json",REFEREE+"/report.md",HISTORY,OWN+"/report.md"])
        specs=common+(ordinary if key=="pair-square--curved-identity" else local)
        rows=[]
        for path,decl,hyp in specs:
            assert path in source_bindings and path in initial_source_pins
            assert initial_source_pins[path] == source_bindings[path]["sha256"]
            text=raw(path).decode()
            match=re.search(r"\b(?:theorem|def|structure|abbrev)\s+"+re.escape(decl)+r"\b",text)
            assert match,(path,decl)
            rows.append({"path":path,"declaration":decl,"line":text.count("\n",0,match.start())+1,
                "materialHypotheses":hyp,"qualificationBoundary":"Existing accepted/source-reviewed API readout only; no new Lean, helper or curvature acceptance is granted."})
        entry["sourceChecks"]=unique(entry["sourceChecks"]+rows)
        entry["previousReview"]=HISTORY+"#/originalSourceReviews/"+key
        new_checks[key]=copy.deepcopy(rows)
        decisions["nodes"][key]={"action":"keep","reason":"Same Open curved identity and native carriers; use the independently reviewed same-class/same-character consequence of the unchanged Open tagged-boundary premise. No source-only status promotion."}
    assert audit["sourceSha256"] == initial_source_pins, "existing global source pin inventory must stay exact"
    assert set(audit["activeContracts"]) == set(nodes)
    assert all(audit["activeContracts"][k]["nodeSha256"]==digest(n) for k,n in nodes.items())
    # Detect accidental mutable before-snapshot aliases before publication.
    pristine=read(AUDIT)
    assert all(history["originalSourceReviews"][k]==pristine["activeContracts"][k] for k in touched)

    summary={"baseline":BASE,"referee":REFEREE+"/verification.json","refereeSha256":REVIEW_SHA,
        "history":HISTORY,"retiredOpen":review["removedOpen"],"retiredProved":review["removedProvedOnly"],
        "changedSurvivingNodes":sorted(proposed),"newActions":[],"statusPromotions":[],
        "taggedBoundaryCorrespondenceAndDiscClassAdditionRemainOpen":True,
        "freshCompilationOrNewTheoremAcceptanceClaimed":False,"canonicalApplySupported":False}
    data["meta"][CAMPAIGN]=copy.deepcopy(summary)
    audit[CAMPAIGN]=copy.deepcopy(summary)
    audit["activeNodeCount"]=751; audit["activeEdgeCount"]=2008
    audit["statusCounts"]=dict(Counter(n["status"] for n in nodes.values()))
    assert [k for k in audit if k in audit_order] == audit_order

    layout=read("blueprint/frozen_layout.json")
    graph=next(c for c in layout["children"] if c["attributes"].get("id")=="graph0")
    old_graph=copy.deepcopy(graph)
    old_node_objects={c["attributes"]["id"][5:]:copy.deepcopy(c) for c in graph["children"] if c["attributes"].get("class")=="node"}
    old_edge_objects={title(c):copy.deepcopy(c) for c in graph["children"] if c["attributes"].get("class")=="edge"}
    assert set(old_edge_objects)==old_edges_set
    graph["children"]=[c for c in graph["children"] if not (
        c["attributes"].get("class")=="node" and c["attributes"]["id"][5:] in retired) and not (
        c["attributes"].get("class")=="edge" and title(c) not in edges)]
    kept_nodes={c["attributes"]["id"][5:]:c for c in graph["children"] if c["attributes"].get("class")=="node"}
    kept_edges={title(c):c for c in graph["children"] if c["attributes"].get("class")=="edge"}
    assert set(kept_nodes)==set(nodes) and set(kept_edges)==edges
    assert all(kept_nodes[k]==old_node_objects[k] for k in nodes)
    assert all(kept_edges[k]==old_edge_objects[k] for k in edges)
    decorative=lambda g:[c for c in g["children"] if c["attributes"].get("class") not in {"node","edge"}]
    assert decorative(graph)==decorative(old_graph), "all panel/area/background drawings must stay exact"
    areas=read("blueprint/layout_areas.json")
    empty_panels=[];newly_empty=[];empty_areas=[]
    for area in areas["areas"]:
        for panel in area["panels"]:
            before_members=panel["nodeIds"][:]
            panel["nodeIds"]=[k for k in before_members if k not in retired]
            if not panel["nodeIds"]:
                empty_panels.append({"area":area["id"],"panel":panel["id"]})
                if before_members:
                    newly_empty.append({"area":area["id"],"panel":panel["id"],"retiredMembers":before_members})
        if not any(panel["nodeIds"] for panel in area["panels"]):
            empty_areas.append(area["id"])
    frozen={"groups":data["meta"]["groups"],"nodes":[{k:n[k] for k in ("id","title","group","needs")} for n in data["nodes"]]}
    manifest=read("blueprint/atomic/manifest.json");manifest[CAMPAIGN]=copy.deepcopy(summary)
    objects={"blueprint/milestones.json":data,"blueprint/atomic/catalogue.json":catalogue,
        "blueprint/atomic/decisions.json":decisions,"blueprint/math-references.json":refs,
        AUDIT:audit,HISTORY:history,"blueprint/frozen.json":frozen,
        "blueprint/frozen_layout.json":layout,"blueprint/layout_areas.json":areas,
        "blueprint/atomic/manifest.json":manifest}
    lock=read("blueprint/frozen.lock.json")
    lock.update(date="2026-12-10",nodes=751,edges=2008,
        reason=lock["reason"]+" Reviewed minimal boundary-weight cuts; every surviving node, retained arrow and panel/area drawing remains exact.")
    for name in ("frozen.json","frozen_layout.json","layout_areas.json"):
        lock["files"][name]=sha(encode(objects["blueprint/"+name]))
    objects["blueprint/frozen.lock.json"]=lock
    for key in retired:
        assert next(n for n in catalogue["nodes"] if n["id"]==key)==originals[key]
    assert set(refs["nodes"])==set(nodes)

    outputs={p:encode(v) for p,v in objects.items()}
    assert not any(p.startswith(("JainFirst/","paper/")) for p in outputs)
    binding={"baseline":BASE,"referee":{"path":REFEREE+"/verification.json","sha256":REVIEW_SHA,
        "reportPath":REFEREE+"/report.md","reportSha256":REPORT_SHA},
        "helper":{"path":HELPER,"commit":BASE,"sha256":sha(helper_raw)},
        "sources":source_bindings,"acceptedPhysicalPotentialAuthorities":authority_bindings,
        "changedNodeSha256":{k:digest(nodes[k]) for k in sorted(proposed)},
        "addedSourceChecks":new_checks,"allPriorGlobalSourceDigestsExact":True,
        "genericNaturalityQualification":review["typedBridgeRule"],
        "excludedUnqualifiedHeads":["TrineHeightCriticalWeight helper heads","new PositiveFaceWeighted heads"],
        "newAcceptanceClaimed":False}
    ledger={"baseline":BASE,"before":review["before"],"after":review["after"],"nodes":751,
        "retiredOpen":review["removedOpen"],"retiredProved":review["removedProvedOnly"],
        "changedSurvivingNodes":sorted(proposed),"newActions":[],"survivingStatusChanges":[],
        "allOtherActiveRecordsExact":True,"allPreviousSurvivingAncestorsPreserved":True,
        "exactTargetClosure":True,"DAG":True,"survivingFrozenNodesExact":751,"retainedFrozenEdgesExact":2008,
        "arrows":{"before":2038,"after":2008,"added":[],"removed":sorted(old_edges_set-edges)},
        "allDrawingsPreserved":True,"emptyPanels":empty_panels,"newlyEmptyPanels":newly_empty,"emptyAreas":empty_areas,
        "sourcePreservation":"All ten exact originals, references and reviews are archived; Lean/old accepted evidence files stay untouched.",
        "newAcceptanceClaimed":False,"canonicalApplySupported":False}
    bindings_bytes=encode(binding);ledger_bytes=encode(ledger)
    report=("# Minimal boundary-weight migration packet\n\n"
        "Prepared from immutable baseline `"+BASE+"` and the exact independent referee JSON SHA-256 `"+REVIEW_SHA+"`. "
        "This is a packet-only metadata migration. There is no apply mode, Lean invocation, cache operation, Git mutation or new theorem acceptance.\n\n"
        "Exactly two Open records and eight newly unused Formalized records retire. The exact two referee consumer records are used; their statements, assumptions and Open statuses remain unchanged. "
        "No unused parent is forwarded. Ordinary graph Dart E and local Fin 3 character readbacks remain separate, and the actual multiplicity-sensitive class-preserving tagged boundary correspondence and disc-class-addition obligations stay Open. "
        "No proper-ray, weighted or base wrapper is adopted or credited.\n\n"
        "The packet contains 751 active nodes: **610 Formalized, 132 Open, 9 Conditional; 2008 arrows**. Every previous surviving ancestor is preserved, the target closure is exact and the graph is acyclic. "
        "All 751 surviving frozen node objects and all 2008 retained arrow objects remain exactly baseline objects; no new edge is created. All existing area/panel/background drawings are preserved, and memberships only lose retired nodes.\n\n"
        "Exact before records, catalogue entries, decisions, references and source reviews for all ten retired records and two consumers are deep-copied to `"+HISTORY+"`. "
        "Retired catalogue records remain unchanged and preserve-only. Every old global source fingerprint remains exact; existing accepted proof JSONs and Lean files are not output files. "
        "Thirty exact source bindings are checked against both immutable baseline blobs and current bytes; source absence from an acceptance inventory does not imply acceptance. "
        "New active source-check references use only existing pinned original/generic APIs, with no new helper qualification.\n\n"
        "Empty panels: `"+json.dumps(empty_panels,separators=(",",":"))+"`. Newly empty panels: `"+json.dumps(newly_empty,separators=(",",":"))+"`. Empty areas: `"+json.dumps(empty_areas)+"`. "
        "Their drawings are intentionally retained. Root must review and run the canonical builder before any application.\n\n"
        "Reproduce with `python3 "+OWN+"/prepare_weight_packet.py --repo <checkout>`; `--check-only` validates without writing. "
        "All writes are confined to this writer-owned directory.\n")
    own_files={"ledger.json":ledger_bytes,"sourcebindings.json":bindings_bytes,"report.md":report.encode()}
    result={"baseline":BASE,"nodes":751,"statusCounts":ledger["after"],"arrows":2008,
        "canonicalApplySupported":False,"outputSha256":{p:sha(v) for p,v in outputs.items()},
        "ownArtifactSha256":{p:sha(v) for p,v in own_files.items()},
        "emptyPanels":empty_panels,"newlyEmptyPanels":newly_empty,"emptyAreas":empty_areas}
    if not args.check_only:
        target=own/"packet"
        assert target.resolve().is_relative_to(own)
        for path,value in outputs.items():
            dest=target/path;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(value)
        for path,value in own_files.items():
            (own/path).write_bytes(value)
        (own/"summary.json").write_bytes(encode(result))
        result["packetRoot"]=str(target)
    print(json.dumps(result,ensure_ascii=False,indent=2))


if __name__ == "__main__":
    main()
