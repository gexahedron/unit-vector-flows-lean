#!/usr/bin/env python3
"""Retire the independently reviewed H topology deduction, once, without new nodes.

Default operation is a dry run.  --write records the exact current input
hashes and complete prior contracts before changing proof-plan metadata.
It accepts the graph after the other 6309 reductions, or an integrated
peer graph in which both H coverage applications have already retired.
It does not edit Lean sources, acceptance gates, or frozen node geometry.
"""

import argparse
import copy
import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path
import xml.etree.ElementTree as ET


ROOT = Path(__file__).resolve().parents[3]
DIRECTORY = Path("blueprint/evidence/proof-reduction-6309")
HISTORY = Path("blueprint/atomic/history/proof-reduction-6309-topology-before.json")
REPORT = DIRECTORY / "topology-migration.json"
TOPOLOGY = "continuation-homotopies--parameter-convergence-topology"
COMPOSITION = "continuation-homotopies--composition-coverage"
END = "continuation-homotopies--end-breaking-coverage"
COMMON = "cylindrical-comparison--identify-end-complexes"
CLOSENESS = {
    "continuation-homotopies--composition-closeness",
    "continuation-homotopies--end-breaking-preglue-closeness",
}
REVIEW_PATHS = [
    str(DIRECTORY / "homotopy-topology-review.md"),
    str(DIRECTORY / "homotopy-topology-source-checks.json"),
    str(DIRECTORY / "topology-independent-review.md"),
]
NS = "{http://www.w3.org/2000/svg}"

HELPER = ROOT / DIRECTORY / "migrate.py"
helper_spec = importlib.util.spec_from_file_location("proof_reduction_6309_metadata", HELPER)
helper = importlib.util.module_from_spec(helper_spec)
helper_spec.loader.exec_module(helper)
encoded, sha, counts = helper.encoded, helper.sha, helper.counts
ancestor_sets, edges, node_groups = helper.ancestor_sets, helper.edges, helper.node_groups


OLD_TOPOLOGY_ORDER = (
    "Use the SAME metrizable topology of parameter-convergence-topology. "
    "Compactness is the retained-extraction/finite-tagged-face deduction in "
    "blueprint/evidence/native-proof-simplification-round2-20261210/mathematics.md. "
    "Early density or a boundary atlas is not assumed; the required actual "
    "endpoint collars and parameter-boundary-topology supply those later. "
    "No topology or extraction producer is enlarged."
)
NEW_TOPOLOGY_ORDER = (
    "Use the identical original strip-level convergence predicate, including "
    "the prescribed parameter limits, canonically recentered actual component "
    "maps and physical jets, total-energy convergence and full original class "
    "attachment. The exact metrizable topology on the same carrier is derived "
    "after physical reconstruction from the original punctured collars, as "
    "proved in blueprint/evidence/proof-reduction-6309/homotopy-topology-review.md. "
    "The whole native nonnegative-parameter stratum, including tau=0, retains "
    "its original topology. Original extraction, energy, class, index and "
    "analytic supplier statements are unchanged."
)
COMMON_EVIDENCE = (
    "The original homotopy topology is now a derived conclusion of the same "
    "physical gluing inputs. Topology-free every-tail reconstruction, exact "
    "preglue comparison of physical limits, and native-subsequence arguments "
    "supply the hypotheses of FaceCollars.topology, tendsto_iff_conv, t2Space, "
    "seqCompactSpace and compactSpace. The original tau>=0 native stratum "
    "is unchanged; the native open range and finitely many closed-collar "
    "ranges give second countability and metrizability by the existing "
    "mathlib countable-cover and Urysohn theorems. Both original raw collar "
    "chains remain prerequisites. Native proper escape uses the open locally "
    "real locus and the arbitrary-map interior/end exclusion, not a "
    "compactification. All original class, energy, actual-index, weighted "
    "coordinate and small-value uniqueness work is retained. The complete "
    "original topology statement and assumptions are preserved verbatim in "
    "the topology history and inheritedTopologyContract metadata; their "
    "former no-collars-before-topology chronology is explicitly superseded. "
    "See blueprint/evidence/proof-reduction-6309/homotopy-topology-review.md "
    "and topology-independent-review.md. No new Lean acceptance is claimed."
)
PHYSICAL_EVIDENCE = (
    "The convergence phrase in this same whole-strip estimate is read first "
    "as the identical full original physical predicate: parameter limit, "
    "canonical component positions and all prescribed jets, total-energy "
    "convergence and original full class attachment. Its equivalence with "
    "convergence in the retained metrizable compactification is established "
    "after the physical reconstruction, using the existing FaceCollars "
    "construction. This changes only proof order and supplies no new "
    "analytic premise. Every original predecessor of the former topology "
    "action is retained. See blueprint/evidence/proof-reduction-6309/"
    "homotopy-topology-review.md, sections 1, 3 and 7."
)


def append_once(node, text):
    assert text not in node.get("evidence", ""), "refuse duplicate topology evidence"
    node["evidence"] = node.get("evidence", "").rstrip() + " " + text


def current_commit():
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the reviewed migration")
    parser.add_argument("--expect-milestones-sha256", help="optional exact dry-run input pin")
    args = parser.parse_args()
    assert not (ROOT / HISTORY).exists(), "topology migration already recorded"
    review_hashes = {p: sha((ROOT / p).read_bytes()) for p in REVIEW_PATHS}
    independent = (ROOT / REVIEW_PATHS[2]).read_text()
    assert "PASS" in independent, "independent topology review must record PASS"
    binding = json.loads((ROOT / REVIEW_PATHS[1]).read_text())
    assert binding["retiredAction"] == TOPOLOGY
    review_baseline = binding.get("reviewBaseline", binding.get("sourceCommit"))
    assert re.fullmatch(r"[0-9a-f]{40}", review_baseline)
    pinned_sources = {}
    source_checks = []
    for entry in binding["sourceChecks"]:
        path = entry["path"]
        raw = (ROOT / path).read_bytes()
        assert sha(raw) == entry["sha256"], ("reviewed source changed", path)
        pinned_sources[path] = entry["sha256"]
        for declaration in entry["declarations"]:
            source_checks.append({
                "path": path,
                "declaration": declaration["name"],
                "line": declaration["line"],
                "materialHypotheses": " ".join(entry["materialHypotheses"]),
                "role": "Reviewed existing generic ingredient; full original H suppliers retained",
            })

    names = ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
             "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
             "blueprint/math-references.json", "blueprint/layout_areas.json",
             "blueprint/frozen.json", "blueprint/frozen_layout.json",
             "blueprint/frozen.lock.json"]
    original = {name: (ROOT / name).read_bytes() for name in names}
    milestone_sha = sha(original["blueprint/milestones.json"])
    if args.expect_milestones_sha256:
        assert milestone_sha == args.expect_milestones_sha256, "dry-run input drift"
    data = json.loads(original["blueprint/milestones.json"])
    audit_name = "blueprint/" + data["meta"]["sourceAudit"]
    original[audit_name] = (ROOT / audit_name).read_bytes()
    protected_names = ["blueprint/build.py", "blueprint/template.html",
                       "blueprint/organized_layout.py", "blueprint/route_layout.py",
                       "blueprint/arrow_geometry.py", "blueprint/geometry.py",
                       "tools/lean/ci.py", "tools/lean/lean_gate.py", str(DIRECTORY / "migrate.py")]
    protected = {name: sha((ROOT / name).read_bytes()) for name in protected_names}
    input_commit = current_commit()
    sys.path.insert(0, str(ROOT / "blueprint"))
    import build as builder
    from geometry import assert_geometry
    from route_layout import route_edges

    old = {n["id"]: copy.deepcopy(n) for n in data["nodes"]}
    assert len(old) == len(data["nodes"])
    assert TOPOLOGY in old and old[TOPOLOGY]["status"] == "open"
    assert COMMON in old
    reviewed_action = binding["originalAction"]
    for field in ("id", "statement", "assumptions"):
        assert old[TOPOLOGY].get(field) == reviewed_action.get(field), (
            "unreviewed topology contract drift", field)
    coverage_present = [key in old for key in (COMPOSITION, END)]
    assert coverage_present in ([True, True], [False, False]), (
        "partially retired coverage pair needs an explicit reviewed frontier", coverage_present)
    retired = {TOPOLOGY}
    after = {key: copy.deepcopy(n) for key, n in old.items() if key != TOPOLOGY}
    original_topology_needs = list(old[TOPOLOGY]["needs"])
    assert all(key in after for key in original_topology_needs)
    direct_consumers = {key for key, n in after.items() if TOPOLOGY in n["needs"]}
    assert direct_consumers, "no active consumer of required topology"
    changed = set()
    for key in direct_consumers:
        n = after[key]
        n["needs"] = list(dict.fromkeys(
            replacement for dep in n["needs"]
            for replacement in (original_topology_needs if dep == TOPOLOGY else [dep])))
        changed.add(key)

    if all(coverage_present):
        common_raw_frontier = list(dict.fromkeys(after[COMPOSITION]["needs"] + after[END]["needs"]))
        assert COMPOSITION not in common_raw_frontier and END not in common_raw_frontier
        for key in (COMPOSITION, END):
            after[key]["needs"] = list(common_raw_frontier)
            changed.add(key)
        assembly_consumers = {COMPOSITION, END, COMMON}
        migration_mode = "both original coverage actions active; share their current raw frontier"
    else:
        common_raw_frontier = list(after[COMMON]["needs"])
        assembly_consumers = {COMMON}
        migration_mode = "both coverage applications already retired; use inherited common frontier"
        catalogue_now = json.loads(original["blueprint/atomic/catalogue.json"])
        preserved = {n["id"]: n for n in catalogue_now["nodes"]}
        assert COMPOSITION in preserved and END in preserved, "full retired coverage records missing"
        # A peer's retirement is usable only if BOTH complete raw supplier
        # chains actually reach the surviving common assembly.  Resolve each
        # archived coverage record through any later-retired applications;
        # mere presence of the two historical records is insufficient.
        resolved = {}

        def surviving_frontier(key, resolving=()):
            if key in after:
                return {key}
            assert key not in resolving, ("cyclic archived supplier chain", resolving, key)
            if key in resolved:
                return resolved[key]
            if key == TOPOLOGY:
                inputs = original_topology_needs
            else:
                assert key in preserved, ("unresolved retired coverage supplier", key)
                inputs = preserved[key]["needs"]
            frontier = set()
            for dep in inputs:
                frontier.update(surviving_frontier(dep, resolving + (key,)))
            resolved[key] = frontier
            return frontier

        common_ancestors = ancestor_sets(after)[COMMON]
        for coverage in (COMPOSITION, END):
            required_frontier = surviving_frontier(coverage)
            assert required_frontier <= common_ancestors, (
                "retired coverage raw suppliers missing from common assembly",
                coverage, sorted(required_frontier - common_ancestors))

    chronology_edits = []
    touched = direct_consumers | assembly_consumers | (CLOSENESS & after.keys())
    for key in sorted(touched):
        n = after[key]
        for field in ("assumptions", "evidence"):
            text = n.get(field, "")
            if OLD_TOPOLOGY_ORDER in text:
                replacement = text.replace(OLD_TOPOLOGY_ORDER, NEW_TOPOLOGY_ORDER)
                chronology_edits.append({"target": key, "field": field,
                                         "old": OLD_TOPOLOGY_ORDER, "new": NEW_TOPOLOGY_ORDER,
                                         "occurrences": text.count(OLD_TOPOLOGY_ORDER)})
                n[field] = replacement
                changed.add(key)
        # A previous reduction quoted the two coverage scopes verbatim.
        # Their chronology is explicitly updated above, so preserve accurate
        # provenance while retaining the complete original in the history.
        for coverage in (COMPOSITION, END):
            old_label = f"Original scope retained verbatim from {coverage}:"
            new_label = (
                f"Original scope retained from {coverage}, except for the "
                "explicitly updated topology proof-order clause "
                "(full original preserved in topology history/catalogue):"
            )
            if old_label in n.get("evidence", ""):
                n["evidence"] = n["evidence"].replace(old_label, new_label)
                chronology_edits.append({"target": key, "field": "evidence",
                                         "old": old_label, "new": new_label,
                                         "occurrences": 1})
        stale = "The phase construction, topology and this whole-strip estimate remain Open."
        if stale in n.get("evidence", ""):
            replacement = ("The phase and whole-strip estimate retain their current original "
                           "suppliers; the topology conclusion follows after physical "
                           "reconstruction by the reviewed collar assembly.")
            n["evidence"] = n["evidence"].replace(stale, replacement)
            chronology_edits.append({"target": key, "field": "evidence", "old": stale,
                                     "new": replacement, "occurrences": 1})
        append_once(n, COMMON_EVIDENCE if key in assembly_consumers else PHYSICAL_EVIDENCE)
        changed.add(key)

    original_assumptions = old[TOPOLOGY]["assumptions"]
    inherited_contract = {"source": TOPOLOGY, "statement": old[TOPOLOGY]["statement"],
                          "assumptions": original_assumptions,
                          "formerChronology": "The final no-collars-before-topology sentence records the superseded proof order.",
                          "consumers": sorted(touched), "history": str(HISTORY)}
    old_ancestors = ancestor_sets(old)
    expanded_ancestors = ancestor_sets(after)
    assembly_region = (old_ancestors[COMMON] | {COMMON}) - retired
    for key in after:
        assert old_ancestors[key] - retired <= expanded_ancestors[key], (
            "surviving mathematical prerequisite lost", key)
        extra = expanded_ancestors[key] - (old_ancestors[key] - retired)
        assert extra <= assembly_region, ("unreviewed new supplier", key, extra)
        if extra:
            assert key in assembly_consumers or bool(
                assembly_consumers & old_ancestors[key]), ("new edge upstream of assembly", key)
    redundant_edges = []
    for key in sorted(changed):
        n = after[key]
        protected_inputs = {c["node"] for c in n.get("conditionalOn", [])}
        keep = []
        for dep in n["needs"]:
            redundant = dep not in protected_inputs and any(
                dep in expanded_ancestors[other] for other in n["needs"] if other != dep)
            if redundant:
                redundant_edges.append([dep, key])
            else:
                keep.append(dep)
        n["needs"] = keep
    final_ancestors = ancestor_sets(after)
    assert final_ancestors == expanded_ancestors
    proof_root = data["meta"]["proofRoot"]
    assert old_ancestors[proof_root] | {proof_root} == old.keys()
    assert final_ancestors[proof_root] | {proof_root} == after.keys()
    assert final_ancestors[proof_root] == old_ancestors[proof_root] - retired
    for key in after:
        for field in ("id", "title", "statement", "status", "witnesses",
                      "conditionalOn", "files", "group"):
            assert after[key].get(field) == old[key].get(field), (
                "surviving nonchronological contract drift", key, field)
        if after[key].get("assumptions") != old[key].get("assumptions"):
            assert after[key]["assumptions"] == old[key]["assumptions"].replace(
                OLD_TOPOLOGY_ORDER, NEW_TOPOLOGY_ORDER), ("nonchronological assumption change", key)
    before_counts, after_counts = counts(old), counts(after)
    assert after_counts["nodes"] == before_counts["nodes"] - 1
    assert after_counts["open"] == before_counts["open"] - 1
    assert after_counts["proved"] == before_counts["proved"]
    assert after_counts["conditional"] == before_counts["conditional"]
    data["nodes"] = [after[n["id"]] for n in data["nodes"] if n["id"] in after]
    for alias, targets in list(data["meta"].get("aliases", {}).items()):
        kept = [key for key in targets if key in after]
        if kept:
            data["meta"]["aliases"][alias] = kept
        else:
            del data["meta"]["aliases"][alias]
    data["meta"]["proofReduction6309Topology"] = {
        "reviewBaseline": review_baseline, "inputCommit": input_commit,
        "report": str(DIRECTORY / "homotopy-topology-review.md"),
        "before": before_counts, "after": after_counts,
        "newLeanAcceptance": False, "newObligations": 0,
        "inheritedTopologyContract": inherited_contract, "chronologyEdits": chronology_edits}
    builder.validate_action_inputs(data)

    audit = json.loads(original[audit_name])
    old_audit = copy.deepcopy(audit)
    del audit["activeContracts"][TOPOLOGY]
    for key in sorted(changed):
        record = audit["activeContracts"][key]
        record["nodeSha256"] = builder.reviewed_action_digest(after[key])
        record["reviewBasis"] = list(dict.fromkeys(record["reviewBasis"] + REVIEW_PATHS))
        known = {(entry["path"], entry.get("declaration")) for entry in record["sourceChecks"]}
        for check in source_checks:
            identity = (check["path"], check["declaration"])
            if identity not in known:
                record["sourceChecks"].append(copy.deepcopy(check))
                known.add(identity)
    for path, digest in pinned_sources.items():
        previous = audit["sourceSha256"].get(path)
        assert previous is None or previous == digest, ("unreviewed source audit drift", path)
        audit["sourceSha256"][path] = digest
    audit.update(activeNodeCount=len(after), activeEdgeCount=len(edges(after)),
                 statusCounts={key: after_counts[key] for key in ("proved", "open", "conditional")})

    catalogue = json.loads(original["blueprint/atomic/catalogue.json"])
    catalogue["nodes"] = [copy.deepcopy(after.get(n["id"], n)) for n in catalogue["nodes"]]
    previous_supports = []
    for packet_name, packet in catalogue.get("sourceEvidence", {}).items():
        if packet.get("current"):
            for record in packet.get("records", []):
                if TOPOLOGY in record.get("activeSupport", []):
                    previous_supports.append({"packet": packet_name, **copy.deepcopy(record)})
                    record["activeSupport"] = [key for key in record["activeSupport"] if key in after]
    decisions = json.loads(original["blueprint/atomic/decisions.json"])
    old_decisions = copy.deepcopy(decisions)
    decisions["nodes"][TOPOLOGY] = {
        "action": "preserve-only",
        "reason": "The unchanged H convergence topology follows from the original punctured collars and existing FaceCollars assembly; all original physical suppliers remain. See " + REVIEW_PATHS[0]}
    for key in changed:
        decisions["nodes"][key]["reason"] += (
            " The original topology conclusion is derived after physical reconstruction; "
            "both raw collar chains and all original analytic premises are retained. See " + REVIEW_PATHS[0] + ".")
    references = json.loads(original["blueprint/math-references.json"])
    old_references = {TOPOLOGY: references["nodes"].pop(TOPOLOGY)}
    areas = json.loads(original["blueprint/layout_areas.json"])
    for area in areas["areas"]:
        for panel in area["panels"]:
            panel["nodeIds"] = [key for key in panel["nodeIds"] if key in after]

    svg = builder.layout_element(json.loads(original["blueprint/frozen_layout.json"]))
    old_nodes = node_groups(svg)
    assert old_nodes.keys() == old.keys()
    graph = svg.find(NS + "g")
    old_frames = [ET.tostring(g) for g in graph if g.get("class") in ("proof-area", "proof-panel")]
    removed_geometry = []
    for parent in list(svg.iter()):
        for child in list(parent):
            kind = child.get("class")
            if kind == "edge" or (kind == "node" and child.get("id").removeprefix("node-") == TOPOLOGY):
                removed_geometry.append(builder.layout_data(child))
                parent.remove(child)
    insert_at = next((i for i, g in enumerate(graph) if g.get("class") == "node"), len(graph))
    for source, target in sorted(edges(after)):
        group = ET.Element(NS + "g", {
            "id": "edge-6309-topology-" + sha((source + "->" + target).encode())[:20], "class": "edge"})
        ET.SubElement(group, NS + "title").text = source + "->" + target
        ET.SubElement(group, NS + "path", {"fill": "none", "stroke": "#8c98a2", "stroke-width": "0.7", "d": "M 0 0 L 1 1"})
        ET.SubElement(group, NS + "polygon", {"fill": "#8c98a2", "stroke": "#8c98a2", "stroke-width": "0.7", "points": "0,0 1,1 0,1"})
        graph.insert(insert_at, group)
        insert_at += 1
    transform = re.fullmatch(r"translate\(0 ([\d.]+)\)", graph.get("transform", ""))
    assert transform, "unexpected frozen coordinate system"
    height, width = float(transform.group(1)), float(svg.get("viewBox").split()[2])
    routing = route_edges(graph, areas["areas"], width, height)
    assert node_groups(svg) == {key: raw for key, raw in old_nodes.items() if key in after}
    assert old_frames == [ET.tostring(g) for g in graph if g.get("class") in ("proof-area", "proof-panel")]
    geometry = assert_geometry(svg, data, areas)
    layout = builder.layout_data(svg)

    input_hashes = {name: sha(raw) for name, raw in original.items()}
    history = {"schema": 1, "reviewBaseline": review_baseline, "inputCommit": input_commit,
               "oldMetadataSha256": input_hashes,
               "oldMeta": json.loads(original["blueprint/milestones.json"])["meta"],
               "nodes": [old[key] for key in sorted(retired | changed)],
               "sourceAuditContracts": {key: old_audit["activeContracts"][key] for key in sorted(retired | changed)},
               "decisions": {key: old_decisions["nodes"][key] for key in sorted(retired | changed)},
               "mathReferences": old_references, "sourceEvidenceSupports": previous_supports,
               "layoutAreas": json.loads(original["blueprint/layout_areas.json"]),
               "removedGeometry": removed_geometry,
               "inheritedTopologyContract": inherited_contract}
    outputs = {"blueprint/milestones.json": encoded(data),
               "blueprint/atomic/catalogue.json": encoded(catalogue),
               "blueprint/atomic/decisions.json": encoded(decisions),
               "blueprint/math-references.json": encoded(references),
               "blueprint/layout_areas.json": encoded(areas),
               "blueprint/frozen.json": encoded(builder.structure(data)),
               "blueprint/frozen_layout.json": encoded(layout), str(HISTORY): encoded(history)}
    entry = {"reviewBaseline": review_baseline, "inputCommit": input_commit,
             "inputMetadataSha256": input_hashes, "history": str(HISTORY),
             "report": str(REPORT), "reviews": REVIEW_PATHS,
             "beforeCounts": before_counts, "afterCounts": after_counts}
    audit["proofReduction6309Topology"] = entry
    outputs[audit_name] = encoded(audit)
    manifest = json.loads(original["blueprint/atomic/manifest.json"])
    manifest["preserved"][str(HISTORY).removeprefix("blueprint/")] = sha(outputs[str(HISTORY)])
    manifest["proofReduction6309Topology"] = entry
    outputs["blueprint/atomic/manifest.json"] = encoded(manifest)
    lock = json.loads(original["blueprint/frozen.lock.json"])
    lock.update(nodes=len(after), edges=len(edges(after)))
    lock["reason"] = (
        "User-authorized topology deduction 6309: one fewer Open action, no new obligations; "
        "surviving node, panel, area and viewport geometry unchanged; shared arrow router retained.")
    for name in ("frozen.json", "frozen_layout.json", "layout_areas.json"):
        lock["files"][name] = sha(outputs["blueprint/" + name])
    outputs["blueprint/frozen.lock.json"] = encoded(lock)
    report = {"schema": 1, "reviewBaseline": review_baseline, "inputCommit": input_commit,
              "mode": migration_mode, "inputMetadataSha256": input_hashes,
              "before": before_counts, "after": after_counts,
              "beforeEdges": len(edges(old)), "afterEdges": len(edges(after)),
              "retired": [TOPOLOGY], "changedConsumers": sorted(changed),
              "originalTopologyNeeds": original_topology_needs,
              "commonRawFrontier": common_raw_frontier,
              "addedEdges": sorted(edges(after) - edges(old)),
              "removedEdges": sorted(edges(old) - edges(after)),
              "redundantDirectEdges": redundant_edges,
              "reviewSha256": review_hashes, "sourceSha256": pinned_sources,
              "oldTargetAncestorsLost": sorted(old_ancestors[proof_root] - final_ancestors[proof_root]),
              "noSurvivingPrerequisiteLost": True,
              "survivingStatementsStatusesWitnessesConditionsUnchanged": True,
              "assumptionChangesOnlyExplicitTopologyChronology": True,
              "inheritedTopologyContract": inherited_contract, "chronologyEdits": chronology_edits,
              "survivingNodePanelAreaViewportGeometryUnchanged": True,
              "routing": routing, "geometry": geometry, "protectedFiles": protected,
              "newActions": [], "statusPromotions": [], "leanCompilationClaimed": False,
              "outputSha256": {name: sha(raw) for name, raw in outputs.items()}}
    outputs[str(REPORT)] = encoded(report)
    for name, raw in original.items():
        assert (ROOT / name).read_bytes() == raw, ("concurrent metadata change", name)
    for name, digest in protected.items():
        assert sha((ROOT / name).read_bytes()) == digest, ("protected validator changed", name)
    for name, digest in pinned_sources.items():
        assert sha((ROOT / name).read_bytes()) == digest, ("reviewed source changed during migration", name)
    for name, digest in review_hashes.items():
        assert sha((ROOT / name).read_bytes()) == digest, ("independent review changed during migration", name)
    if args.write:
        for name, raw in outputs.items():
            path = ROOT / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
    print(json.dumps({"written": args.write, "inputMilestonesSha256": milestone_sha,
                      "mode": migration_mode, "before": before_counts, "after": after_counts,
                      "edges": [len(edges(old)), len(edges(after))],
                      "changedConsumers": sorted(changed),
                      "geometryIssues": geometry.get("issue_counts")}, indent=2))


if __name__ == "__main__":
    main()
