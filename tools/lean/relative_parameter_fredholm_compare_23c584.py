#!/usr/bin/env python3
"""Read-only full-page review for the single parameter-Fredholm action.

Adapted from the accepted ea06 complete-page comparison pattern. This program
does not run Lean, establish mathematical acceptance, alter a file in the
checkout, contact a network service, or publish anything. Its explicit request
must be enabled and independently pinned; the checked-in template is disabled.
"""
from __future__ import annotations

import argparse
from collections import Counter
import copy
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
from decimal import Decimal
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

TARGET = "continuation-analysis--parameter-fredholm"
OWN_KEY = "relativeParameterFredholm23c584"
EVIDENCE_PREFIX = "docs/validation/relative-continuation-fredholm-23c584/"
CHANGED_EXISTING_SOURCES = frozenset({
    "JainFirst/Unconditional/RelativeIdentityRegularity/SelectedIdentityAdoption.lean",
    "JainFirst/Unconditional/ContinuationIdentityFace/Selected.lean",
})
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
AUDIT = "blueprint/evidence/complete-source-audit.json"
SVG = "blueprint/dependency_graph.svg"
PAGE = "blueprint/index.html"
LAYOUT_AUDIT = "blueprint/layout-audit.json"
METADATA = {MILESTONES, CATALOGUE, AUDIT, SVG, PAGE, LAYOUT_AUDIT}
REVISED_FROZEN = {"blueprint/frozen.json", "blueprint/frozen_layout.json", "blueprint/frozen.lock.json"}
CORE = METADATA | REVISED_FROZEN
FROZEN = REVISED_FROZEN | {"blueprint/layout_areas.json"}
SECTIONS = "continuation-analysis--parameter-sections"
DATA = "continuation-analysis--parameter-data"
CONSUMERS = (
    "continuation-homotopies--parameter-ordered-levels",
    "continuation-homotopies--parameter-bubble-extraction",
    "continuation-homotopies--bubble-negative-index",
)
DEPENDENCY_ACTIONS = frozenset((SECTIONS, *CONSUMERS))
REVISED_ACTIONS = DEPENDENCY_ACTIONS | {TARGET}
ADDED_EDGES = ((DATA, TARGET), (TARGET, SECTIONS),
               *((SECTIONS, key) for key in CONSUMERS))
REMOVED_EDGE = (SECTIONS, TARGET)
Y_REVISION = {TARGET: ("-3418.19", "-3526.44"), SECTIONS: ("-3526.44", "-3418.19")}
LAYOUT_HELPERS = {"blueprint/geometry.py", "blueprint/route_layout.py", "blueprint/arrow_geometry.py"}
REVISION_REASON = ("Reviewed 23c584 local-section dependency factorization: preserve all downstream "
                   "atlas prerequisites; exchange only the two continuation-panel y ranks; preserve "
                   "all other nodes, panels, areas and nonincident arrows.")
RESULT = "accepted_exact_local_section_dependency_revision_and_complete_rendered_delta"
MUTATION_POLICY = {
    "only_action_status_change": TARGET,
    "exact_dependency_revision": "relative-fredholm-local-section-first/v1",
    "exact_revised_actions": sorted(REVISED_ACTIONS),
    "preserve_all_statements_hypotheses_titles_and_peer_statuses": True,
    "preserve_all_prior_ancestors_except_target": True,
    "exact_node_y_revision": {key: list(value) for key, value in Y_REVISION.items()},
    "preserve_all_other_nodes_panels_areas_and_nonincident_arrows": True,
    "allow_derived_ready_border_recalculation": True,
    "run_unchanged_builder_after_reviewed_structural_refreeze": True,
    "require_current_main_again_before_push": True,
    "force_push": False, "main_branch_push": False,
    "mcp_upload_generated_html_or_svg": False,
    "publication_requires_separate_independent_review": True,
}
GENERATED = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
SVG_NS = "http://www.w3.org/2000/svg"
XLINK_NS = "http://www.w3.org/1999/xlink"
COLORS = {"proved": ("#c8e9ae", "#60953b"), "partial": ("#c4e2f3", "#507e9a"),
          "open": ("#ffffff", "#777777"), "conditional": ("#e5d9f2", "#8a6ba6")}
LABELS = {"proved": "Formalized", "partial": "Partial", "open": "Open",
          "conditional": "Conditional"}
ET.register_namespace("", SVG_NS)
ET.register_namespace("xlink", XLINK_NS)


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique)


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def digest(value):
    return sha(json.dumps(value, ensure_ascii=False, sort_keys=True).encode())


def node_digest(node):
    return digest({k: v for k, v in node.items() if k not in GENERATED})


def relative(name):
    need(isinstance(name, str) and name, "Missing repository path")
    p = PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and str(p) == name,
         "Noncanonical repository path: " + name)
    return p


def regular(path, limit=64 * 1024**2):
    need(path.is_file() and not path.is_symlink(), "Nonregular file: " + str(path))
    need(path.stat().st_size <= limit, "File exceeds admission bound: " + str(path))
    return path.read_bytes()


def read(repo, name):
    relative(name)
    path = repo / name
    need(path.resolve().is_relative_to(repo), "Path leaves checkout: " + name)
    return regular(path)


def git(repo, *args):
    environment = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1",
                       GIT_NO_LAZY_FETCH="1")
    result = subprocess.run(["git", "--no-replace-objects", "-C", str(repo), *args],
                            env=environment, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=120)
    need(result.returncode == 0, "Read-only Git command failed: " + args[0])
    return result.stdout


def nodes(data):
    need(isinstance(data.get("nodes"), list), "Missing node array")
    by_id = {n["id"]: n for n in data["nodes"]}
    need(len(by_id) == len(data["nodes"]) and TARGET in by_id, "Duplicate or missing node")
    return by_id


def replace_target(data, target):
    result = copy.deepcopy(data)
    hits = [i for i, n in enumerate(result["nodes"]) if n["id"] == TARGET]
    need(len(hits) == 1, "Target is not unique")
    result["nodes"][hits[0]] = copy.deepcopy(target)
    return result


def edges(data):
    return {(parent, node["id"]) for node in data["nodes"] for parent in node["needs"]}


def ancestors(data):
    by_id, found, active = nodes(data), {}, set()
    def visit(key):
        need(key in by_id and key not in active, "Missing dependency or dependency cycle")
        if key not in found:
            active.add(key)
            parents = by_id[key]["needs"]
            need(len(parents) == len(set(parents)), "Duplicate dependency")
            found[key] = set(parents)
            for parent in parents:
                found[key].update(visit(parent))
            active.remove(key)
        return found[key]
    for key in by_id:
        visit(key)
    return found


def revised_actions(before, approved):
    """The one reviewed five-record factorization; no general graph editor."""
    need(set(approved) == {"target", "targetReview", "catalogueEvidence", "auditEvidence",
                          "evidenceFiles", "dependencyActions", "dependencyReviews"},
         "Unexpected approved-delta schema")
    need(set(approved["dependencyActions"]) == set(approved["dependencyReviews"]) == DEPENDENCY_ACTIONS,
         "Dependency revision has the wrong four peer records")
    old = nodes(before)
    actions = dict(approved["dependencyActions"], **{TARGET: approved["target"]})
    need(REVISED_ACTIONS <= old.keys() and DATA in old
         and len(old) == 670 and len(edges(before)) == 1620, "Original active graph scope differs")
    need(old[TARGET]["status"] == old[SECTIONS]["status"] == "open"
         and old[TARGET]["needs"] == [SECTIONS] and old[SECTIONS]["needs"] == [DATA]
         and old[DATA]["status"] == "proved", "Original local-section inputs differ")
    need({key for key, node in old.items() if TARGET in node["needs"]} == set(CONSUMERS),
         "The original three immediate consumers differ")
    witness_ids = {TARGET, SECTIONS, CONSUMERS[2]}
    need({key for key, node in old.items()
          if "homotopySection" in node.get("witnesses", {})} == witness_ids,
         "The original three homotopy-section witness bindings differ")
    for key, new in actions.items():
        prior = old[key]
        expected_needs = [DATA] if key == TARGET else prior["needs"] + [TARGET if key == SECTIONS else SECTIONS]
        expected_witnesses = copy.deepcopy(prior.get("witnesses", {}))
        if key in witness_ids:
            need(expected_witnesses.get("homotopySection") == SECTIONS, "Original witness supplier differs")
            expected_witnesses["homotopySection"] = TARGET
        allowed = {"needs", "witnesses", "evidence"} | ({"status", "files"} if key == TARGET else set())
        need(set(new) == set(prior)
             and {k: v for k, v in prior.items() if k not in allowed}
             == {k: v for k, v in new.items() if k not in allowed}
             and new["id"] == key and new["needs"] == expected_needs
             and new.get("witnesses", {}) == expected_witnesses
             and new["status"] == ("proved" if key == TARGET else prior["status"]),
             "Unapproved statement, hypothesis, witness, dependency or peer status change")
        need(isinstance(new["evidence"], str) and new["evidence"].strip(),
             "Missing reviewed dependency evidence")
        if key != TARGET:
            need(new["evidence"].startswith(prior["evidence"]), "Prior peer evidence was removed")
        else:
            need(new["files"][:len(prior["files"])] == prior["files"]
                 and len(new["files"]) == len(set(new["files"])), "Original citations changed or duplicated")
    result = copy.deepcopy(before)
    result["nodes"] = [copy.deepcopy(actions.get(node["id"], node)) for node in before["nodes"]]
    prior_edges, new_edges = edges(before), edges(result)
    need(prior_edges - new_edges == {REMOVED_EDGE}
         and new_edges - prior_edges == set(ADDED_EDGES)
         and len(new_edges) == 1624, "Not exactly five added and one removed arrows")
    prior_ancestors, new_ancestors = ancestors(before), ancestors(result)
    need(new_ancestors[TARGET] == prior_ancestors[TARGET] - {SECTIONS}
         and new_ancestors[SECTIONS] == prior_ancestors[SECTIONS] | {TARGET}
         and all(new_ancestors[key] == prior_ancestors[key]
                 for key in old if key not in {TARGET, SECTIONS}),
         "An unrelated prior dependency or atlas prerequisite was lost")
    return result


def replace_revised_actions(data, approved):
    replacements = dict(approved["dependencyActions"], **{TARGET: approved["target"]})
    need(REVISED_ACTIONS <= nodes(data).keys(), "Missing revised catalogue action")
    result = copy.deepcopy(data)
    result["nodes"] = [copy.deepcopy(replacements.get(node["id"], node)) for node in data["nodes"]]
    return result


def revised_reviews(old_audit, after, approved, owned):
    reviews = dict(approved["dependencyReviews"], **{TARGET: approved["targetReview"]})
    result = copy.deepcopy(old_audit["activeContracts"])
    for key, row in reviews.items():
        prior = result[key]
        need(set(row) == set(prior) and row["nodeSha256"] == node_digest(nodes(after)[key]),
             "Revised source review does not bind the exact contract")
        for field in ("reviewBasis", "sourceChecks"):
            need(row[field][:len(prior[field])] == prior[field]
                 and len(row[field]) > len(prior[field]), "Original review information was removed")
        for check in row["sourceChecks"][len(prior["sourceChecks"]):]:
            need(check["path"] in owned and check.get("declaration") and check.get("materialHypotheses"),
                 "New source check lacks an accepted declaration or its hypotheses")
        result[key] = copy.deepcopy(row)
    return result

def rebind_current_source_records(repo, catalogue, updates, inventory, base):
    """Rebind only approved current identities; retain every historical field."""
    need(isinstance(updates, dict) and set(updates) <= CHANGED_EXISTING_SOURCES,
         "Unapproved existing source-hash change")
    identities = {}
    for name, row in updates.items():
        need(isinstance(row, dict) and set(row) == {"before", "after"}
             and name in inventory["files"],
             "Existing owned source update is not exactly bound")
        prior, current = git(repo, "show", base + ":" + name), read(repo, name)
        need(sha(prior) == row["before"]
             and sha(current) == row["after"] == inventory["files"][name]["sha256"]
             and blob(current) == inventory["files"][name]["git_blob"],
             "Existing owned source update is not exactly bound")
        identities[name] = (blob(prior), blob(current))
    result, seen = copy.deepcopy(catalogue), Counter()
    for packet in result["sourceEvidence"].values():
        if not isinstance(packet, dict) or packet.get("current") is not True:
            continue
        for record in packet.get("records", []):
            name = record.get("path")
            if name not in updates:
                continue
            need(record.get("sourceSha256") == updates[name]["before"],
                 "Current catalogue source fingerprint preimage differs: " + name)
            record["sourceSha256"] = updates[name]["after"]
            if "gitBlob" in record:
                need(record["gitBlob"] == identities[name][0],
                     "Current catalogue Git blob preimage differs: " + name)
                record["gitBlob"] = identities[name][1]
            seen[name] += 1
    need(all(seen[name] == 1 for name in updates),
         "Current catalogue source record is missing or duplicated")
    return result


def checked_reference(repo, row, source_commit=None):
    need(isinstance(row, dict), "Missing immutable file reference")
    path, expected = row.get("path"), row.get("sha256")
    relative(path)
    need(isinstance(expected, str) and re.fullmatch(r"[0-9a-f]{64}", expected),
         "Missing file digest: " + path)
    raw = read(repo, path)
    need(sha(raw) == expected, "Pinned file changed: " + path)
    if source_commit is not None:
        need(raw == git(repo, "show", source_commit + ":" + path),
             "File differs from its accepted commit: " + path)
    return raw


def admit_request(repo, request_path, request_sha):
    raw = regular(request_path)
    need(re.fullmatch(r"[0-9a-f]{64}", request_sha or "") and sha(raw) == request_sha,
         "Request is not independently pinned")
    request = parse(raw)
    need(request.get("schema") == "relative-parameter-fredholm-publication-request-23c584/v2"
         and request.get("enabled") is True and request.get("action") == TARGET
         and request.get("target_status") == "proved", "Request is disabled or has wrong scope")
    accepted, metadata = request["accepted"], request["metadata"]
    for name in ("publication_base_commit", "expected_publication_branch_head"):
        need(re.fullmatch(r"[0-9a-f]{40}", request.get(name) or ""), "Missing publication pin: " + name)
    need(request.get("publication_branch") == "codex/23c584-parameter-fredholm-publication",
         "Unexpected publication branch")
    for name in ("proof_source_commit", "workflow_commit", "contribution_manifest_git_blob"):
        need(re.fullmatch(r"[0-9a-f]{40}", accepted.get(name) or ""), "Missing acceptance pin: " + name)
    for name in ("workflow_run_id", "workflow_run_attempt", "workflow_job_id"):
        need(type(accepted.get(name)) is int and accepted[name] > 0, "Missing run identity: " + name)
    relative(accepted.get("workflow_path"))
    artifact = accepted["artifact"]
    need(type(artifact.get("id")) is int and artifact["id"] > 0
         and type(artifact.get("bytes")) is int and artifact["bytes"] > 0
         and isinstance(artifact.get("name"), str) and artifact["name"]
         and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact.get("digest") or "")
         and artifact.get("producer_run_id") == accepted["workflow_run_id"]
         and artifact.get("producer_run_attempt") == accepted["workflow_run_attempt"],
         "Missing or inconsistent original artifact identity")
    need((accepted["expected_implementation_roots"], accepted["expected_audit_roots"],
          accepted["expected_total_roots"]) == (37, 6, 43), "Wrong accepted root scope")
    proof = accepted["proof_source_commit"]
    manifest_path = accepted["contribution_manifest_path"]
    need(manifest_path == "ci/lean/contributions/relative-parameter-fredholm-23c584.json",
         "Wrong contribution manifest")
    manifest_raw = read(repo, manifest_path)
    need(blob(manifest_raw) == accepted["contribution_manifest_git_blob"]
         and manifest_raw == git(repo, "show", proof + ":" + manifest_path), "Manifest changed")
    manifest = parse(manifest_raw)
    need(manifest["action"] == TARGET and len(manifest["roots"]) == 37
         and len(manifest["audits"]) == 6
         and len(set(manifest["roots"] + manifest["audits"])) == 43, "Wrong contribution contents")
    owned = {n.replace(".", "/") + ".lean" for n in manifest["roots"] + manifest["audits"]}
    inventory = parse(checked_reference(repo, accepted["proof_source_inventory"]))
    need(isinstance(inventory.get("files"), dict) and owned <= inventory["files"].keys(),
         "Accepted source inventory omits a root")
    for name, row in inventory["files"].items():
        body = read(repo, name)
        need(sha(body) == row["sha256"] and blob(body) == row["git_blob"]
             and body == git(repo, "show", proof + ":" + name), "Accepted source drift: " + name)
    plan = parse(checked_reference(repo, accepted["fresh_plan"]))
    need(plan["action"] == TARGET and set(plan["roots"]) == set(manifest["roots"] + manifest["audits"])
         and len(plan["roots"]) == 43 and len(plan["audits"]) == 6
         and set(plan["audits"]) == set(manifest["audits"])
         and plan["source_commit"] == accepted["workflow_commit"] and plan["whole_project"] is False
         and plan.get("base") is None and plan.get("comparison_base") is None,
         "Accepted fresh plan differs from the exact explicit contribution")
    summary = parse(checked_reference(repo, accepted["fresh_summary"]))
    need(summary.get("status") == "strict-roots-passed-review-required"
         and summary.get("exit_code") == 0 and summary.get("acceptance") == "none"
         and summary.get("plan") == plan,
         "Controller summary is not the successful exact fresh-root execution")
    fields = accepted["fresh_summary"]["required_acceptance_fields"]
    need(isinstance(fields, dict) and fields and
         all(k in summary and summary[k] == v for k, v in fields.items()),
         "Fresh summary does not match the separately reviewed success fields")
    checked_reference(repo, accepted["axiom_inventory"])
    for name in ("evidence_recovery", "independent_original_contract_review", "independent_evidence_review"):
        row = accepted[name]
        need(re.fullmatch(r"[0-9a-f]{40}", row.get("source_commit") or ""), "Missing review commit: " + name)
        file_row = {"path": row.get("report_path", row.get("path")),
                    "sha256": row.get("report_sha256", row.get("sha256"))}
        checked_reference(repo, file_row, row["source_commit"])
    need(metadata["owned_evidence_key"] == OWN_KEY, "Wrong owned metadata key")
    checked_reference(repo, metadata["approved_target_delta"])
    checked_reference(repo, metadata["complete_page_comparator"])
    need(metadata["complete_page_comparator"]["path"] == str(Path(__file__).resolve().relative_to(repo)),
         "Request names a different comparator")
    materializer = checked_reference(repo, metadata["materializer"])
    need(metadata["materializer"]["path"] == "tools/lean/relative_parameter_fredholm_materialize_23c584.py"
         and blob(materializer) == metadata["materializer"]["git_blob"], "Wrong materialization controller")
    builder = checked_reference(repo, metadata["builder"])
    need(metadata["builder"]["path"] == "blueprint/build.py"
         and blob(builder) == metadata["builder"]["git_blob"], "Wrong unchanged builder")
    need(set(metadata["frozen_preimage_sha256"]) == FROZEN
         and set(metadata["metadata_preimage_sha256"]) == METADATA, "Incomplete preimage scope")
    policy = request["mutation_policy"]
    need(policy == MUTATION_POLICY, "Mutation policy changed")
    return request, owned, inventory


def load_blueprint_apis(repo, base, metadata):
    """Import only the unchanged, explicitly pinned native layout APIs."""
    need(set(metadata["layout_helpers"]) == LAYOUT_HELPERS, "Incomplete native layout helper pins")
    paths = dict(metadata["layout_helpers"], **{"blueprint/build.py": metadata["builder"]})
    for name, row in paths.items():
        raw = checked_reference(repo, row)
        need(row["path"] == name and blob(raw) == row["git_blob"]
             and raw == git(repo, "show", base + ":" + name), "Native layout API changed: " + name)
    result, previous = {}, {}
    missing = object()
    try:
        for name in ("arrow_geometry", "route_layout", "geometry", "build"):
            path = repo / ("blueprint/" + name + ".py")
            spec = importlib.util.spec_from_file_location(name, path)
            need(spec is not None and spec.loader is not None, "Native layout module is missing")
            module = importlib.util.module_from_spec(spec)
            previous[name] = sys.modules.get(name, missing)
            sys.modules[name] = module
            spec.loader.exec_module(module)
            result[name] = module
    finally:
        for name, prior in previous.items():
            if prior is missing:
                sys.modules.pop(name, None)
            else:
                sys.modules[name] = prior
    return result


def edge_groups(svg):
    graph = svg.find("{" + SVG_NS + "}g")
    need(graph is not None and graph.get("class") == "graph", "Missing unique frozen graph")
    rows = [group for group in graph if group.get("class") == "edge"]
    result = {}
    for group in rows:
        titles = group.findall("{" + SVG_NS + "}title")
        need(len(titles) == 1 and titles[0].text not in result, "Duplicate or missing arrow relation")
        result[titles[0].text] = group
    return graph, result


def arrow_coordinates(group):
    paths, heads = group.findall("{" + SVG_NS + "}path"), group.findall("{" + SVG_NS + "}polygon")
    need(len(paths) == len(heads) == 1, "Arrow must have one complete path and head")
    return paths[0], heads[0]


def layout_revision_skeleton(old_svg, classification):
    """Translate exactly two y ranks and change exactly six edge relations."""
    result = copy.deepcopy(old_svg)
    graph, before_edges = edge_groups(result)
    panel_of = {key: panel["id"] for area in classification["areas"]
                for panel in area["panels"] for key in panel["nodeIds"]}
    area_of = {key: area["id"] for area in classification["areas"]
               for panel in area["panels"] for key in panel["nodeIds"]}
    need(panel_of.get(TARGET) == panel_of.get(SECTIONS) == "edge-continuation",
         "The two revised nodes no longer share their original panel")
    raw_nodes = [g for g in graph if g.get("class") == "node"]
    by_id = {g.get("id", "").removeprefix("node-"): g for g in raw_nodes}
    need(len(raw_nodes) == len(by_id) == 670, "Frozen node inventory differs")
    for key, (old_y, new_y) in Y_REVISION.items():
        group = by_id[key]
        ellipses = list(group.iter("{" + SVG_NS + "}ellipse"))
        need(not group.get("transform") and len(ellipses) == 1
             and ellipses[0].get("cy") == old_y, "Original two-node y preimage differs")
        delta = Decimal(new_y) - Decimal(old_y)
        ellipses[0].set("cy", new_y)
        for text in group.iter("{" + SVG_NS + "}text"):
            need(text.get("y") is not None, "Missing retained node label position")
            text.set("y", format(Decimal(text.get("y")) + delta, ".2f"))
    removed = "->".join(REMOVED_EDGE)
    need(removed in before_edges and len(before_edges) == 1620, "Frozen edge preimage differs")
    template = before_edges[removed]
    index = list(graph).index(template)
    graph.remove(template)
    for offset, (source, target) in enumerate(ADDED_EDGES):
        relation = source + "->" + target
        need(relation not in before_edges, "New relation already existed")
        group = copy.deepcopy(template)
        group.set("id", "edge-23c584-" + sha(relation.encode())[:20])
        group.find("{" + SVG_NS + "}title").text = relation
        group.set("opacity", ".72" if panel_of[source] == panel_of[target] else ".28")
        for field, value in (("data-cross-area", area_of[source] != area_of[target]),
                             ("data-cross-panel", panel_of[source] != panel_of[target])):
            if field in group.attrib:
                group.set(field, str(value).lower())
        graph.insert(index + offset, group)
    _, new_edges = edge_groups(result)
    mutable = {name for name in new_edges if {TARGET, SECTIONS} & set(name.split("->"))}
    need(len(new_edges) == 1624 and len(mutable) == 12, "Unexpected mutable-arrow inventory")
    need(len({group.get("id") for group in new_edges.values()}) == 1624, "Duplicate SVG arrow ID")
    return result, mutable


def validate_layout_revision(old_svg, candidate, classification):
    """Compare every retained attribute/text/order, allowing only the exact paths."""
    expected, mutable = layout_revision_skeleton(old_svg, classification)
    _, expected_edges = edge_groups(expected)
    _, candidate_edges = edge_groups(candidate)
    need(set(expected_edges) == set(candidate_edges), "Candidate arrow relations differ")
    for key in mutable:
        expected_path, expected_head = arrow_coordinates(expected_edges[key])
        actual_path, actual_head = arrow_coordinates(candidate_edges[key])
        need(actual_path.get("d") and actual_head.get("points"), "Truncated mutable arrow")
        expected_path.set("d", actual_path.get("d"))
        expected_head.set("points", actual_head.get("points"))
    need(ET.tostring(expected) == ET.tostring(candidate),
         "Frozen layout changed outside two y translations and twelve incident arrows")
    return sorted(mutable)


def revised_lock(old_lock, after, frozen_bytes, classification_raw, revision):
    need(set(revision) == {"freeze_date", "freeze_reason"}
         and revision["freeze_reason"] == REVISION_REASON
         and datetime.date.fromisoformat(revision["freeze_date"]).isoformat() == revision["freeze_date"],
         "Structural refreeze provenance is not explicit")
    need(set(old_lock) == {"date", "reason", "nodes", "edges", "files"}
         and old_lock["nodes"] == 670 and old_lock["edges"] == 1620
         and set(old_lock["files"]) == {"frozen.json", "frozen_layout.json", "layout_areas.json"},
         "Frozen lock preimage scope differs")
    result = copy.deepcopy(old_lock)
    result.update(date=revision["freeze_date"], reason=revision["freeze_reason"],
                  nodes=len(after["nodes"]), edges=len(edges(after)))
    result["files"] = {"frozen.json": sha(frozen_bytes["blueprint/frozen.json"]),
                       "frozen_layout.json": sha(frozen_bytes["blueprint/frozen_layout.json"]),
                       "layout_areas.json": sha(classification_raw)}
    return result


def materialize_frozen_revision(apis, originals, before, after, revision):
    """Use the native router as a proposal, preserving every nonincident arrow."""
    builder = apis["build"]
    classification_raw = originals["blueprint/layout_areas.json"]
    classification = parse(classification_raw)
    need(parse(originals["blueprint/frozen.json"]) == builder.structure(before),
         "Original frozen structure differs from the active graph")
    old_svg = builder.layout_element(parse(originals["blueprint/frozen_layout.json"]))
    candidate, mutable = layout_revision_skeleton(old_svg, classification)
    graph, proposed_edges = edge_groups(candidate)
    routed = copy.deepcopy(candidate)
    routed_graph, routed_edges = edge_groups(routed)
    transform = re.fullmatch(r"translate\(0 ([\d.]+)\)", graph.get("transform", ""))
    need(transform is not None, "Unexpected frozen graph transform")
    width, height = float(candidate.get("viewBox").split()[2]), float(transform.group(1))
    apis["route_layout"].route_edges(routed_graph, classification["areas"], width, height)
    for key in mutable:
        destination_path, destination_head = arrow_coordinates(proposed_edges[key])
        source_path, source_head = arrow_coordinates(routed_edges[key])
        destination_path.set("d", source_path.get("d"))
        destination_head.set("points", source_head.get("points"))
    validate_layout_revision(old_svg, candidate, classification)
    # No automatic widening or alternative layout on collision or opposing lanes.
    apis["geometry"].assert_geometry(candidate, after, classification)
    result = {"blueprint/frozen.json": encoded(builder.structure(after)),
              "blueprint/frozen_layout.json": encoded(builder.layout_data(candidate))}
    result["blueprint/frozen.lock.json"] = encoded(revised_lock(
        parse(originals["blueprint/frozen.lock.json"]), after, result, classification_raw, revision))
    return result


def compare_frozen_revision(repo, old, before, after, metadata, apis):
    builder = apis["build"]
    classification_raw = read(repo, "blueprint/layout_areas.json")
    need(classification_raw == old("blueprint/layout_areas.json"), "Visual classification changed")
    classification = parse(classification_raw)
    need(parse(old("blueprint/frozen.json")) == builder.structure(before), "Original frozen structure differs")
    old_report = parse(old(LAYOUT_AUDIT))
    need(old_report.get("files") == {name: sha(old("blueprint/" + name))
         for name in ("milestones.json", "layout_areas.json", "dependency_graph.svg")},
         "Original layout audit does not bind the exact baseline files")
    old_frozen = builder.layout_element(parse(old("blueprint/frozen_layout.json")))
    frozen_raw = read(repo, "blueprint/frozen_layout.json")
    candidate = builder.layout_element(parse(frozen_raw))
    mutable = validate_layout_revision(old_frozen, candidate, classification)
    need(encoded(builder.layout_data(candidate)) == frozen_raw, "Frozen layout is not canonically complete")
    expected = {"blueprint/frozen.json": encoded(builder.structure(after)),
                "blueprint/frozen_layout.json": frozen_raw}
    expected["blueprint/frozen.lock.json"] = encoded(revised_lock(
        parse(old("blueprint/frozen.lock.json")), after, expected, classification_raw,
        metadata["structural_revision"]))
    for path, raw in expected.items():
        need(read(repo, path) == raw, "Revised frozen structure or lock differs: " + path)
    # Old rendered status paint stays intact until the existing exact style pass.
    styled, _ = layout_revision_skeleton(ET.fromstring(old(SVG)), classification)
    _, styled_edges = edge_groups(styled)
    _, candidate_edges = edge_groups(candidate)
    for key in mutable:
        path, head = arrow_coordinates(styled_edges[key])
        source_path, source_head = arrow_coordinates(candidate_edges[key])
        path.set("d", source_path.get("d"))
        head.set("points", source_head.get("points"))
    styled_raw = (ET.tostring(styled, encoding="unicode") + "\n").encode()
    svg, changed_styles = expected_svg(styled_raw, before, after)
    need(read(repo, SVG) == svg, "Complete SVG changed beyond the exact dependency and geometry revision")
    report = apis["geometry"].assert_geometry(ET.fromstring(svg), after, classification)
    report["files"] = {"milestones.json": sha(read(repo, MILESTONES)),
                       "layout_areas.json": sha(classification_raw), "dependency_graph.svg": sha(svg)}
    layout_audit = (json.dumps(report, indent=2) + "\n").encode()
    need(read(repo, LAYOUT_AUDIT) == layout_audit, "Layout audit differs from the complete native geometry result")
    return svg, changed_styles, layout_audit, mutable

def ready(node, by_id):
    return node["status"] == "open" and all(by_id[n]["status"] == "proved" for n in node["needs"])


def legend(data):
    counts, by_id = Counter(n["status"] for n in data["nodes"]), nodes(data)
    result = "\n".join(f'    <span><i class="key {s}"></i>{label} ({counts[s]})</span>'
                       for s, label in LABELS.items() if counts[s])
    count = sum(ready(n, by_id) for n in data["nodes"])
    if count:
        result += ('\n    <span><i class="key inputs-formalized"></i>'
                   f'Open with formalized inputs ({count})</span>')
    return result


def payload(page):
    text = page.decode("utf-8")
    marker = "const data = "
    need(text.count(marker) == 1, "Expected one complete embedded payload")
    start = text.index(marker) + len(marker)
    data, used = json.JSONDecoder(object_pairs_hook=unique).raw_decode(text[start:])
    need(text[start + used:].startswith(";\nconst nodes = "), "Unexpected payload boundary")
    timestamp = datetime.datetime.fromisoformat(data["meta"]["generated"])
    need(timestamp.tzinfo is not None and timestamp.utcoffset() == datetime.timedelta(0),
         "Generated timestamp is not explicit UTC")
    return data


def render(template, data, svg):
    for marker in ("/*BLUEPRINT_DATA*/", "<!--BLUEPRINT_DAG-->", "<!--BLUEPRINT_LEGEND-->"):
        need(template.count(marker) == 1, "Ambiguous template marker")
    text = template.replace("/*BLUEPRINT_DATA*/", json.dumps(data, ensure_ascii=False).replace("<", "\\u003c"))
    return text.replace("<!--BLUEPRINT_DAG-->", svg).replace("<!--BLUEPRINT_LEGEND-->", legend(data)).encode()


def expected_svg(old_svg, before, after):
    root = ET.fromstring(old_svg)
    need((ET.tostring(root, encoding="unicode") + "\n").encode() == old_svg,
         "Original SVG serialization differs from the unchanged renderer")
    old_nodes, new_nodes = nodes(before), nodes(after)
    changed = {key for key in old_nodes if old_nodes[key]["status"] != new_nodes[key]["status"]
               or ready(old_nodes[key], old_nodes) != ready(new_nodes[key], new_nodes)}
    need(TARGET in changed and all(key == TARGET or old_nodes[key]["status"] == new_nodes[key]["status"] == "open"
                                  for key in changed), "Unexpected status or ready-border change")
    raw_groups = [g for g in root.iter("{" + SVG_NS + "}g") if g.get("class") == "node"]
    groups = {g.get("id"): g for g in raw_groups}
    need(len(raw_groups) == len(groups) == len(old_nodes)
         and set(groups) == {"node-" + key for key in old_nodes}, "SVG node inventory differs")
    for key in changed:
        group, original, new = groups["node-" + key], old_nodes[key], new_nodes[key]
        old_ready, new_ready = ready(original, old_nodes), ready(new, new_nodes)
        need(group.get("data-inputs-formalized") == str(old_ready).lower(), "Original ready border is stale")
        group.set("data-inputs-formalized", str(new_ready).lower())
        shapes = [s for s in group.iter() if s.tag in {"{" + SVG_NS + "}" + t for t in ("ellipse", "polygon", "path")}]
        need(shapes, "Node has no SVG shape")
        for shape in shapes:
            old_fill, old_stroke = COLORS[original["status"]]
            need(shape.get("fill") == old_fill
                 and shape.get("stroke") == ("#263341" if old_ready else old_stroke)
                 and shape.get("stroke-width") == ("3" if old_ready else "2" if key == "target" else "1"),
                 "Original node styling differs")
            fill, stroke = COLORS[new["status"]]
            shape.set("fill", fill)
            shape.set("stroke", "#263341" if new_ready else stroke)
            shape.set("stroke-width", "3" if new_ready else "2" if key == "target" else "1")
        links = list(group.iter("{" + SVG_NS + "}a"))
        need(links, "Node has no SVG link")
        old_title = f'{original["title"]} — {LABELS[original["status"]]} · {original["paperLabel"]}' + (" · All inputs Formalized" if old_ready else "")
        new_title = f'{new["title"]} — {LABELS[new["status"]]} · {new["paperLabel"]}' + (" · All inputs Formalized" if new_ready else "")
        for link in links:
            need(link.get("{" + XLINK_NS + "}title") == old_title, "Original tooltip differs")
            link.set("{" + XLINK_NS + "}title", new_title)
    return (ET.tostring(root, encoding="unicode") + "\n").encode(), sorted(changed)


def expected_layout_audit(old_raw, before_files, after_files):
    names = {"milestones.json", "layout_areas.json", "dependency_graph.svg"}
    need(set(before_files) == set(after_files) == names, "Incomplete layout-audit input scope")
    report = parse(old_raw)
    need(report.get("files") == {name: sha(raw) for name, raw in before_files.items()},
         "Original layout audit does not bind the exact baseline files")
    # Geometry, route sharing, endpoint checks, issue records, and any other
    # retained fields stay identical. Only these three derived hashes change.
    report["files"] = {name: sha(raw) for name, raw in after_files.items()}
    return (json.dumps(report, indent=2) + "\n").encode()


def compare(repo, request_path, request_sha):
    request, owned, inventory = admit_request(repo, request_path, request_sha)
    accepted, metadata = request["accepted"], request["metadata"]
    base = request["publication_base_commit"]
    head = git(repo, "rev-parse", "HEAD").decode().strip()
    need(head == request["expected_publication_branch_head"], "Publication checkout head changed")
    git(repo, "merge-base", "--is-ancestor", base, head)
    git(repo, "merge-base", "--is-ancestor", accepted["proof_source_commit"], head)
    need(not git(repo, "diff", "--cached", "--no-ext-diff", "--name-only", "-z"), "Comparison index is modified")
    old = lambda name: git(repo, "show", base + ":" + name)
    preimages = dict(metadata["frozen_preimage_sha256"], **metadata["metadata_preimage_sha256"])
    for name, expected in preimages.items():
        need(sha(old(name)) == expected, "Baseline preimage changed: " + name)
    need(read(repo, "blueprint/layout_areas.json") == old("blueprint/layout_areas.json"),
         "Visual classification changed")
    need(read(repo, "blueprint/build.py") == old("blueprint/build.py"), "Builder changed")
    apis = load_blueprint_apis(repo, base, metadata)
    approved = parse(checked_reference(repo, metadata["approved_target_delta"]))
    before_raw, after_raw = old(MILESTONES), read(repo, MILESTONES)
    before, after = parse(before_raw), parse(after_raw)
    original, target = nodes(before)[TARGET], approved["target"]
    need(original["status"] == "open" and node_digest(original) == metadata["target_before_reviewed_action_digest"],
         "Original action changed or was already closed")
    need(after == revised_actions(before, approved), "Unrelated milestone or metadata changed")
    counts_before, counts_after = Counter(n["status"] for n in before["nodes"]), Counter(n["status"] for n in after["nodes"])
    expected_counts = counts_before.copy()
    expected_counts["open"] -= 1
    expected_counts["proved"] += 1
    need(counts_after == expected_counts, "Not exactly one Open-to-Formalized transition")
    catalogue = parse(old(CATALOGUE))
    need(all(nodes(catalogue)[key] == nodes(before)[key] for key in REVISED_ACTIONS)
         and OWN_KEY not in catalogue["sourceEvidence"], "Catalogue precondition differs")
    catalogue = replace_revised_actions(catalogue, approved)
    catalogue = rebind_current_source_records(
        repo, catalogue, metadata["approved_existing_source_fingerprint_updates"], inventory, base)
    catalogue["sourceEvidence"][OWN_KEY] = approved["catalogueEvidence"]
    need(parse(read(repo, CATALOGUE)) == catalogue, "Peer catalogue data changed")
    old_audit, audit = parse(old(AUDIT)), parse(read(repo, AUDIT))
    reviews = revised_reviews(old_audit, after, approved, owned)
    additions, updates = metadata["approved_new_source_fingerprints"], metadata["approved_existing_source_fingerprint_updates"]
    need(isinstance(additions, dict) and isinstance(updates, dict)
         and not (set(additions) & set(old_audit["sourceSha256"]))
         and set(updates) <= CHANGED_EXISTING_SOURCES, "Unapproved existing source-hash change")
    evidence = approved["evidenceFiles"]
    need(set(evidence) == set(metadata["expected_added_evidence_files"]), "Evidence path inventory differs")
    for name, expected in evidence.items():
        need(name.startswith(EVIDENCE_PREFIX) and sha(read(repo, name)) == expected, "Owned evidence bytes differ")
    need(set(additions) <= owned | set(evidence), "New source fingerprint leaves accepted scope")
    for name, expected in additions.items():
        need(sha(read(repo, name)) == expected, "New fingerprint does not match actual bytes")
    expected_audit = copy.deepcopy(old_audit)
    expected_audit["activeContracts"] = reviews
    expected_audit["sourceSha256"].update(additions)
    for name, row in updates.items():
        need(set(row) == {"before", "after"} and old_audit["sourceSha256"].get(name) == row["before"]
             and sha(read(repo, name)) == row["after"] == inventory["files"][name]["sha256"],
             "Existing owned source update is not exactly bound")
        expected_audit["sourceSha256"][name] = row["after"]
    need(OWN_KEY not in expected_audit, "Owned evidence packet already exists")
    need(old_audit["activeNodeCount"] == 670 and old_audit["activeEdgeCount"] == 1620,
         "Original source-audit graph counts differ")
    expected_audit["activeEdgeCount"] = len(edges(after))
    expected_audit["statusCounts"] = dict(counts_after)
    expected_audit[OWN_KEY] = approved["auditEvidence"]
    need(audit == expected_audit, "Peer review, fingerprint or audit metadata changed")
    for name, expected in audit["sourceSha256"].items():
        need(sha(read(repo, name)) == expected, "Retained source-audit bytes are stale: " + name)
    need(set(target["files"]) <= set(original["files"]) | owned | set(evidence), "New citation leaves accepted scope")
    svg, changed_styles, layout_audit, mutable_edges = compare_frozen_revision(
        repo, old, before, after, metadata, apis)
    old_page, new_page = old(PAGE), read(repo, PAGE)
    old_payload, new_payload = payload(old_page), payload(new_page)
    need(old_payload["meta"]["source_digest"] == sha(before_raw), "Original page has a stale milestone digest")
    expected_payload = copy.deepcopy(old_payload)
    old_rendered = nodes(old_payload)
    need(set(old_rendered) == set(nodes(before))
         and [n["id"] for n in old_payload["nodes"]] == [n["id"] for n in before["nodes"]],
         "Original rendered node inventory or order differs")
    for i, raw_node in enumerate(after["nodes"]):
        key = raw_node["id"]
        prior = old_rendered[key]
        need(node_digest(prior) == node_digest(nodes(before)[key]), "Original rendered contract differs")
        generated_keys = [k for k in prior if k not in nodes(before)[key]]
        need(set(generated_keys) == GENERATED, "Unknown generated node fields")
        result = copy.deepcopy(raw_node)
        for field in generated_keys:
            result[field] = copy.deepcopy(prior[field])
        result["sources"] = [{"path": name, "sha256": sha(read(repo, name))} for name in raw_node["files"]]
        if key != TARGET:
            changed_sources = {row["path"] for row, old_row in zip(result["sources"], prior["sources"])
                               if row != old_row}
            need(len(result["sources"]) == len(prior["sources"]) and changed_sources <= set(updates),
                 "An unapproved peer generated source hash changed")
        expected_payload["nodes"][i] = result
    expected_payload["meta"]["source_digest"] = sha(after_raw)
    expected_payload["meta"]["generated"] = new_payload["meta"]["generated"]
    need(new_payload == expected_payload, "Complete embedded payload has an unrelated change")
    template = read(repo, "blueprint/template.html")
    need(template == old("blueprint/template.html"), "HTML template or header policy changed")
    need(old_page == render(template.decode(), old_payload, old(SVG).decode()), "Original complete page is not its exact rendered payload")
    need(new_page == render(template.decode(), expected_payload, svg.decode()), "Complete HTML changed beyond the approved payload, SVG and legend")
    for page in (old_page, new_page):
        need(page.count(b"<header>") == page.count(b"</header>") == 1, "Header is not unique")
    old_header = old_page[old_page.index(b"<header>"):old_page.index(b"</header>") + 9]
    new_header = new_page[new_page.index(b"<header>"):new_page.index(b"</header>") + 9]
    need(old_header.count(legend(old_payload).encode()) == 1
         and new_header == old_header.replace(legend(old_payload).encode(), legend(expected_payload).encode(), 1),
         "Header changed beyond exact derived legend counts")
    docs = metadata["approved_document_count_spans"]
    doc_paths = set()
    for row in docs:
        name, prior, replacement = row["path"], row["before"].encode(), row["after"].encode()
        need(name in {"README.md", "blueprint/README.md", "leftover_plan.md"} and name not in doc_paths,
             "Unapproved or duplicate count-document path")
        need(old(name).count(prior) == 1 and read(repo, name) == old(name).replace(prior, replacement, 1),
             "Count document changed beyond its reviewed unique span")
        doc_paths.add(name)
    allowed = CORE | set(evidence) | doc_paths
    need(set(metadata["exact_allowed_changed_paths"]) == allowed, "Allowed path inventory is not exact")
    changes = set(git(repo, "diff", "HEAD", "--no-ext-diff", "--name-only", "-z").decode().split("\0")) - {""}
    # Evidence is already integrated and immutable before this read-only check.
    need(changes == CORE | doc_paths, "Working tree changed outside the exact metadata outputs")
    changed_from_base = git(repo, "diff", "--name-only", "--no-ext-diff", base, "--", "blueprint").decode().splitlines()
    need(set(changed_from_base) <= CORE | doc_paths, "Unrelated blueprint/history file changed since baseline")
    need(git(repo, "rev-parse", "HEAD").decode().strip() == head
         and sha(regular(request_path)) == request_sha, "Inputs changed during comparison")
    return {
        "schema": "relative-parameter-fredholm-render-review-23c584/v2",
        "result": RESULT,
        "baseline_commit": base, "checkout_commit": head,
        "proof_commit": accepted["proof_source_commit"], "request_sha256": request_sha,
        "comparison_source_sha256": sha(regular(Path(__file__))),
        "nodes": len(after["nodes"]), "arrows": sum(len(n["needs"]) for n in after["nodes"]),
        "status_counts_before": dict(counts_before), "status_counts_after": dict(counts_after),
        "changed_svg_node_styles": changed_styles,
        "approved_existing_source_updates": sorted(updates),
        "complete_html_compared": True, "complete_svg_compared": True,
        "all_statements_hypotheses_titles_and_peer_statuses_preserved": True,
        "exact_revised_records": sorted(REVISED_ACTIONS),
        "added_arrows": [list(edge) for edge in ADDED_EDGES],
        "removed_arrows": [list(REMOVED_EDGE)],
        "all_prior_ancestors_preserved_except_target": True,
        "exact_node_y_revision": {key: list(value) for key, value in Y_REVISION.items()},
        "mutable_incident_arrows": mutable_edges,
        "other_node_panel_area_and_nonincident_arrow_subtrees_preserved": True,
        "candidate_page_sha256": sha(new_page), "candidate_svg_sha256": sha(svg),
        "candidate_layout_audit_sha256": sha(layout_audit),
        "complete_native_geometry_audit_recomputed": True,
        "revised_frozen_files": {name: sha(read(repo, name)) for name in sorted(REVISED_FROZEN)},
        "actual_generated_utc": new_payload["meta"]["generated"],
        "source_fingerprints_checked": len(audit["sourceSha256"]),
        "owned_root_count": len(owned), "mathematical_acceptance_granted": False,
        "lean_or_builder_execution": False, "repository_mutation": False,
        "network_or_publication": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    repo, output = args.repository.resolve(), args.output.resolve()
    need(not output.exists() and not output.is_relative_to(repo), "Receipt must be new and outside checkout")
    result = compare(repo, args.request.resolve(), args.request_sha256)
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("xb") as stream:
        stream.write(encoded(result))
    print(json.dumps({"result": result["result"], "receipt_sha256": sha(regular(output))}))


if __name__ == "__main__":
    main()
