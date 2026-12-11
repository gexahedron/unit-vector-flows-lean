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
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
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
CORE = {MILESTONES, CATALOGUE, AUDIT, SVG, PAGE, LAYOUT_AUDIT}
FROZEN = {"blueprint/frozen.json", "blueprint/frozen_layout.json",
          "blueprint/frozen.lock.json", "blueprint/layout_areas.json"}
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
    need(request.get("schema") == "relative-parameter-fredholm-publication-request-23c584/v1"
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
         and set(metadata["metadata_preimage_sha256"]) == CORE, "Incomplete preimage scope")
    policy = request["mutation_policy"]
    need(policy == {
        "only_action_status_change": TARGET,
        "preserve_target_statement_hypotheses_needs_and_witnesses": True,
        "preserve_all_peer_nodes_and_contract_reviews": True,
        "preserve_frozen_positions_and_all_arrow_subtrees": True,
        "allow_derived_ready_border_recalculation": True,
        "run_unchanged_builder_without_freeze_or_relayout": True,
        "require_current_main_again_before_push": True,
        "force_push": False, "main_branch_push": False,
        "mcp_upload_generated_html_or_svg": False,
        "publication_requires_separate_independent_review": True}, "Mutation policy changed")
    return request, owned, inventory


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
    for name in FROZEN:
        need(read(repo, name) == old(name), "Frozen layout or structure changed: " + name)
    need(read(repo, "blueprint/build.py") == old("blueprint/build.py"), "Builder changed")
    approved = parse(checked_reference(repo, metadata["approved_target_delta"]))
    need(set(approved) == {"target", "targetReview", "catalogueEvidence", "auditEvidence", "evidenceFiles"},
         "Unexpected approved-delta schema")
    before_raw, after_raw = old(MILESTONES), read(repo, MILESTONES)
    before, after = parse(before_raw), parse(after_raw)
    original, target = nodes(before)[TARGET], approved["target"]
    need(original["status"] == "open" and node_digest(original) == metadata["target_before_reviewed_action_digest"],
         "Original action changed or was already closed")
    need(set(original) == set(target)
         and {k: v for k, v in original.items() if k not in {"status", "files", "evidence"}}
         == {k: v for k, v in target.items() if k not in {"status", "files", "evidence"}}
         and target["status"] == "proved", "Target statement, hypotheses, witnesses or needs changed")
    need(isinstance(target["evidence"], str) and target["evidence"].strip(), "Missing target evidence")
    need(target["files"][:len(original["files"])] == original["files"]
         and len(target["files"]) == len(set(target["files"])), "Original citations changed or duplicated")
    need(after == replace_target(before, target), "Unrelated milestone or metadata changed")
    counts_before, counts_after = Counter(n["status"] for n in before["nodes"]), Counter(n["status"] for n in after["nodes"])
    expected_counts = counts_before.copy()
    expected_counts["open"] -= 1
    expected_counts["proved"] += 1
    need(counts_after == expected_counts, "Not exactly one Open-to-Formalized transition")
    catalogue = parse(old(CATALOGUE))
    need(nodes(catalogue)[TARGET] == original and OWN_KEY not in catalogue["sourceEvidence"], "Catalogue precondition differs")
    catalogue = replace_target(catalogue, target)
    catalogue = rebind_current_source_records(
        repo, catalogue, metadata["approved_existing_source_fingerprint_updates"], inventory, base)
    catalogue["sourceEvidence"][OWN_KEY] = approved["catalogueEvidence"]
    need(parse(read(repo, CATALOGUE)) == catalogue, "Peer catalogue data changed")
    old_audit, audit = parse(old(AUDIT)), parse(read(repo, AUDIT))
    review, prior_review = approved["targetReview"], old_audit["activeContracts"][TARGET]
    need(set(review) == set(prior_review) and review["nodeSha256"] == node_digest(target), "Target review does not bind the exact contract")
    for field in ("reviewBasis", "sourceChecks"):
        need(review[field][:len(prior_review[field])] == prior_review[field]
             and len(review[field]) > len(prior_review[field]), "Original review information was removed")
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
    expected_audit["activeContracts"][TARGET] = review
    expected_audit["sourceSha256"].update(additions)
    for name, row in updates.items():
        need(set(row) == {"before", "after"} and old_audit["sourceSha256"].get(name) == row["before"]
             and sha(read(repo, name)) == row["after"] == inventory["files"][name]["sha256"],
             "Existing owned source update is not exactly bound")
        expected_audit["sourceSha256"][name] = row["after"]
    need(OWN_KEY not in expected_audit, "Owned evidence packet already exists")
    expected_audit["statusCounts"] = dict(counts_after)
    expected_audit[OWN_KEY] = approved["auditEvidence"]
    need(audit == expected_audit, "Peer review, fingerprint or audit metadata changed")
    for name, expected in audit["sourceSha256"].items():
        need(sha(read(repo, name)) == expected, "Retained source-audit bytes are stale: " + name)
    need(set(target["files"]) <= set(original["files"]) | owned | set(evidence), "New citation leaves accepted scope")
    for row in review["sourceChecks"][len(prior_review["sourceChecks"]):]:
        need(row["path"] in owned and row.get("declaration") and row.get("materialHypotheses"),
             "New source check lacks an accepted declaration or its hypotheses")
    svg, changed_styles = expected_svg(old(SVG), before, after)
    need(read(repo, SVG) == svg, "Complete SVG changed beyond the target and derived ready borders")
    layout_audit = expected_layout_audit(old(LAYOUT_AUDIT),
        {"milestones.json": before_raw, "layout_areas.json": old("blueprint/layout_areas.json"),
         "dependency_graph.svg": old(SVG)},
        {"milestones.json": after_raw, "layout_areas.json": read(repo, "blueprint/layout_areas.json"),
         "dependency_graph.svg": svg})
    need(read(repo, LAYOUT_AUDIT) == layout_audit,
         "Layout audit changed beyond the exact derived file hashes")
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
        "schema": "relative-parameter-fredholm-render-review-23c584/v1",
        "result": "accepted_target_only_metadata_and_complete_rendered_delta",
        "baseline_commit": base, "checkout_commit": head,
        "proof_commit": accepted["proof_source_commit"], "request_sha256": request_sha,
        "comparison_source_sha256": sha(regular(Path(__file__))),
        "nodes": len(after["nodes"]), "arrows": sum(len(n["needs"]) for n in after["nodes"]),
        "status_counts_before": dict(counts_before), "status_counts_after": dict(counts_after),
        "changed_svg_node_styles": changed_styles,
        "approved_existing_source_updates": sorted(updates),
        "complete_html_compared": True, "complete_svg_compared": True,
        "all_peer_contracts_and_statuses_preserved": True,
        "all_frozen_geometry_and_arrows_preserved": True,
        "candidate_page_sha256": sha(new_page), "candidate_svg_sha256": sha(svg),
        "candidate_layout_audit_sha256": sha(layout_audit),
        "layout_audit_preserved_except_exact_file_hashes": True,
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
