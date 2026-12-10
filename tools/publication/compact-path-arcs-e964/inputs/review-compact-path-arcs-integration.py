#!/usr/bin/env python3
"""Read-only comparison of one accepted arc publication against immutable main.

No Lean execution, blueprint build, source edits, Git writes, or remote calls.
All repository reads are checked for stability. An optional report must be
outside the reviewed checkout. This verifies publication consistency; the
mathematical and executable acceptance decisions remain separately recorded.
"""
import argparse
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from collections import Counter

ACTION = "generic-topology--compact-path-arcs"
ORIGINAL_COMMIT = "61607d9d81dc6be81a988d753e797a2e6d5eaa59"
SOURCE_COMMIT = "da17d1ab922da4ea7aeef3fd003013a43df8fc7b"
RECEIPT_SHA = "fe38f3d56003b69d461e2c0b230228393a4e0ce604b94ad9f73ead2cfccd16d9"
BUILDER_SHA = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
OWNED = {
    "JainFirst/Topology/CompactPathArcsBasic.lean": "d6abd08cc350bcde05ca40e6005d976c1989b0ecb05baf29448c0eaba46b9741",
    "JainFirst/Topology/CompactPathArcsLocal.lean": "e37d9b394622892614387c57e1784740a1c73fcd6f29cd1760c0d1ac1e2b6499",
    "JainFirst/Topology/CompactPathArcs.lean": "77e9184b0056cb517e7d6577ff19fa0f12b166140379d86a4950a39b5ede09ff",
    "JainFirst/Topology/CompactPathArcsAudit.lean": "7d399c7f6489259983930f7bdd5c6f5a355bc765ad60380022e10828ab406330",
}
ORIGINAL_STATEMENT = (
    "For Hausdorff Y locally homeomorphic to open real subsets, any continuous "
    "h:[a,b]->Y with a<b and distinct endpoint values has a continuous injective "
    "alpha:[0,1]->Y joining those endpoint values whose image is contained in h([a,b])."
)
ORIGINAL_ASSUMPTIONS = (
    "Only contained arc image, not equality with the full old image. Coincident "
    "endpoints are a degenerate point case. No classification of one-manifolds is assumed."
)
OLD_NOTE = (
    "Background location of the native collar application. This exact new statement remains Open; "
    "actual hypotheses and independent source/math review are in "
    "docs/research/proper-ray-native-simplification-20261210/agents/integration-referee/report.md. "
    "No source head or physical-parameter injectivity is inferred from this citation."
)
NEW_NOTE = (
    "The listed topology sources give background for the native collar application. "
    "The exact compact-path arc statement is proved by the accepted CompactPathArcs modules; "
    "the extracted arc has the original ordered endpoints and image contained in the original path image. "
    "Accepted source and local fresh-gate evidence: "
    "blueprint/evidence/compact-path-arcs-e964/verification.json. "
    "These background citations do not establish injectivity of the original physical parameter."
)
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
SOURCE_AUDIT = "blueprint/evidence/complete-source-audit.json"
REFERENCES = "blueprint/math-references.json"
SVG = "blueprint/dependency_graph.svg"
INDEX = "blueprint/index.html"
TEMPLATE = "blueprint/template.html"
GENERATED_NODE = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
GENERATED_META = {"generated", "source_digest", "math_reference_digest", "archivedView", "bundledView"}
NS = "http://www.w3.org/2000/svg"
XLINK = "http://www.w3.org/1999/xlink"
COLORS = {
    "proved": ("#c8e9ae", "#60953b"),
    "partial": ("#c4e2f3", "#507e9a"),
    "open": ("#ffffff", "#777777"),
    "conditional": ("#e5d9f2", "#8a6ba6"),
}
LABELS = {"proved": "Formalized", "partial": "Partial", "open": "Open", "conditional": "Conditional"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def node_map(document):
    rows = document["nodes"]
    ids = [row["id"] for row in rows]
    require(len(ids) == len(set(ids)), "Duplicate node inventory")
    return dict(zip(ids, rows))


def target_delta(before, after, label, update):
    require(set(before) == set(after), label + ": top-level keys changed")
    require({k: v for k, v in before.items() if k != "nodes"} ==
            {k: v for k, v in after.items() if k != "nodes"},
            label + ": metadata/header changed")
    a, b = node_map(before), node_map(after)
    require(list(a) == list(b), label + ": node inventory/order changed")
    changed = [key for key in a if a[key] != b[key]]
    require(changed == [ACTION], label + ": changed actions differ from the one claimed target")
    old, new = a[ACTION], b[ACTION]
    require(old["status"] == "open" and new["status"] == "proved",
            label + ": expected exactly Open to Formalized")
    keys = {key for key in set(old) | set(new) if old.get(key) != new.get(key)}
    require(keys == {"status", "files", "evidence"}, label + ": unexpected target fields changed")
    require(new["files"] == list(dict.fromkeys(old["files"] + list(OWNED))),
            label + ": accepted source list/order differs")
    require(new["evidence"] == update["evidence"], label + ": accepted evidence prose differs")
    for key, expected in {
        "statement": ORIGINAL_STATEMENT, "assumptions": ORIGINAL_ASSUMPTIONS, "needs": []
    }.items():
        require(old[key] == new[key] == expected, label + ": original contract changed: " + key)
    return a, b


def payload(html):
    marker = "const data = "
    require(html.count(marker) == 1, "Rendered data marker inventory differs")
    start = html.index(marker) + len(marker)
    data, end = json.JSONDecoder().raw_decode(html, start)
    require(html[end:end + 1] == ";", "Rendered data terminator differs")
    return data


def embedded_svg(html):
    matches = list(re.finditer(r"<svg\b[\s\S]*?</svg>", html))
    require(len(matches) == 1, "Expected exactly one rendered SVG")
    return matches[0].group()


def same_tree(left, right):
    return (left.tag == right.tag and left.attrib == right.attrib
            and left.text == right.text and left.tail == right.tail
            and len(left) == len(right)
            and all(same_tree(a, b) for a, b in zip(left, right)))


def ready(node, nodes):
    return node["status"] == "open" and all(nodes[key]["status"] == "proved" for key in node["needs"])


def legend(nodes):
    counts = Counter(node["status"] for node in nodes.values())
    lines = [f'    <span><i class="key {status}"></i>{label} ({counts[status]})</span>'
             for status, label in LABELS.items() if counts[status]]
    inputs = sum(ready(node, nodes) for node in nodes.values())
    if inputs:
        lines.append('    <span><i class="key inputs-formalized"></i>'
                     f'Open with formalized inputs ({inputs})</span>')
    return "\n".join(lines)


def check_render_data(rendered, raw, references, hashes, raw_hash, reference_hash, label):
    require(set(rendered) == {"meta", "nodes", "mathSources", "mathReferences"},
            label + ": unexpected rendered top-level data")
    require(set(rendered["meta"]) == set(raw["meta"]) | GENERATED_META,
            label + ": unexpected rendered metadata keys")
    require({k: rendered["meta"][k] for k in raw["meta"]} == raw["meta"],
            label + ": rendered historical metadata/header differs")
    require(rendered["meta"]["source_digest"] == raw_hash and
            rendered["meta"]["math_reference_digest"] == reference_hash,
            label + ": rendered JSON input digest differs")
    require(isinstance(rendered["meta"]["generated"], str), label + ": missing generation timestamp")
    parsed = datetime.datetime.fromisoformat(rendered["meta"]["generated"])
    require(parsed.tzinfo is not None, label + ": generation timestamp lacks timezone")
    actual_nodes = node_map(rendered)
    source_nodes = node_map(raw)
    require(list(actual_nodes) == list(source_nodes), label + ": rendered inventory/order differs")
    for key, node in source_nodes.items():
        expected = copy.deepcopy(node)
        expected["sources"] = [{"path": name, "sha256": hashes[name]} for name in node["files"]]
        binding = references["nodes"][key]
        expected["mathReferences"] = binding["references"]
        expected["mathContext"] = binding["context"]
        expected["mathReferenceNote"] = binding.get("note", "")
        require(actual_nodes[key] == expected, label + ": rendered action data differs: " + key)
    expected_sources = {
        key: {field: source[field] for field in ("author", "title", "edition", "url", "linkType")
              if field in source}
        for key, source in references["sources"].items()
    }
    require(rendered["mathSources"] == expected_sources and
            rendered["mathReferences"] == references["references"],
            label + ": rendered mathematical references differ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--base", required=True, help="Immutable latest-main commit before this publication")
    parser.add_argument("--accepted-update", required=True, type=Path,
                        help="Root-accepted publisher payload or its explicit proposal envelope")
    parser.add_argument("--output", type=Path, help="Optional report outside the checkout")
    args = parser.parse_args()
    root = args.repo.resolve()
    require(re.fullmatch(r"[0-9a-f]{40}", args.base), "A full immutable baseline commit is required")
    if args.output:
        require(not args.output.resolve().is_relative_to(root), "Refusing report writes inside the checkout")
    environment = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")
    def git(*parts):
        return subprocess.check_output(
            ["git", "-C", str(root), "--no-optional-locks", *parts], env=environment)
    require(git("rev-parse", args.base + "^{commit}").decode().strip() == args.base,
            "Baseline commit differs")
    # Restrict the entire publication, including paths not named in the source
    # audit. Ignored build products are not publication inputs. No controller,
    # workflow, peer document, or unrelated untracked file is admitted here.
    allowed_paths = {MILESTONES, CATALOGUE, SOURCE_AUDIT, REFERENCES, SVG, INDEX,
                     "README.md", "blueprint/README.md"}
    allowed_prefixes = (
        "blueprint/evidence/compact-path-arcs-e964/",
        "docs/validation/compact-path-arcs-e964/",
    )
    tracked_changes = set(filter(None, git(
        "diff", "--no-ext-diff", "--no-renames", "--name-only", "-z", args.base, "--"
    ).decode().split("\0")))
    untracked_changes = set(filter(None, git(
        "ls-files", "--others", "--exclude-standard", "-z"
    ).decode().split("\0")))
    ignored_owned_changes = set(filter(None, git(
        "ls-files", "--others", "--ignored", "--exclude-standard", "-z", "--", *allowed_prefixes
    ).decode().split("\0")))
    publication_paths = tracked_changes | untracked_changes | ignored_owned_changes
    unexpected_paths = sorted(name for name in publication_paths
                              if name not in allowed_paths and
                              not name.startswith(allowed_prefixes))
    require(not unexpected_paths, "Unapproved publication paths: " + repr(unexpected_paths))
    baseline = {}
    current = {}
    streamed_sources = {}
    def old(name):
        if name not in baseline:
            baseline[name] = git("show", args.base + ":" + name)
        return baseline[name]
    def path(name):
        p = root / name
        require(not Path(name).is_absolute() and p.resolve().is_relative_to(root)
                and p.is_file() and not p.is_symlink(), "Nonregular/outside input: " + name)
        return p
    def now(name):
        if name not in current:
            current[name] = path(name).read_bytes()
        return current[name]
    def old_json(name):
        return json.loads(old(name))
    def now_json(name):
        return json.loads(now(name))

    proposal = json.loads(args.accepted_update.read_text())
    update = proposal.get("publisher_update", proposal)
    require(update["action"] == ACTION and update["source_sha256"] == OWNED,
            "Accepted update does not bind the exact arc contribution")
    require("hosted" not in update["evidence"].lower(),
            "Evidence text must describe the actual local acceptance route")
    require(update["receipt_path"] in update["evidence"], "Target evidence lacks accepted receipt path")
    require(sha(now(update["receipt_path"])) == RECEIPT_SHA, "Exact accepted verification receipt differs")
    receipt = now_json(update["receipt_path"])
    require(receipt["status"] == "verified" and receipt["source_commit"] == SOURCE_COMMIT,
            "Accepted receipt identity differs")

    original = now_json("docs/validation/compact-path-arcs-e964/original-action.json")
    require(original["sourceCommit"] == ORIGINAL_COMMIT, "Original action snapshot identity differs")
    raw_before, raw_after = old_json(MILESTONES), now_json(MILESTONES)
    active_before, active_after = target_delta(raw_before, raw_after, MILESTONES, update)
    require(original["node"] == active_before[ACTION], "Baseline differs from complete original action")
    cat_before, cat_after = target_delta(old_json(CATALOGUE), now_json(CATALOGUE), CATALOGUE, update)
    require(all(node == cat_before[key] for key, node in active_before.items()) and
            all(node == cat_after[key] for key, node in active_after.items()),
            "Active/catalogue records disagree")
    catalogue_count = len(cat_after)
    del cat_before, cat_after

    audit_before, audit_after = old_json(SOURCE_AUDIT), now_json(SOURCE_AUDIT)
    allowed_audit = {"activeContracts", "sourceSha256"}
    require({k: v for k, v in audit_before.items() if k not in allowed_audit} ==
            {k: v for k, v in audit_after.items() if k not in allowed_audit},
            "Historical/global source-audit fields changed")
    contracts_before, contracts_after = audit_before["activeContracts"], audit_after["activeContracts"]
    require(list(contracts_before) == list(contracts_after), "Active-contract inventory/order changed")
    require(set(contracts_after) == set(active_after), "Source audit does not match active inventory")
    require([key for key in contracts_before if contracts_before[key] != contracts_after[key]] == [ACTION],
            "A peer source-review contract changed")
    allowed_contract = {"nodeSha256", "reviewBasis", "sourceChecks", "scope"}
    old_contract, new_contract = contracts_before[ACTION], contracts_after[ACTION]
    require({k: v for k, v in old_contract.items() if k not in allowed_contract} ==
            {k: v for k, v in new_contract.items() if k not in allowed_contract},
            "Unexpected target source-audit fields changed")
    digest = sha(json.dumps({k: v for k, v in active_after[ACTION].items() if k not in GENERATED_NODE},
                            ensure_ascii=False, sort_keys=True).encode())
    require(new_contract["nodeSha256"] == digest and
            new_contract["reviewBasis"] == update["review_basis"] and
            new_contract["sourceChecks"] == update["source_checks"] and
            new_contract["scope"] == update["review_scope"], "Accepted target source-review record differs")
    for name in update["review_basis"]:
        now(name)
    for check in update["source_checks"]:
        now(check["path"])
    hashes_before, hashes_after = audit_before["sourceSha256"], audit_after["sourceSha256"]
    require(set(hashes_before) <= set(hashes_after), "A historical source fingerprint was removed")
    require([name for name in hashes_after if name in hashes_before] == list(hashes_before),
            "Historical source fingerprint order changed")
    hash_changes = {name for name in set(hashes_before) | set(hashes_after)
                    if hashes_before.get(name) != hashes_after.get(name)}
    require(hash_changes <= set(OWNED), "A non-owned source fingerprint changed")
    require(all(hashes_after[name] == value for name, value in OWNED.items()),
            "Accepted owned source fingerprints differ")
    for name, digest in hashes_after.items():
        actual = file_sha(path(name))
        require(actual == digest, "Actual source differs from its retained fingerprint: " + name)
        streamed_sources[name] = actual
    del audit_before, audit_after, contracts_before, contracts_after
    for name, digest in OWNED.items():
        require(sha(old(name)) == sha(now(name)) == digest,
                "This publication changed a previously merged proof source: " + name)
    lean_changes = git("diff", "--no-ext-diff", "--name-only", args.base, "--", "*.lean").decode().splitlines()
    untracked_lean = git("ls-files", "--others", "--exclude-standard", "--", "*.lean").decode().splitlines()
    require(not lean_changes and not untracked_lean, "Lean sources changed during metadata publication")

    refs_before, refs_after = old_json(REFERENCES), now_json(REFERENCES)
    require({k: v for k, v in refs_before.items() if k != "nodes"} ==
            {k: v for k, v in refs_after.items() if k != "nodes"},
            "Mathematical reference sources/catalogue changed")
    bindings_before, bindings_after = refs_before["nodes"], refs_after["nodes"]
    require(list(bindings_before) == list(bindings_after), "Reference-binding inventory/order changed")
    require([key for key in bindings_before if bindings_before[key] != bindings_after[key]] == [ACTION],
            "Peer mathematical reference binding changed")
    expected_binding = copy.deepcopy(bindings_before[ACTION])
    require(expected_binding["note"] == OLD_NOTE, "Prior arc reference note differs")
    expected_binding["note"] = NEW_NOTE
    require(bindings_after[ACTION] == expected_binding, "Authorized target-only reference-note delta differs")

    # Source metadata equality alone would not protect the actual manuscript.
    # Check every locally shipped reference PDF and TeX file against both its
    # immutable baseline bytes and the explicit reference-catalogue digest.
    protected_mathematical_inputs = {}
    for key, source in refs_after["sources"].items():
        for field, digest_field in (("path", "sha256"), ("tex", "texSha256")):
            if source.get(field):
                name = source[field]
                require(old(name) == now(name), "Mathematical source bytes changed: " + key + "/" + name)
                digest = sha(now(name))
                require(digest == source[digest_field], "Recorded mathematical source hash differs: " + name)
                protected_mathematical_inputs[name] = digest

    unchanged = {
        "blueprint/build.py", TEMPLATE, "blueprint/frozen.json", "blueprint/frozen.lock.json",
        "blueprint/frozen_layout.json", "blueprint/layout_areas.json", "blueprint/organized_layout.py",
        "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        "tools/lean/ci.py", "tools/lean/lean_gate.py", "tools/lean/local_ci.py",
    }
    lock = old_json("blueprint/frozen.lock.json")
    unchanged.update("blueprint/" + name for name in lock["files"])
    unchanged_hashes = {}
    for name in sorted(unchanged):
        require(old(name) == now(name), "Frozen/configuration/template/controller file changed: " + name)
        unchanged_hashes[name] = sha(now(name))
    require(unchanged_hashes["blueprint/build.py"] == BUILDER_SHA, "Reviewed builder bytes differ")
    for name, digest in lock["files"].items():
        require(sha(now("blueprint/" + name)) == digest, "Frozen lock hash differs: " + name)
    inventory = now_json("blueprint/frozen.json")
    structure = {"groups": raw_after["meta"]["groups"],
                 "nodes": [{key: node[key] for key in ("id", "title", "group", "needs")}
                           for node in raw_after["nodes"]]}
    require(structure == inventory and len(active_after) == lock["nodes"] and
            sum(len(node["needs"]) for node in active_after.values()) == lock["edges"],
            "Frozen node/edge structure differs")

    html_before, html_after = old(INDEX).decode(), now(INDEX).decode()
    data_before, data_after = payload(html_before), payload(html_after)
    check_render_data(data_before, raw_before, refs_before, hashes_before,
                      sha(old(MILESTONES)), sha(old(REFERENCES)), "baseline")
    check_render_data(data_after, raw_after, refs_after, hashes_after,
                      sha(now(MILESTONES)), sha(now(REFERENCES)), "publication")
    require(all(data_before["meta"][key] == data_after["meta"][key]
                for key in ("archivedView", "bundledView")), "Rendered history routes changed")
    render_before, render_after = node_map(data_before), node_map(data_after)
    require([key for key in render_before if render_before[key] != render_after[key]] == [ACTION],
            "A peer rendered record changed")
    target_render_fields = {key for key in set(render_before[ACTION]) | set(render_after[ACTION])
                            if render_before[ACTION].get(key) != render_after[ACTION].get(key)}
    require(target_render_fields == {"status", "files", "evidence", "sources", "mathReferenceNote"},
            "Unexpected rendered target fields changed")

    svg_before, svg_after = old(SVG).decode(), now(SVG).decode()
    require(embedded_svg(html_before) == svg_before.rstrip("\n") and
            embedded_svg(html_after) == svg_after.rstrip("\n"), "HTML/SVG graph bytes differ")
    expected_graph = ET.fromstring(svg_before)
    group_nodes = {
        group.get("id").removeprefix("node-"): group
        for group in expected_graph.findall(f".//{{{NS}}}g") if group.get("class") == "node"
    }
    require(set(group_nodes) == set(active_after), "Rendered SVG node inventory differs")
    for key, group in group_nodes.items():
        node = active_after[key]
        is_ready = ready(node, active_after)
        group.set("data-inputs-formalized", str(is_ready).lower())
        fill, stroke = COLORS[node["status"]]
        for tag in ("ellipse", "polygon", "path"):
            for shape in group.iter(f"{{{NS}}}{tag}"):
                shape.set("fill", fill)
                shape.set("stroke", "#263341" if is_ready else stroke)
                shape.set("stroke-width", "3" if is_ready else "2" if key == "target" else "1")
                shape.attrib.pop("vector-effect", None)
        for link in group.iter(f"{{{NS}}}a"):
            link.set(f"{{{XLINK}}}title",
                     f'{node["title"]} — {LABELS[node["status"]]} · {node["paperLabel"]}' +
                     (" · All inputs Formalized" if is_ready else ""))
    require(same_tree(expected_graph, ET.fromstring(svg_after)),
            "Graph geometry/order/decoration changed beyond exact status styling")
    del expected_graph, group_nodes
    template = now(TEMPLATE).decode()
    for marker in ("/*BLUEPRINT_DATA*/", "<!--BLUEPRINT_DAG-->", "<!--BLUEPRINT_LEGEND-->"):
        require(template.count(marker) == 1, "Template marker inventory differs")
    for label, rendered, raw_svg, html, nodes in (
        ("baseline", data_before, svg_before, html_before, active_before),
        ("publication", data_after, svg_after, html_after, active_after),
    ):
        require("<!--BLUEPRINT_LEGEND-->" not in raw_svg, "Unexpected template marker in SVG")
        cursor = 0
        for part in re.split(r"(/\*BLUEPRINT_DATA\*/|<!--BLUEPRINT_DAG-->|<!--BLUEPRINT_LEGEND-->)", template):
            if part == "/*BLUEPRINT_DATA*/":
                chunks = (chunk.replace("<", "\\u003c") for chunk in
                          json.JSONEncoder(ensure_ascii=False).iterencode(rendered))
            elif part == "<!--BLUEPRINT_DAG-->":
                chunks = (raw_svg,)
            elif part == "<!--BLUEPRINT_LEGEND-->":
                chunks = (legend(nodes),)
            else:
                chunks = (part,)
            for chunk in chunks:
                require(html.startswith(chunk, cursor),
                        label + ": static page/header or derived legend differs")
                cursor += len(chunk)
        require(cursor == len(html), label + ": extra rendered page bytes")

    before_counts = Counter(node["status"] for node in active_before.values())
    after_counts = Counter(node["status"] for node in active_after.values())
    expected_counts = before_counts.copy()
    expected_counts["open"] -= 1
    expected_counts["proved"] += 1
    require(after_counts == expected_counts, "Expected exactly one Open to Formalized transition")
    summary_pattern = re.compile(
        r"(?m)^The active blueprint has \*\*\d+ actions and \d+ arrows: "
        r"\d+ Formalized, \d+ Open and \d+ Conditional\*\*\."
    )
    expected_summary = (
        f'The active blueprint has **{len(active_after)} actions and {lock["edges"]} arrows: '
        f'{after_counts["proved"]} Formalized, {after_counts["open"]} Open and '
        f'{after_counts["conditional"]} Conditional**.'
    )
    readme_summary_updates = {}
    for name in ("README.md", "blueprint/README.md"):
        prior_text, current_text = old(name).decode(), now(name).decode()
        matches = list(summary_pattern.finditer(prior_text))
        require(len(matches) == 1, "Expected exactly one current summary in " + name)
        require(summary_pattern.sub(lambda _: expected_summary, prior_text) == current_text,
                "README changed beyond its authorized current-count fragment: " + name)
        readme_summary_updates[name] = {"before": matches[0].group(), "after": expected_summary}
    for name, raw in current.items():
        require(path(name).read_bytes() == raw, "Concurrent reviewed-file change: " + name)
    for name, digest in streamed_sources.items():
        require(file_sha(path(name)) == digest, "Concurrent source change: " + name)
    report = {
        "schema": "compact-path-arcs-independent-publication-review/v1",
        "status": "verified",
        "scope": "Read-only exact target publication comparison; no build or compiler execution.",
        "baseline_commit": args.base,
        "head_at_review": git("rev-parse", "HEAD").decode().strip(),
        "target": ACTION, "original_contract_commit": ORIGINAL_COMMIT,
        "original_statement_assumptions_needs_preserved": True,
        "all_peer_records_and_inventory_order_preserved": True,
        "active_nodes": len(active_after), "catalogue_nodes": catalogue_count,
        "frozen_edges": lock["edges"], "status_before": dict(before_counts),
        "status_after": dict(after_counts), "transition": {"open": -1, "proved": 1},
        "raw_target_changed_fields": ["status", "files", "evidence"],
        "source_audit_changed_contracts": [ACTION],
        "source_audit_changed_fingerprints": sorted(hash_changes),
        "source_fingerprints_checked": len(hashes_after),
        "all_historical_audit_fields_preserved": True,
        "accepted_local_verification_sha256": RECEIPT_SHA,
        "owned_sources": OWNED, "unchanged_frozen_config_template_files": unchanged_hashes,
        "protected_mathematical_inputs": protected_mathematical_inputs,
        "publication_changed_paths": sorted(publication_paths),
        "allowed_publication_paths": sorted(allowed_paths),
        "allowed_owned_evidence_prefixes": list(allowed_prefixes),
        "readme_current_summary_updates": readme_summary_updates,
        "math_reference_changed_bindings": [ACTION], "math_reference_changed_fields": ["note"],
        "new_math_reference_note": NEW_NOTE,
        "rendered_target_changed_fields": sorted(target_render_fields),
        "rendered_peers_unchanged": True, "rendered_json_matches_source_data": True,
        "rendered_header_and_static_page_match_unchanged_template": True,
        "svg_geometry_order_edges_and_decorations_preserved": True,
        "ready_open_before": sum(ready(n, active_before) for n in active_before.values()),
        "ready_open_after": sum(ready(n, active_after) for n in active_after.values()),
        "generated_timestamp_ignored_for_before_after_comparison": True,
        "reviewed_input_sha256": {name: sha(current[name]) for name in
            (MILESTONES, CATALOGUE, SOURCE_AUDIT, REFERENCES, INDEX, SVG)},
        "reviewer_script_sha256": sha(Path(__file__).read_bytes()),
        "acceptance_boundary": "Consistency of the published target-only metadata with separately accepted mathematics and local fresh-gate evidence; no new proof acceptance, build, source change, or remote mutation.",
    }
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output:
        require(not args.output.exists(), "Refusing to overwrite an existing report")
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        print(json.dumps({"status": "rejected", "error": str(error)}), file=sys.stderr)
        raise SystemExit(1)

