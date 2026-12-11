#!/usr/bin/env python3
"""Assemble one unpublished blueprint copy; never change a source checkout or Git ref.

The default baseline/rehearsal modes cannot produce publication-eligible output.
The assemble mode additionally requires complete accepted proof-stage records and
a separately reviewed seal bound to the exact request. This worker does not
establish Lean or mathematical acceptance; it checks the sealed evidence inputs.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import xml.etree.ElementTree as ET

ACTION = "continuation-maps--level-class-conservation"
EVIDENCE_PATH = "blueprint/evidence/continuation-class-b88d/closure-provenance.json"
INPUTS = (
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
)
OUTPUTS = (
    "blueprint/index.html", "blueprint/dependency_graph.svg",
    "blueprint/layout-audit.json", "blueprint/archived.html", "blueprint/bundled.html",
    "blueprint/dependency-tree.html", "blueprint/dependency_tree.svg",
    "blueprint/tree-layout-audit.json",
)
FROZEN = (
    "blueprint/frozen.lock.json", "blueprint/frozen.json",
    "blueprint/frozen_layout.json", "blueprint/layout_areas.json",
    "blueprint/dependency_tree.lock.json", "blueprint/dependency_tree_layout.json",
)
VIEWS = (
    ("grouped", "blueprint/index.html", "blueprint/dependency_graph.svg",
     "blueprint/layout-audit.json", "blueprint/frozen_layout.json"),
    ("tree", "blueprint/dependency-tree.html", "blueprint/dependency_tree.svg",
     "blueprint/tree-layout-audit.json", "blueprint/dependency_tree_layout.json"),
)
PROOF_PATHS = (
    "JainFirst/Unconditional/ContinuationLevelClass/OriginalCylindricalConservationExistence.lean",
    "JainFirst/Unconditional/ContinuationLevelClass/OriginalCylindricalCollaredConservation.lean",
    "JainFirst/Unconditional/ContinuationLevelClass/ActualCollaredForestClassTransfer.lean",
    "JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalConservationTarget.lean",
    "JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalConservationExistence.lean",
    "JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalConservationPaper.lean",
)
STAGES = {
    "root26": {"owners": 26, "public": 44, "material": 0},
    "forest45": {"owners": 45, "public": 138, "material": 34},
    "compact7": {"owners": 7, "public": 18, "material": 0},
    "geometry35": {"owners": 35, "public": 46, "material": 2},
    "topology15": {"owners": 15, "public": 45, "material": 7},
}
SVG = "http://www.w3.org/2000/svg"
XLINK = "http://www.w3.org/1999/xlink"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def relative(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and str(p) == name,
            "Unsafe relative path: " + name)
    return Path(*p.parts)


def counts(nodes):
    result = {"proved": 0, "open": 0, "conditional": 0}
    for node in nodes:
        require(node["status"] in result, "Unexpected status")
        result[node["status"]] += 1
    return result


def fingerprint(path):
    data = path.read_bytes()
    return {"sha256": sha(data), "git_blob": blob(data), "bytes": len(data),
            "mode": oct(path.stat().st_mode & 0o777)}


def snapshot(root):
    result = {}
    for p in sorted(root.rglob("*")):
        require(not p.is_symlink(), "Unexpected symlink: " + str(p))
        if p.is_file():
            result[p.relative_to(root).as_posix()] = fingerprint(p)
    return result


def geometry_signature(path):
    root = ET.parse(path).getroot()
    paint = {"fill", "stroke", "stroke-width", "vector-effect",
             "data-inputs-formalized", "data-complete", "{" + XLINK + "}title"}
    def walk(e):
        return [e.tag, sorted((k, v) for k, v in e.attrib.items() if k not in paint),
                e.text, e.tail, [walk(c) for c in e]]
    value = walk(root)
    return sha(json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode())


def load_builder(root):
    path = root / "blueprint/build.py"
    spec = importlib.util.spec_from_file_location("b88d_bound_blueprint_builder", path)
    module = importlib.util.module_from_spec(spec)
    old = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec.loader.exec_module(module)
    finally:
        sys.dont_write_bytecode = old
    return module


def proof_gate(request, mode, seal_path):
    if mode != "assemble":
        require(seal_path is None, "A rehearsal must not consume an acceptance seal")
        return {"accepted": False, "reason": "Unpublished " + mode}
    require(seal_path is not None, "Final assembly requires an independent acceptance seal")
    require(request.get("rehearsal_only") is False, "A rehearsal request cannot authorize assembly")
    seal = read_json(seal_path)
    require(seal.get("action") == ACTION, "Seal action mismatch")
    require(seal.get("request_sha256") == request["_request_sha256"], "Seal/request mismatch")
    require(seal.get("source_commit") == request["source_commit"], "Seal/source mismatch")
    require(seal.get("approved_for_assembly") is True, "Seal is not enabled")
    require(re.fullmatch(r"[0-9a-f]{40}", seal.get("independent_review_blob", "")),
            "Missing independent seal review")
    require(request.get("proof_acceptance_complete") is True, "Proof acceptance is incomplete")
    supplied = request.get("proof_stages", {})
    require(set(supplied) == set(STAGES), "Wrong proof-stage inventory")
    for name, expected in STAGES.items():
        row = supplied[name]
        require(row.get("status") == "accepted" and row.get("compiler_conclusion") == "success",
                "Stage is not accepted: " + name)
        require(row.get("counts") == expected, "Stage counts mismatch: " + name)
        require(row.get("primary_validator_pass") is True
                and row.get("independent_validator_pass") is True,
                "Missing validator acceptance: " + name)
        for key in ("source_commit", "source_tree", "source_inventory_blob",
                    "execution_receipt_blob", "semantic_review_blob",
                    "canonical_log_manifest_blob"):
            require(re.fullmatch(r"[0-9a-f]{40}", row.get(key, "")),
                    "Missing immutable stage binding: " + name + "/" + key)
        require(re.fullmatch(r"[0-9a-f]{64}", row.get("canonical_log_sha256", "")),
                "Missing canonical log digest: " + name)
        for key in ("run_id", "job_id", "attempt"):
            require(isinstance(row.get(key), int) and row[key] > 0,
                    "Missing exact execution identity: " + name + "/" + key)
    require(request.get("original_contract_review_pass") is True,
            "Original action-contract review is not accepted")
    require(re.fullmatch(r"[0-9a-f]{40}", request.get("original_contract_review_blob", "")),
            "Missing original-contract receipt")
    return {"accepted": True, "seal": seal, "stage_names": list(STAGES)}


def copy_bound_inputs(source, tree, binding, request):
    require(binding["source_commit"] == request["source_commit"], "Snapshot commit mismatch")
    require(binding["source_tree"] == request["source_tree"], "Snapshot tree mismatch")
    names = [row["path"] for row in binding["files"]]
    require(len(names) == len(set(names)), "Duplicate bound source file")
    required = set(INPUTS + OUTPUTS + FROZEN) | {
        "AGENTS.md", "blueprint/build.py", "blueprint/geometry.py",
        "blueprint/arrow_geometry.py", "blueprint/template.html", "blueprint/archive_template.html",
    }
    require(required <= set(names), "Snapshot omits an essential builder input/output")
    for row in binding["files"]:
        rel = relative(row["path"])
        src = source / rel
        require(src.is_file() and not src.is_symlink(), "Missing bound input: " + row["path"])
        require(src.resolve().is_relative_to(source), "Bound input escapes its snapshot")
        data = src.read_bytes()
        require(sha(data) == row["sha256"] and blob(data) == row["git_blob"],
                "Fresh snapshot bytes differ: " + row["path"])
        require(row["mode"] in ("100644", "100755"), "Unexpected snapshot mode")
        dst = tree / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
        dst.chmod(0o755 if row["mode"] == "100755" else 0o644)
    for name, expected in request["critical_inputs"].items():
        f = fingerprint(tree / relative(name))
        require(f["sha256"] == expected["sha256"] and f["git_blob"] == expected["git_blob"],
                "Critical input binding mismatch: " + name)
    for lock_path in ("blueprint/frozen.lock.json", "blueprint/dependency_tree.lock.json"):
        lock = read_json(tree / lock_path)
        for name, digest in lock["files"].items():
            require(sha((tree / "blueprint" / relative(name)).read_bytes()) == digest,
                    "Frozen lock mismatch: " + lock_path + "/" + name)


def verify_proof_sources(tree, request, mode, draft_root):
    sources = request["proof_sources"]
    require([r["path"] for r in sources] == list(PROOF_PATHS), "Proof source list changed")
    for row in sources:
        rel = relative(row["path"])
        target = tree / rel
        if mode == "rehearsal":
            require(draft_root is not None, "Rehearsal needs explicit candidate sources")
            src = draft_root / rel
            require(src.is_file() and not src.is_symlink(), "Missing candidate source: " + row["path"])
            require(src.resolve().is_relative_to(draft_root), "Candidate source escapes its directory")
            data = src.read_bytes()
            require(not target.exists() or target.read_bytes() == data,
                    "A rehearsal cannot overwrite a different landed source")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        require(target.is_file(), "Accepted proof source has not landed: " + row["path"])
        f = fingerprint(target)
        require(f["sha256"] == row["sha256"] and f["git_blob"] == row["git_blob"],
                "Proof source binding mismatch: " + row["path"])
        lines = target.read_text(encoding="utf-8").splitlines()
        for check in row["source_checks"]:
            line = check["line"]
            require(check["path"] == row["path"], "Source-check owner mismatch")
            require(isinstance(line, int) and 1 <= line <= len(lines), "Invalid declaration line")
            short = check["declaration"].split(".")[-1]
            require(re.match(r"^(?:private\s+)?(?:theorem|def|abbrev)\s+"
                             + re.escape(short) + r"(?=\s|[:({]|$)", lines[line - 1].strip()),
                    "Declaration is not at its bound line: " + check["declaration"])


def mutate_one_action(tree, request, mode, gate, builder):
    data = read_json(tree / INPUTS[0])
    catalogue = read_json(tree / INPUTS[1])
    audit = read_json(tree / INPUTS[2])
    old = copy.deepcopy((data, catalogue, audit))
    dn = [n for n in data["nodes"] if n["id"] == ACTION]
    cn = [n for n in catalogue["nodes"] if n["id"] == ACTION]
    require(len(dn) == len(cn) == 1 and dn[0] == cn[0], "Target copies differ")
    target = dn[0]
    require(target["status"] == "open", "Target is not the active Open action")
    require(builder.reviewed_action_digest(target) == request["expected_action_digest"],
            "Fresh action contract changed")
    require(counts(data["nodes"]) == request["expected_counts"], "Fresh counts changed")
    live = {n["id"]: n for n in data["nodes"]}
    require(len(target["needs"]) == 6
            and target["needs"] == request["expected_inputs"], "Action input list changed")
    require(all(live[k]["status"] == "proved" for k in target["needs"]),
            "An action input is unfinished")
    require(audit["statusCounts"] == counts(data["nodes"]), "Original audit counts are stale")
    if mode == "baseline":
        return data, {"mutated": False, "counts": counts(data["nodes"])}
    candidate = copy.deepcopy(target)
    candidate["status"] = "proved"
    candidate["files"] = target["files"] + [p for p in PROOF_PATHS if p not in target["files"]]
    candidate["evidence"] = request["evidence"]
    if mode == "rehearsal":
        candidate["evidence"] = (
            "UNPUBLISHED REHEARSAL ONLY. Pending proof sources have not received full acceptance. "
            + candidate["evidence"])
    require({k for k in set(target) | set(candidate) if target.get(k) != candidate.get(k)}
            <= {"status", "files", "evidence"}, "Unexpected target-field change")
    for rows in (data["nodes"], catalogue["nodes"]):
        rows[rows.index(next(n for n in rows if n["id"] == ACTION))] = copy.deepcopy(candidate)
    review = audit["activeContracts"][ACTION]
    review["nodeSha256"] = builder.reviewed_action_digest(candidate)
    review["reviewBasis"] = list(dict.fromkeys(review["reviewBasis"] + [EVIDENCE_PATH]))
    for row in request["proof_sources"]:
        checks = row["source_checks"]
        review["sourceChecks"].extend(copy.deepcopy(checks))
        old_digest = audit["sourceSha256"].get(row["path"])
        require(old_digest is None or old_digest == row["sha256"],
                "An unrelated existing source fingerprint would be replaced")
        audit["sourceSha256"][row["path"]] = row["sha256"]
    audit["statusCounts"] = counts(data["nodes"])
    require([n["id"] for n in data["nodes"]] == [n["id"] for n in old[0]["nodes"]],
            "Active order changed")
    require([n for n in data["nodes"] if n["id"] != ACTION]
            == [n for n in old[0]["nodes"] if n["id"] != ACTION], "Another active action changed")
    for document, previous in ((data, old[0]), (catalogue, old[1])):
        check = copy.deepcopy(document)
        check["nodes"] = previous["nodes"]
        require(check == previous, "Non-target document metadata changed")
        require([n for n in document["nodes"] if n["id"] != ACTION]
                == [n for n in previous["nodes"] if n["id"] != ACTION],
                "Another catalogue action changed")
    restored = copy.deepcopy(audit)
    restored["activeContracts"][ACTION] = old[2]["activeContracts"][ACTION]
    restored["statusCounts"] = old[2]["statusCounts"]
    for row in request["proof_sources"]:
        if row["path"] not in old[2]["sourceSha256"]:
            del restored["sourceSha256"][row["path"]]
    require(restored == old[2], "Unrelated audit history or fingerprints changed")
    require(builder.structure(data) == read_json(tree / "blueprint/frozen.json"),
            "The frozen mathematical structure changed")
    for name, value in zip(INPUTS, (data, catalogue, audit)):
        write_json(tree / name, value)
    provenance = {
        "schema": "continuation-level-class-closure-provenance-v1",
        "mode": mode, "published": False,
        "eligible_for_publication_review": mode == "assemble" and gate["accepted"],
        "request_sha256": request["_request_sha256"],
        "baseline_commit": request["source_commit"], "baseline_tree": request["source_tree"],
        "proof_acceptance": gate, "proof_stages": request["proof_stages"],
        "original_contract_review_blob": request.get("original_contract_review_blob"),
        "proof_sources": request["proof_sources"],
        "scope": "Only this original action; same levels, original tree payloads and complete end paths.",
    }
    write_json(tree / EVIDENCE_PATH, provenance)
    return data, {
        "mutated": True, "counts_before": counts(old[0]["nodes"]),
        "counts_after": counts(data["nodes"]), "new_node_sha256": review["nodeSha256"],
        "unchanged_other_actions": True, "unchanged_other_audit_history": True,
    }


def check_render(tree, candidate, before, geometry_before, builder, template):
    after = snapshot(tree)
    require(set(after) == set(before), "Builder created or removed an undeclared file")
    changed = sorted(p for p in after if after[p] != before[p])
    require(set(changed) <= set(OUTPUTS), "Builder changed an input: " + repr(changed))
    for name in FROZEN:
        require(after[name] == before[name], "Frozen geometry bytes changed")
    for name in ("blueprint/archived.html", "blueprint/bundled.html"):
        require(after[name] == before[name], "Preserved history output changed")
    view_checks = {}
    embedded_pages = {}
    for view, page_path, svg_path, audit_path, layout_path in VIEWS:
        require(geometry_signature(tree / svg_path) == geometry_before[svg_path],
                "Rendered geometry changed: " + view)
        svg = ET.parse(tree / svg_path).getroot()
        groups = {e.attrib["id"].removeprefix("node-"): e
                  for e in svg.iter("{" + SVG + "}g") if e.get("class") == "node"}
        live = {n["id"]: n for n in candidate["nodes"]}
        require(set(groups) == set(live), "Rendered node inventory changed: " + view)
        for key, node in live.items():
            group = groups[key]
            ready = node["status"] == "open" and all(live[k]["status"] == "proved" for k in node["needs"])
            require(group.get("data-inputs-formalized") == str(ready).lower(), "Wrong ready border")
            fill, stroke = builder.COLORS[node["status"]]
            for element in group.iter():
                if element.tag in {"{" + SVG + "}" + tag for tag in ("ellipse", "polygon", "path")}:
                    require(element.get("fill") == fill, "Wrong node fill")
                    require(element.get("stroke") == ("#263341" if ready else stroke), "Wrong node stroke")
                    require(element.get("stroke-width") == ("3" if ready else "2" if key == "target" else "1"),
                            "Wrong node border width")
        html = (tree / page_path).read_text(encoding="utf-8")
        svg_text = (tree / svg_path).read_text(encoding="utf-8")
        require(svg_text.strip() in html, "HTML does not contain its rendered SVG: " + view)
        require(builder.view_links(view) in html, "View selector differs: " + view)
        marker = "/*BLUEPRINT_DATA*/"
        lead = template.split(marker)[0].splitlines()[-1]
        require(lead and html.count(lead) == 1, "Cannot uniquely locate page data")
        offset = html.index(lead) + len(lead)
        embedded, _ = json.JSONDecoder().raw_decode(html[offset:])
        generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
        plain = [{k: v for k, v in n.items() if k not in generated} for n in embedded["nodes"]]
        require(plain == candidate["nodes"], "Embedded action payload differs")
        require(embedded["meta"]["source_digest"] == sha((tree / INPUTS[0]).read_bytes()),
                "Embedded source digest mismatch")
        require(counts(plain) == counts(candidate["nodes"]), "Legend/payload count mismatch")
        for state, amount in counts(plain).items():
            if amount:
                require(builder.STATUS_NAMES[state] + " (" + str(amount) + ")" in html,
                        "Missing status count in legend")
        layout = read_json(tree / audit_path)
        expected_files = {
            "milestones.json": sha((tree / INPUTS[0]).read_bytes()),
            Path(layout_path).name: after[layout_path]["sha256"],
            Path(svg_path).name: after[svg_path]["sha256"],
        }
        if view == "grouped":
            expected_files["layout_areas.json"] = after["blueprint/layout_areas.json"]["sha256"]
        require(layout["files"] == expected_files, "Layout audit file bindings differ: " + view)
        require(embedded["meta"].get("viewLayout") == after[layout_path]["sha256"][:16],
                "Embedded view layout mismatch: " + view)
        embedded_pages[view] = copy.deepcopy(embedded)
        del embedded_pages[view]["meta"]["viewLayout"]
        view_checks[view] = {
            "geometry_unchanged": True, "all_open_borders_checked": True,
            "embedded_payload_exact": True, "view_selector_exact": True,
            "layout_audit_bindings_exact": True,
        }
    require(embedded_pages["grouped"] == embedded_pages["tree"],
            "The two views do not carry the same mathematical payload")
    return {"changed_render_paths": changed, "geometry_unchanged": True,
            "frozen_bytes_unchanged": True, "all_open_borders_checked": True,
            "archive_and_bundled_identical": True, "embedded_payload_exact": True,
            "views": view_checks, "both_view_payloads_exact": True,
            "outputs": {p: after[p] for p in OUTPUTS}}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-root", type=Path, required=True)
    parser.add_argument("--input-binding", type=Path, required=True)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--mode", choices=("baseline", "rehearsal", "assemble"), required=True)
    parser.add_argument("--proof-candidates", type=Path)
    parser.add_argument("--acceptance-seal", type=Path)
    args = parser.parse_args()
    source, output = args.input_root.resolve(), args.output.resolve()
    require(source.is_dir(), "Missing source snapshot")
    require(not output.exists(), "Refusing to replace an output directory")
    require(not output.is_relative_to(source) and not source.is_relative_to(output),
            "Source and output directories overlap")
    raw_request = args.request.read_bytes()
    request = json.loads(raw_request)
    require(request["schema"] == "continuation-level-class-closure-request-v1", "Wrong request schema")
    require(request["action"] == ACTION, "Wrong action")
    require(request["repository"] == "gexahedron/unit-vector-flows-lean", "Wrong repository")
    request["_request_sha256"] = sha(raw_request)
    require(sha(args.input_binding.read_bytes()) == request["input_binding_sha256"],
            "Snapshot binding digest mismatch")
    gate = proof_gate(request, args.mode, args.acceptance_seal)
    binding = read_json(args.input_binding)
    output.mkdir(parents=True)
    tree = output / "tree"
    tree.mkdir()
    copy_bound_inputs(source, tree, binding, request)
    builder = load_builder(tree)
    template = (tree / "blueprint/template.html").read_text(encoding="utf-8")
    if args.mode != "baseline":
        verify_proof_sources(tree, request, args.mode,
                             args.proof_candidates.resolve() if args.proof_candidates else None)
    candidate, mutation = mutate_one_action(tree, request, args.mode, gate, builder)
    before = snapshot(tree)
    geometry_before = {svg_path: geometry_signature(tree / svg_path)
                       for _, _, svg_path, _, _ in VIEWS}
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    command = [sys.executable, "blueprint/build.py"]
    run = subprocess.run(command, cwd=tree, env=env, capture_output=True, text=True, timeout=120)
    (output / "build.stdout.txt").write_text(run.stdout, encoding="utf-8")
    (output / "build.stderr.txt").write_text(run.stderr, encoding="utf-8")
    require(run.returncode == 0, "Unchanged builder failed; complete stdout/stderr saved")
    result = check_render(tree, candidate, before, geometry_before, builder, template)
    report = {
        "schema": "continuation-level-class-local-closure-build-v1",
        "status": "PASS", "mode": args.mode, "published": False,
        "eligible_for_publication_review": args.mode == "assemble" and gate["accepted"],
        "action": ACTION, "source_commit": request["source_commit"],
        "source_tree": request["source_tree"], "request_sha256": request["_request_sha256"],
        "worker_sha256": sha(Path(__file__).read_bytes()),
        "input_binding_sha256": request["input_binding_sha256"],
        "build_command": command, "build_exit_code": run.returncode,
        "stdout_sha256": sha(run.stdout.encode()), "stderr_sha256": sha(run.stderr.encode()),
        "proof_gate": gate, "mutation": mutation, "render_checks": result,
        "source_checkout_changed": False, "git_refs_changed": False,
    }
    write_json(output / "report.json", report)
    print(json.dumps({"status": report["status"], "mode": args.mode,
                      "eligible_for_publication_review": report["eligible_for_publication_review"],
                      "report": str(output / "report.json"),
                      "counts": counts(candidate["nodes"]),
                      "changed_render_paths": result["changed_render_paths"]}))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(type(error).__name__ + ": " + str(error), file=sys.stderr)
        raise SystemExit(1)

