#!/usr/bin/env python3
"""Read-only replay of the exact prepared Fredholm blueprint artifact.

Reuses the reviewed native publisher's GET/JSON/path/hash primitives and
runs the independently pinned structural comparator over nine complete outputs.
The disabled request is checked before API access, output or checkout writes.
No builder, Lean, Git index, commit, ref update or publication is performed.
"""
from __future__ import annotations
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile
import zipfile

sys.dont_write_bytecode = True
REPO = "gexahedron/unit-vector-flows-lean"
REPO_ID = 1477884363
BASE = "1c1f46e94649df35e9b462dad988173527a1a065"
PROOF = "5c2b6c836dd548fc1d7125d48ca10e27bcd769c8"
TARGET = "continuation-analysis--parameter-fredholm"
PREFIX = "docs/validation/relative-continuation-fredholm-23c584/publication/"
RECEIPTS = ("materialization-plan.json", "blueprint-build.log", "blueprint-build-receipt.json",
    "comparison.log", "comparison-receipt.json", "complete-render-review.json",
    "materialization-receipt.json", "materialization-request.json",
    "materializer-driver.log", "preparation.json")
CONTROLS = {
    "tools/lean/relative_parameter_fredholm_compare_23c584.py": {
        "sha256": "9cf4572c3d11d83c81ed55ecab439b22acb8b50d7e8b3f8fc69c37f1452496ec",
        "git_blob": "09398638d3f087afb3acb328592fc4eb3e289667"
    },
    "tools/lean/relative_parameter_fredholm_materialize_23c584.py": {
        "sha256": "12c62754ece86166c1b5e2965c6b54bc5f8b42ad2a2904d4b1d903133bcec06c",
        "git_blob": "60450d5294ad70139212ec31dd0fcff6ba6a598e"
    },
    "tools/lean/relative_parameter_fredholm_prepare_publication_23c584.py": {
        "sha256": "60b88fb4508e959b8543dfb3f00350afb9eaa556e71bcd7c03c51b3c41313ef5",
        "git_blob": "a00d5812547e8ed2ec9bf4a5bdc18ce1bd36b46a"
    },
    "tools/lean/relative_parameter_fredholm_publish_23c584.py": {
        "sha256": "c1aaf0a47ad3d3dfe4b29d8b118e1bde1e44cb91966a40d4b7dcbd5b4724c4fb",
        "git_blob": "46119df002c0534ada236abc142638e37ac81361"
    },
    "tools/lean/test_relative_parameter_fredholm_blueprint_23c584.py": {
        "sha256": "74de76285874c1be20341f938bdf1e49c5d348bee82b729687d384601538dd43",
        "git_blob": "e275661f6aedd737f82b97e5c0c69d48928ee009"
    },
    "blueprint/geometry.py": {
        "sha256": "2a77cb11dd89a1b0dcd90537dce3511cc3715ea6bc9a2875d089c5e9497e7a07",
        "git_blob": "1743da59c3ee8d1f7cca0f34c6d18810771dc53c"
    },
    "blueprint/route_layout.py": {
        "sha256": "5fa4d15884fdece6391d612722eb811b7e82ba15d895223d3f73d0bb5f78d168",
        "git_blob": "b3997e36a3c4e10656ed6f58953592c6f0edb2f8"
    },
    "blueprint/arrow_geometry.py": {
        "sha256": "41a575f34788e3632cea2df357d525488fe03ea6ae1f68947425f2c94ac078b1",
        "git_blob": "b195dac5188f8280a65e1e2632eabb3cb2f88904"
    },
    "blueprint/build.py": {
        "sha256": "1c63b6186cec1839127b77a60b1dcc733f2db9164975c8f35efab80e139e5c22",
        "git_blob": "1bc256b7d383668c855748a0b674c34716f8972c"
    }
}
APPROVED = {
    "path": "docs/validation/relative-continuation-fredholm-23c584/publication-preparation/local-section-dependency-factorization-5c2b6c83/approved-five-record-delta.json",
    "sha256": "9e1ac72c77ed99214d5b3d142330f573d6976c4e2bc438861277688c126d6839",
    "git_blob": "4b3985eb6bc4acded767a0d4a4889a094dd877ec"
}
EXPECTED_CORE = frozenset([
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/dependency_graph.svg",
    "blueprint/index.html",
    "blueprint/layout-audit.json",
    "blueprint/frozen.json",
    "blueprint/frozen_layout.json",
    "blueprint/frozen.lock.json"
])
REVISED_FROZEN = frozenset([
    "blueprint/frozen.json",
    "blueprint/frozen_layout.json",
    "blueprint/frozen.lock.json"
])
COMPARISON_SCHEMA = "relative-parameter-fredholm-render-review-23c584/v2"
COMPARISON_RESULT = "accepted_exact_local_section_dependency_revision_and_complete_rendered_delta"
EXPECTED_CATALOGUE = {
    "path": "blueprint/atomic/catalogue.json",
    "bytes": 3374436,
    "sha256": "24c3fcb679741666a87ab389eb97e3b75f247248182d919e0157952f03c1b04a",
    "git_blob": "3b43676331b0bacbe02f293cfe468d64b607f31e"
}
EXPECTED_REVISED_RECORDS = [
    "continuation-analysis--parameter-fredholm",
    "continuation-analysis--parameter-sections",
    "continuation-homotopies--bubble-negative-index",
    "continuation-homotopies--parameter-bubble-extraction",
    "continuation-homotopies--parameter-ordered-levels"
]
EXPECTED_ADDED_ARROWS = [
    [
        "continuation-analysis--parameter-data",
        "continuation-analysis--parameter-fredholm"
    ],
    [
        "continuation-analysis--parameter-fredholm",
        "continuation-analysis--parameter-sections"
    ],
    [
        "continuation-analysis--parameter-sections",
        "continuation-homotopies--parameter-ordered-levels"
    ],
    [
        "continuation-analysis--parameter-sections",
        "continuation-homotopies--parameter-bubble-extraction"
    ],
    [
        "continuation-analysis--parameter-sections",
        "continuation-homotopies--bubble-negative-index"
    ]
]
EXPECTED_REMOVED_ARROWS = [
    [
        "continuation-analysis--parameter-sections",
        "continuation-analysis--parameter-fredholm"
    ]
]
EXPECTED_Y_REVISION = {
    "continuation-analysis--parameter-fredholm": [
        "-3418.19",
        "-3526.44"
    ],
    "continuation-analysis--parameter-sections": [
        "-3526.44",
        "-3418.19"
    ]
}
EXPECTED_MUTABLE_ARROWS = [
    "continuation-analysis--parameter-data->continuation-analysis--parameter-fredholm",
    "continuation-analysis--parameter-data->continuation-analysis--parameter-sections",
    "continuation-analysis--parameter-fredholm->continuation-analysis--parameter-sections",
    "continuation-analysis--parameter-fredholm->continuation-homotopies--bubble-negative-index",
    "continuation-analysis--parameter-fredholm->continuation-homotopies--parameter-bubble-extraction",
    "continuation-analysis--parameter-fredholm->continuation-homotopies--parameter-ordered-levels",
    "continuation-analysis--parameter-sections->continuation-homotopies--bubble-negative-index",
    "continuation-analysis--parameter-sections->continuation-homotopies--composition-coordinates",
    "continuation-analysis--parameter-sections->continuation-homotopies--end-breaking-coordinates",
    "continuation-analysis--parameter-sections->continuation-homotopies--parameter-bubble-extraction",
    "continuation-analysis--parameter-sections->continuation-homotopies--parameter-ordered-levels",
    "continuation-analysis--parameter-sections->continuation-homotopies--parameter-unbroken-convergence"
]
MAX_METADATA = 2 * 1024**2
MAX_EXPORT = 4 * 1024**2

def need(ok, message):
    if not ok:
        raise ValueError(message)

def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(raw):
    return json.loads(raw, object_pairs_hook=unique)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def oid(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def bounded(path, cap=MAX_METADATA):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= cap,
         "Missing, linked or oversized control file")
    return path.read_bytes()

def exact_git_file(p, row):
    p.relative(row["path"])
    need(re.fullmatch(r"[0-9a-f]{40}", row["commit"] or ""), "Unbound Git input")
    response = p.api(f"repos/{REPO}/contents/{row['path']}?ref={row['commit']}")
    need(response["type"] == "file" and response["encoding"] == "base64",
         "Pinned input is not a regular Git file")
    raw = base64.b64decode(response["content"].replace("\n", ""), validate=True)
    need(len(raw) == row["bytes"] and sha(raw) == row["sha256"]
         and oid(raw) == row["git_blob"] == response["sha"], "Pinned Git input differs")
    return raw

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--seed", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    request_path = args.request.resolve()
    request_raw = bounded(request_path)
    need(re.fullmatch(r"[0-9a-f]{64}", args.request_sha256)
         and sha(request_raw) == args.request_sha256, "Review request is not independently pinned")
    request = parse(request_raw)
    # Must precede credentials, GETs, directory creation and the nine-output overlay.
    need(request.get("enabled") is True, "Materialization review request is disabled")
    need(request["schema"] == "relative-fredholm-materialization-review-23c584/v1"
         and request["repository"] == {"full_name": REPO, "id": REPO_ID}
         and request["action"] == TARGET and request["publication_base_commit"] == BASE
         and request["proof_source_commit"] == PROOF, "Wrong fixed review scope")
    source = bounded(Path(__file__).resolve())
    need(request["review_controller"] == {"sha256": sha(source), "git_blob": oid(source)},
         "Review controller differs from its independently reviewed bytes")
    seed, output = args.seed.resolve(), args.output.resolve()
    head = request["publication_seed_commit"]
    need(re.fullmatch(r"[0-9a-f]{40}", head or "") and not output.exists()
         and not output.is_relative_to(seed) and not seed.is_relative_to(output),
         "Unbound seed or nonisolated output")
    os.environ["GIT_OPTIONAL_LOCKS"] = "0"
    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
    os.environ["GIT_NO_LAZY_FETCH"] = "1"
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    os.environ.pop("PYTHONPATH", None)
    for name, pin in CONTROLS.items():
        raw = bounded(seed / name)
        need(sha(raw) == pin["sha256"] and oid(raw) == pin["git_blob"], "Changed reviewed controller: " + name)
    publisher_path = seed / "tools/lean/relative_parameter_fredholm_publish_23c584.py"
    spec = importlib.util.spec_from_file_location("reviewed_blueprint_transport", publisher_path)
    need(spec is not None and spec.loader is not None, "Cannot load reviewed transport primitives")
    p = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(p)  # Import only; the native publisher main is never called.
    need(p.CORE == EXPECTED_CORE and len(p.CORE) == 9, "Reviewed native publication scope differs")
    need(p.git(seed, "rev-parse", "HEAD").decode().strip() == head
         and p.git(seed, "rev-parse", "--show-toplevel").decode().strip() == str(seed)
         and not p.git(seed, "status", "--porcelain", "-z", "--untracked-files=all"),
         "Review requires the exact clean isolated seed")
    p.git(seed, "merge-base", "--is-ancestor", BASE, head)
    p.git(seed, "merge-base", "--is-ancestor", PROOF, head)
    seed_tree = p.git(seed, "rev-parse", "HEAD^{tree}").decode().strip()
    provider = request["prepared_artifact"]
    for field in ("run_id", "attempt", "job_id", "workflow_id", "artifact_id", "bytes"):
        need(type(provider.get(field)) is int and provider[field] > 0, "Unbound prepared provider: " + field)
    need(provider["bytes"] <= p.MAX_PAYLOAD
         and re.fullmatch(r"[0-9a-f]{64}", provider["sha256"] or "")
         and re.fullmatch(r"[0-9a-f]{40}", provider["head_commit"] or "")
         and re.fullmatch(r"[0-9a-f]{64}", request["manifest_sha256"] or ""),
         "Malformed prepared archive/manifest pin")
    need(provider["event"] == "push" and isinstance(provider["head_branch"], str)
         and provider["head_branch"] and isinstance(provider["name"], str) and provider["name"],
         "Unbound producer event or names")
    p.relative(provider["workflow_path"])
    need(provider["workflow_path"].startswith(".github/workflows/"), "Not a workflow source path")
    run = p.api(f"repos/{REPO}/actions/runs/{provider['run_id']}/attempts/{provider['attempt']}")
    need(run["repository"]["id"] == run["head_repository"]["id"] == REPO_ID
         and run["id"] == provider["run_id"] and run["run_attempt"] == provider["attempt"]
         and run["head_sha"] == provider["head_commit"] and run["workflow_id"] == provider["workflow_id"]
         and run["path"] == provider["workflow_path"] and run["head_branch"] == provider["head_branch"]
         and run["event"] == provider["event"] and run["status"] == "completed"
         and run["conclusion"] == "success", "Prepared producer failed or differs")
    jobs = p.api(f"repos/{REPO}/actions/runs/{provider['run_id']}/attempts/{provider['attempt']}/jobs?per_page=100")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1, "Unexpected producer job inventory")
    job = jobs["jobs"][0]
    need(job["id"] == provider["job_id"] and job["run_id"] == provider["run_id"]
         and job["name"] == provider["job_name"] and job["status"] == "completed"
         and job["conclusion"] == "success", "Prepared job failed or differs")
    steps = {step["name"]: step for step in job["steps"]}
    expected_steps = provider["successful_steps"]
    need(len(steps) == len(job["steps"]) and isinstance(expected_steps, list) and expected_steps
         and len(expected_steps) == len(set(expected_steps))
         and all(name in steps and steps[name]["status"] == "completed"
                 and steps[name]["conclusion"] == "success" for name in expected_steps),
         "A reviewed preparation step is absent or failed")
    artifact = p.api(f"repos/{REPO}/actions/artifacts/{provider['artifact_id']}")
    need(artifact["id"] == provider["artifact_id"] and artifact["name"] == provider["name"]
         and artifact["size_in_bytes"] == provider["bytes"]
         and artifact["digest"] == "sha256:" + provider["sha256"] and not artifact["expired"]
         and artifact["workflow_run"]["id"] == provider["run_id"]
         and artifact["workflow_run"]["head_sha"] == provider["head_commit"], "Artifact metadata differs")
    workflow_raw = exact_git_file(p, {"commit": provider["head_commit"], "path": provider["workflow_path"],
        "bytes": provider["workflow_bytes"], "sha256": provider["workflow_sha256"],
        "git_blob": provider["workflow_git_blob"]})
    original_request = exact_git_file(p, request["materialization_request"])
    materialization_request = p.parse(original_request)
    need(materialization_request["enabled"] is True
         and materialization_request["publication_base_commit"] == BASE
         and materialization_request["expected_publication_branch_head"] == head
         and materialization_request["accepted"]["proof_source_commit"] == PROOF
         and materialization_request["metadata"]["approved_document_count_spans"] == []
         and materialization_request["metadata"]["approved_target_delta"] ==
             {key: APPROVED[key] for key in ("path", "sha256")},
         "Materialization request is not the exact reviewed nine-output structural scope")
    approved_raw = p.regular(seed / APPROVED["path"])
    need(sha(approved_raw) == APPROVED["sha256"] and oid(approved_raw) == APPROVED["git_blob"],
         "Approved target delta differs from the accepted immutable body")
    expected_refs = {"refs/heads/main": BASE, "refs/heads/" + p.PUBLICATION_BRANCH: head}
    need(p.refs(seed) == expected_refs, "Main or publication seed changed before review")
    before_entries = p.entries(seed, "HEAD", p.CORE | {PREFIX + name for name in RECEIPTS})
    with tempfile.TemporaryDirectory(prefix="fredholm-artifact-review-") as temporary:
        temporary = Path(temporary)
        outer = temporary / "prepared.zip"
        with outer.open("xb") as stream:
            download = subprocess.run(["gh", "api", "--method", "GET",
                f"repos/{REPO}/actions/artifacts/{provider['artifact_id']}/zip"],
                stdout=stream, stderr=subprocess.PIPE, timeout=300)
        need(download.returncode == 0 and outer.stat().st_size == provider["bytes"], "Bounded artifact download failed")
        with outer.open("rb") as stream:
            need(hashlib.file_digest(stream, "sha256").hexdigest() == provider["sha256"], "Artifact ZIP hash differs")
        with zipfile.ZipFile(outer) as archive:
            infos = archive.infolist()
            names = [entry.filename for entry in infos]
            need(len(names) == len(set(names)) == 20 and "publication-files.json" in names
                 and all(entry.filename == entry.orig_filename and "\0" not in entry.filename
                         and not entry.is_dir() and not stat.S_ISLNK(entry.external_attr >> 16)
                         and not entry.flag_bits & 1 and entry.file_size <= p.MAX_MEMBER for entry in infos)
                 and sum(entry.file_size for entry in infos) <= p.MAX_PAYLOAD, "Unsafe or oversized prepared ZIP")
            manifest_raw = archive.read("publication-files.json")
            need(len(manifest_raw) <= MAX_METADATA and sha(manifest_raw) == request["manifest_sha256"],
                 "Complete prepared manifest differs")
            manifest = p.parse(manifest_raw)
            need(manifest["schema"] == "relative-fredholm-prepared-publication-23c584/v1"
                 and manifest["action"] == TARGET and manifest["publication_base_commit"] == BASE
                 and manifest["publication_seed_commit"] == head
                 and manifest["materialization_request_sha256"] == sha(original_request), "Manifest scope differs")
            files = manifest["files"]
            need(set(files) == p.CORE | {PREFIX + name for name in RECEIPTS}
                 and len(files) == 19 and set(names) == {"publication-files.json"} |
                 {row["archive_member"] for row in files.values()}, "Incomplete or extra prepared payload")
            bodies = {}
            for name, row in files.items():
                p.relative(name)
                need(row["archive_member"] == "files/" + name and row["mode"] == "100644"
                     and row["status"] == ("M" if name in p.CORE else "A")
                     and type(row["bytes"]) is int and 0 <= row["bytes"] <= p.MAX_MEMBER,
                     "Wrong payload destination, mode, operation or size")
                if name in p.CORE:
                    need(before_entries.get(name) == ("100644", "blob", row["before_git_blob"])
                         and row["before_git_blob"] != row["git_blob"], "CORE preimage differs")
                else:
                    need(name not in before_entries and row["before_git_blob"] is None, "Receipt already exists in seed")
                need(archive.getinfo(row["archive_member"]).file_size == row["bytes"], "ZIP member size differs")
                raw = archive.read(row["archive_member"])  # Reads the full member and verifies its CRC.
                need(len(raw) == row["bytes"] and sha(raw) == row["sha256"] and oid(raw) == row["git_blob"],
                     "Complete prepared bytes differ: " + name)
                bodies[name] = raw
            need(type(manifest["payload_bytes"]) is int
                 and manifest["payload_bytes"] == sum(len(raw) for raw in bodies.values()), "Payload total differs")
        catalogue_raw = bodies[EXPECTED_CATALOGUE["path"]]
        need(len(catalogue_raw) == EXPECTED_CATALOGUE["bytes"]
             and sha(catalogue_raw) == EXPECTED_CATALOGUE["sha256"]
             and oid(catalogue_raw) == EXPECTED_CATALOGUE["git_blob"],
             "Complete catalogue differs from independent exact reconstruction")
        raw_receipts = {name: bodies[PREFIX + name] for name in RECEIPTS}
        need(raw_receipts["materialization-request.json"] == original_request, "Embedded request differs from Git")
        receipts = {name: p.parse(raw) for name, raw in raw_receipts.items() if name.endswith(".json")}
        original_comparison = receipts["complete-render-review.json"]
        materialized = receipts["materialization-receipt.json"]
        prepared = receipts["preparation.json"]
        plan = receipts["materialization-plan.json"]
        compare_sha = sha(raw_receipts["complete-render-review.json"])
        need(original_comparison["schema"] == COMPARISON_SCHEMA
             and original_comparison["result"] == COMPARISON_RESULT
             and original_comparison["baseline_commit"] == BASE
             and original_comparison["checkout_commit"] == head
             and original_comparison["proof_commit"] == PROOF
             and original_comparison["request_sha256"] == sha(original_request)
             and original_comparison["comparison_source_sha256"] ==
                 CONTROLS["tools/lean/relative_parameter_fredholm_compare_23c584.py"]["sha256"]
             and original_comparison["nodes"] == 670 and original_comparison["arrows"] == 1624
             and original_comparison["status_counts_before"] == {"proved": 607, "open": 62, "conditional": 1}
             and original_comparison["status_counts_after"] == {"proved": 608, "open": 61, "conditional": 1}
             and original_comparison["exact_revised_records"] == EXPECTED_REVISED_RECORDS
             and original_comparison["added_arrows"] == EXPECTED_ADDED_ARROWS
             and original_comparison["removed_arrows"] == EXPECTED_REMOVED_ARROWS
             and original_comparison["exact_node_y_revision"] == EXPECTED_Y_REVISION
             and original_comparison["mutable_incident_arrows"] == EXPECTED_MUTABLE_ARROWS
             and original_comparison["owned_root_count"] == 43,
             "Original structural comparison scope differs")
        for field in ("complete_html_compared", "complete_svg_compared",
                      "all_statements_hypotheses_titles_and_peer_statuses_preserved",
                      "all_prior_ancestors_preserved_except_target",
                      "other_node_panel_area_and_nonincident_arrow_subtrees_preserved",
                      "complete_native_geometry_audit_recomputed"):
            need(original_comparison[field] is True, "Incomplete structural or geometry review: " + field)
        for field in ("mathematical_acceptance_granted", "lean_or_builder_execution",
                      "repository_mutation", "network_or_publication"):
            need(original_comparison[field] is False, "Unexpected comparator effect: " + field)
        need(original_comparison["revised_frozen_files"] ==
                 {name: sha(bodies[name]) for name in sorted(REVISED_FROZEN)}
             and original_comparison["candidate_page_sha256"] == sha(bodies["blueprint/index.html"])
             and original_comparison["candidate_svg_sha256"] == sha(bodies["blueprint/dependency_graph.svg"])
             and original_comparison["candidate_layout_audit_sha256"] == sha(bodies["blueprint/layout-audit.json"]),
             "Complete structural/rendered output hashes differ")
        source_audit = p.parse(bodies["blueprint/evidence/complete-source-audit.json"])
        frozen_lock = p.parse(bodies["blueprint/frozen.lock.json"])
        need(source_audit["activeNodeCount"] == 670 and source_audit["activeEdgeCount"] == 1624
             and source_audit["statusCounts"] == {"proved": 608, "open": 61, "conditional": 1}
             and original_comparison["source_fingerprints_checked"] == len(source_audit["sourceSha256"])
             and frozen_lock["nodes"] == 670 and frozen_lock["edges"] == 1624
             and frozen_lock["files"] ==
                 {"frozen.json": sha(bodies["blueprint/frozen.json"]),
                  "frozen_layout.json": sha(bodies["blueprint/frozen_layout.json"]),
                  "layout_areas.json": sha(p.regular(seed / "blueprint/layout_areas.json"))},
             "Derived source-audit or frozen-lock structural metadata is stale")
        need(manifest["complete_render_review_sha256"] == compare_sha
             and materialized["schema"] == "relative-parameter-fredholm-materialization-result-23c584/v1"
             and materialized["result"] == "passed" and materialized["seed_head"] == head
             and materialized["baseline"] == BASE and materialized["request_sha256"] == sha(original_request)
             and materialized["comparison_receipt_sha256"] == compare_sha
             and materialized["files"] == {name: {key: files[name][key] for key in ("sha256", "git_blob", "bytes")}
                                          for name in p.CORE}
             and materialized["mathematical_acceptance_granted"] is False
             and materialized["lean_execution"] is False
             and materialized["git_index_commit_ref_or_push_mutation"] is False,
             "Materialization receipt does not bind all nine complete files")
        for key, receipt_name, log_name in (
            ("builder", "blueprint-build-receipt.json", "blueprint-build.log"),
            ("comparison", "comparison-receipt.json", "comparison.log")):
            receipt = receipts[receipt_name]
            need(materialized[key] == receipt and receipt["exit_code"] == 0
                 and receipt["log_bytes"] == len(raw_receipts[log_name])
                 and receipt["log_sha256"] == sha(raw_receipts[log_name]), "Original command/log receipt differs")
        metadata = materialization_request["metadata"]
        need(plan["seed_head"] == head and plan["baseline"] == BASE
             and plan["request_sha256"] == sha(original_request)
             and plan["materializer_sha256"] == CONTROLS["tools/lean/relative_parameter_fredholm_materialize_23c584.py"]["sha256"]
             and plan["comparator_sha256"] == CONTROLS["tools/lean/relative_parameter_fredholm_compare_23c584.py"]["sha256"]
             and plan["originals"] == dict(metadata["metadata_preimage_sha256"], **metadata["frozen_preimage_sha256"])
             and plan["schema"] == "relative-parameter-fredholm-materialization-plan-23c584/v1"
             and plan["mathematical_acceptance_granted"] is False
             and plan["remote_publication"] is False
             and len(plan["planned_metadata_paths"]) == 6
             and set(plan["planned_metadata_paths"]) ==
                 {"blueprint/milestones.json", "blueprint/atomic/catalogue.json",
                  "blueprint/evidence/complete-source-audit.json"} | REVISED_FROZEN,
             "Original materialization plan differs")
        need(prepared["schema"] == "relative-fredholm-publication-preparation-23c584/v1"
             and prepared["publication_base_commit"] == BASE and prepared["publication_seed_commit"] == head
             and prepared["materialization_request_sha256"] == sha(original_request)
             and prepared["preparation_controller_sha256"] == CONTROLS["tools/lean/relative_parameter_fredholm_prepare_publication_23c584.py"]["sha256"]
             and prepared["materializer_sha256"] == plan["materializer_sha256"]
             and prepared["complete_render_review_sha256"] == compare_sha
             and prepared["materialization_receipt_sha256"] == sha(raw_receipts["materialization-receipt.json"])
             and prepared["mathematical_acceptance_granted"] is False
             and prepared["git_index_commit_ref_or_push_mutation"] is False
             and prepared["actual_generated_utc"] == materialized["actual_generated_utc"] ==
                 original_comparison["actual_generated_utc"], "Original preparation receipt differs")
        need(p.parse(raw_receipts["comparison.log"]) ==
             {"result": COMPARISON_RESULT, "receipt_sha256": compare_sha}
             and p.parse(raw_receipts["materializer-driver.log"]) ==
             {"result": "materialized_and_compared", "files": 9,
              "receipt_sha256": sha(raw_receipts["materialization-receipt.json"])},
             "Complete original successful command output differs")
        # Only these nine files are written, solely in the disposable exact seed checkout.
        for name in sorted(p.CORE):
            destination = seed / name
            need(destination.resolve().is_relative_to(seed) and not destination.is_symlink(),
                 "CORE output path escapes the seed")
            need(p.regular(destination) == p.git(seed, "show", head + ":" + name), "Seed preimage changed")
            destination.write_bytes(bodies[name])
        materialization_request_path = temporary / "materialization-request.json"
        materialization_request_path.write_bytes(original_request)
        comparison_path = temporary / "replayed-complete-render-review.json"
        comparator_path = seed / "tools/lean/relative_parameter_fredholm_compare_23c584.py"
        command = [sys.executable, "-B", str(comparator_path), "--repository", str(seed),
                   "--request", str(materialization_request_path), "--request-sha256", sha(original_request),
                   "--output", str(comparison_path)]
        replay = subprocess.run(command, cwd=seed, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
        need(replay.returncode == 0 and len(replay.stdout) <= MAX_METADATA, "Unchanged complete comparator failed")
        replayed_raw = bounded(comparison_path)
        need(replayed_raw == raw_receipts["complete-render-review.json"],
             "Independent complete comparison differs from the materializer receipt")
        changed = set(p.git(seed, "diff", "HEAD", "--no-ext-diff", "--name-only", "-z").decode().split("\0")) - {""}
        need(changed == p.CORE and not p.git(seed, "diff", "--cached", "--no-ext-diff", "--name-only", "-z")
             and not p.git(seed, "ls-files", "--others", "--exclude-standard", "-z")
             and p.git(seed, "rev-parse", "HEAD").decode().strip() == head
             and p.git(seed, "rev-parse", "HEAD^{tree}").decode().strip() == seed_tree,
             "Replay changed the index, seed or any path beyond the nine outputs")
        for name, pin in CONTROLS.items():
            need(sha(bounded(seed / name)) == pin["sha256"], "Controller changed during review")
        need(sha(bounded(request_path)) == args.request_sha256
             and sha(bounded(Path(__file__).resolve())) == request["review_controller"]["sha256"],
             "Review inputs changed")
        for name in p.CORE:
            need(p.regular(seed / name) == bodies[name], "Compared generated output changed")
        need(p.refs(seed) == expected_refs, "Main or publication seed changed during review")
        result = {"schema": "relative-fredholm-complete-materialization-replay-23c584/v1",
            "result": "complete_artifact_and_unchanged_comparator_passed; independent_acceptance_pending",
            "publication_base_commit": BASE, "publication_seed_commit": head, "proof_source_commit": PROOF,
            "seed_tree": seed_tree, "main_and_publication_refs": expected_refs,
            "review_request_sha256": args.request_sha256,
            "review_controller_sha256": sha(source), "prepared_provider": provider,
            "artifact_id": provider["artifact_id"], "artifact_sha256": provider["sha256"],
            "manifest_sha256": sha(manifest_raw), "files": files, "payload_bytes": manifest["payload_bytes"],
            "all_20_archive_members_authenticated": True, "all_19_payload_files_read_completely": True,
            "complete_original_receipt_json": receipts, "complete_original_log_identities":
                {name: {"bytes": len(raw), "sha256": sha(raw)} for name, raw in raw_receipts.items() if name.endswith(".log")},
            "replayed_comparison": p.parse(replayed_raw), "replayed_comparison_sha256": sha(replayed_raw),
            "original_and_replayed_comparison_byte_identical": True,
            "complete_nine_outputs_and_exact_structural_geometry_preservation_checked": True,
             "strict_structural_receipt_fields_checked": True,
             "independently_reconstructed_catalogue": EXPECTED_CATALOGUE,
            "lean_or_builder_execution": False, "git_index_commit_ref_or_push_mutation": False,
            "new_mathematical_acceptance_granted": False}
        retained = {"artifact-review.json": encoded(result), "publication-files.json": manifest_raw,
            "complete-render-review.json": replayed_raw, "provider.json": encoded({"run": run, "job": job, "artifact": artifact}),
            "review-request.json": request_raw, "comparison-replay.log": replay.stdout}
        need(all(len(raw) <= MAX_METADATA for raw in retained.values()), "A complete review receipt exceeds its bound")
        inventory = {name: {"bytes": len(raw), "sha256": sha(raw)} for name, raw in retained.items()}
        frames = ["FREDHOLM_MATERIALIZATION_REVIEW_BEGIN " + json.dumps({"files": inventory}, sort_keys=True)]
        for name, raw in retained.items():
            for offset in range(0, len(raw), 8192):
                chunk = raw[offset:offset + 8192]
                frames.append("FREDHOLM_MATERIALIZATION_REVIEW_CHUNK " + json.dumps(
                    {"path": name, "offset": offset, "bytes": len(chunk), "sha256": sha(chunk),
                     "base64": base64.b64encode(chunk).decode()}, sort_keys=True))
        frames.append("FREDHOLM_MATERIALIZATION_REVIEW_END " + json.dumps({"files": inventory, "complete": True}, sort_keys=True))
        framed = "\n".join(frames) + "\n"
        need(len(framed.encode()) <= MAX_EXPORT, "Complete review export exceeds its existing 4 MiB transport bound")
        output.mkdir(parents=True)
        for name, raw in retained.items():
            with (output / name).open("xb") as stream:
                stream.write(raw)
        with (output / "review-files.json").open("xb") as stream:
            stream.write(encoded(inventory))
        print(framed, end="")

if __name__ == "__main__":
    main()
