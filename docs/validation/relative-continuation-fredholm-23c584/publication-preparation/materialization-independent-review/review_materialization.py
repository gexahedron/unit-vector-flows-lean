#!/usr/bin/env python3
"""Read-only replay of the exact prepared Fredholm blueprint artifact.

Reuses the reviewed 520 native publisher's GET/JSON/path/hash primitives and
runs the independently pinned comparator over the artifact's six complete outputs.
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
BASE = "95449711ad52a8c5c64f0ab22c7f789d4c35f41e"
PROOF = "5c2b6c836dd548fc1d7125d48ca10e27bcd769c8"
TARGET = "continuation-analysis--parameter-fredholm"
PREFIX = "docs/validation/relative-continuation-fredholm-23c584/publication/"
RECEIPTS = ("materialization-plan.json", "blueprint-build.log", "blueprint-build-receipt.json",
    "comparison.log", "comparison-receipt.json", "complete-render-review.json",
    "materialization-receipt.json", "materialization-request.json",
    "materializer-driver.log", "preparation.json")
CONTROLS = {
    "tools/lean/relative_parameter_fredholm_compare_23c584.py": {
        "sha256": "ee682a4ee132e387309814535c5232321b5c7d57d3019b80625a1f7f15d406e2",
        "git_blob": "6646fa4726f79a7ea53319d60645ee83727ebbce"
    },
    "tools/lean/relative_parameter_fredholm_materialize_23c584.py": {
        "sha256": "ca2cbd5484f55b11caf5b03acdbea1627f0afcddc7b5e41dcfbaacff83286b1e",
        "git_blob": "4181d8953aa0ff4984373f4b4bced4396d41f736"
    },
    "tools/lean/relative_parameter_fredholm_prepare_publication_23c584.py": {
        "sha256": "0652721d7d19839e563089551636a2b83d2735da5bfc2e7de5e17f1280ea25f4",
        "git_blob": "3e94b3387a9af069870023f56213892a3f359e9d"
    },
    "tools/lean/relative_parameter_fredholm_publish_23c584.py": {
        "sha256": "97f1247dc5bd8b1927212957b1d975ba8b22fbfaa5e53b84d8b93c2a50914a23",
        "git_blob": "fd8438a1d5241f316e2c4415ac02b28a28823664"
    }
}
APPROVED = {"path": "docs/validation/relative-continuation-fredholm-23c584/publication-preparation/current-main-95449711/approved-target-delta.json",
    "sha256": "a36e5a26d615c3c575668e30ce8ea61498e07a5780c6859d14a798ddfd801211",
    "git_blob": "e74de3cc7bce0f9e8cf772f481d735d67ec1c637"}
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
    # Must precede credentials, GETs, directory creation and the six-output overlay.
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
         "Materialization request is not the exact reviewed six-output scope")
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
            need(len(names) == len(set(names)) == 17 and "publication-files.json" in names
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
                 and len(files) == 16 and set(names) == {"publication-files.json"} |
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
        raw_receipts = {name: bodies[PREFIX + name] for name in RECEIPTS}
        need(raw_receipts["materialization-request.json"] == original_request, "Embedded request differs from Git")
        receipts = {name: p.parse(raw) for name, raw in raw_receipts.items() if name.endswith(".json")}
        original_comparison = receipts["complete-render-review.json"]
        materialized = receipts["materialization-receipt.json"]
        prepared = receipts["preparation.json"]
        plan = receipts["materialization-plan.json"]
        compare_sha = sha(raw_receipts["complete-render-review.json"])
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
             "Materialization receipt does not bind all six complete files")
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
             and set(plan["planned_metadata_paths"]) == {"blueprint/milestones.json", "blueprint/atomic/catalogue.json",
                                                        "blueprint/evidence/complete-source-audit.json"},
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
             {"result": "accepted_target_only_metadata_and_complete_rendered_delta", "receipt_sha256": compare_sha}
             and p.parse(raw_receipts["materializer-driver.log"]) ==
             {"result": "materialized_and_compared", "files": 6,
              "receipt_sha256": sha(raw_receipts["materialization-receipt.json"])},
             "Complete original successful command output differs")
        # Only these six files are written, solely in the disposable exact seed checkout.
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
             "Replay changed the index, seed or any path beyond the six outputs")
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
            "all_17_archive_members_authenticated": True, "all_16_payload_files_read_completely": True,
            "complete_original_receipt_json": receipts, "complete_original_log_identities":
                {name: {"bytes": len(raw), "sha256": sha(raw)} for name, raw in raw_receipts.items() if name.endswith(".log")},
            "replayed_comparison": p.parse(replayed_raw), "replayed_comparison_sha256": sha(replayed_raw),
            "original_and_replayed_comparison_byte_identical": True,
            "complete_six_outputs_and_frozen_peer_preservation_checked": True,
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
