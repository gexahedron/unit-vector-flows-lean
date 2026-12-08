#!/usr/bin/env python3
"""Local independent receiver of the bounded, pinned hosted checkpoint export.

Checks actual ZIP/member bytes and raw owned receipts/outputs/audit/Consumer.
The original multi-GB checkpoint body was verified in the separately pinned
hosted helper; this receiver states that boundary explicitly.
"""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import stat
import subprocess
import sys
from types import SimpleNamespace
import zipfile


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def parse(raw):
    def pairs(xs):
        out = {}
        for key, value in xs:
            need(key not in out, "Duplicate JSON key")
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=pairs)


def read(path):
    return parse(Path(path).read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("zip", "artifact", "pin", "producer", "verifier", "recipe", "repo",
                 "common-run", "common-job", "common-log", "common-artifact", "helper-run", "helper-job", "helper-log",
                 "output", "extract-dir"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--helper-source-commit", required=True)
    args = parser.parse_args()
    pin, producer = read(args.pin), read(args.producer)
    original_artifact = read(args.common_artifact)
    need(original_artifact["id"] == producer["artifact_id"] and not original_artifact["expired"] and
         original_artifact["workflow_run"]["id"] == producer["run_id"] and
         original_artifact["name"] == f"lean-checkpoint-{producer['attempt']}" and
         original_artifact["size_in_bytes"] == producer["artifact_bytes"] and
         original_artifact["digest"] == "sha256:" + producer["artifact_sha256"],
         "Original artifact pins differ from independently fetched API metadata")
    need(read(args.common_job)["run_attempt"] == producer["attempt"], "Wrong common job attempt")
    need(sha(args.verifier.read_bytes()) == pin["checker_sha256"], "Independent verifier changed after source pin")
    spec = importlib.util.spec_from_file_location("reviewed_common_ci", args.verifier)
    common = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(common)
    artifact, helper_run, helper_job = read(args.artifact), read(args.helper_run), read(args.helper_job)
    need(helper_run["status"] == "completed" and helper_run["conclusion"] == "success" and
         helper_run["head_sha"] == args.helper_source_commit and
         helper_run["path"] == ".github/workflows/disc-trace-evidence-23e8.yml" and
         helper_run["head_repository"]["full_name"] == pin["repository"], "Wrong/unsuccessful pinned helper run")
    need(helper_job["status"] == "completed" and helper_job["conclusion"] == "success" and
         helper_job["run_id"] == helper_run["id"] and
         helper_job["run_attempt"] == helper_run["run_attempt"], "Wrong/unsuccessful helper job")
    need(artifact["workflow_run"]["id"] == helper_run["id"] and not artifact["expired"] and
         artifact["name"] == f"disc-trace-owned-evidence-{helper_run['id']}-{helper_run['run_attempt']}" and
         artifact["size_in_bytes"] < 512 * 1024**2, "Wrong bounded export artifact")
    zip_hash = hashlib.sha256()
    with args.zip.open("rb") as stream:
        while block := stream.read(1024**2):
            zip_hash.update(block)
    need(args.zip.stat().st_size == artifact["size_in_bytes"] and
         "sha256:" + zip_hash.hexdigest() == artifact["digest"], "Actual bounded ZIP differs from official artifact metadata")
    kept, size = {}, 0
    with zipfile.ZipFile(args.zip) as zipped:
        for info in zipped.infolist():
            if info.is_dir():
                common.safe(info.filename.rstrip("/"))
                continue
            name = common.safe(info.filename)
            need(name not in kept and not stat.S_ISLNK(info.external_attr >> 16), "Duplicate/symlink export member")
            size += info.file_size
            need(size <= 256 * 1024**2 + 8 * 1024**2, "Bounded export is too large")
            raw = zipped.read(info)  # ZipFile also validates each member CRC.
            need(len(raw) == info.file_size, "Truncated export member")
            kept[name] = raw
    transport = parse(kept["transport.json"])
    need(transport["schema"] == "disc-trace-checkpoint-transport-23e8/v1" and
         transport["decision"] == "FULL_CHECKPOINT_VERIFIED_BOUNDED_OWNED_EXPORT", "Wrong transport report")
    need(transport["producer"] == producer and parse(kept["producer-pins.json"]) == producer and
         kept["review-pin.json"] == args.pin.read_bytes(), "Transport source/producer pins differ from independent pins")
    expected = transport["retained_files"]
    need(set(kept) == set(expected) | {"transport.json"}, "Missing/extra exported files")
    for name, row in expected.items():
        need({"bytes": len(kept[name]), "sha256": sha(kept[name])} == row, "Actual exported bytes differ: " + name)
    need(transport["full_zip_sha256"] == producer["artifact_sha256"] and
         transport["full_zip_bytes"] == producer["artifact_bytes"] and
         transport["inner_tar_sha256"] == producer["inner_sha256"] and
         transport["inner_tar_bytes"] == producer["inner_bytes"], "Hosted original archive identities differ")
    execution = transport["helper_execution"]
    need(execution["GITHUB_REPOSITORY"] == pin["repository"] and
         str(execution["GITHUB_RUN_ID"]) == str(helper_run["id"]) and
         str(execution["GITHUB_RUN_ATTEMPT"]) == str(helper_run["run_attempt"]), "Helper execution identity mismatch")
    controls = [".github/workflows/disc-trace-evidence-23e8.yml"] + [
        "tools/disc_trace_evidence_23e8/" + name for name in
        ("extract_checkpoint.py", "verify_common_ci.py", "producer.json", "review-pin.json")]
    checked_controls = {}
    for path in controls:
        wanted = (args.recipe / path).read_bytes()
        actual = common.source_bytes(args.repo, execution["GITHUB_SHA"], path)
        need(actual == wanted, "Executed helper control differs from reviewed bytes: " + path)
        checked_controls[path] = sha(actual)
    workflow = controls[0]
    need(common.source_bytes(args.repo, execution["GITHUB_WORKFLOW_SHA"], workflow) ==
         (args.recipe / workflow).read_bytes(), "Actual helper workflow differs from reviewed bytes")
    parents = re.findall(r"(?m)^parent ([0-9a-f]{40})$",
        common.git(args.repo, "cat-file", "-p", execution["GITHUB_SHA"]).decode())
    need(execution["GITHUB_SHA"] == args.helper_source_commit or
         len(parents) == 2 and parents[1] == args.helper_source_commit, "Unrelated helper checkout")
    need(transport["helper_script_sha256"] == checked_controls["tools/disc_trace_evidence_23e8/extract_checkpoint.py"] and
         transport["independent_verifier_sha256"] == pin["checker_sha256"], "Helper/verifier execution hashes differ")
    helper_log_bytes = args.helper_log.read_bytes()
    helper_log_objects = common.json_objects(common.normalize_log(helper_log_bytes))
    summaries = [o for o in helper_log_objects if o.get("decision") == "FULL_CHECKPOINT_VERIFIED_BOUNDED_OWNED_EXPORT"]
    need(len(summaries) == 1 and summaries[0]["common_run"] == producer["run_id"] and
         summaries[0]["full_zip_bytes"] == producer["artifact_bytes"] and
         summaries[0]["original_inventory_files"] == producer["inner_files"], "No matching executed helper success")
    common_args = SimpleNamespace(repo=args.repo, run=args.common_run, job=args.common_job, log=args.common_log,
        run_id=producer["run_id"], attempt=producer["attempt"], job_id=producer["job_id"])
    observation = common.observe(common_args, pin)
    report = parse(kept["evidence-review.json"])
    for key in ("source_commit", "tested_commit", "run_id", "run_attempt", "job_id", "log_sha256",
                "plan", "fresh_commands", "fresh_order", "audit", "consumer", "pack", "checker_sha256"):
        need(report[key] == observation[key], "Hosted/local executed evidence differs: " + key)
    need(report["decision"] == "OWNED_ARTIFACT_BYTES_AND_EXECUTED_AUDIT_VERIFIED" and
         report["actual_archive_sha256"] == producer["inner_sha256"] and
         report["actual_archive_bytes"] == producer["inner_bytes"] and
         report["checked_archive_files"] == producer["inner_files"] + 1, "Hosted full-checkpoint gate mismatch")
    prefix = f"run-evidence-{producer['run_id']}-{producer['attempt']}/"
    raw_files = {name[len(prefix):]: raw for name, raw in kept.items() if name.startswith(prefix)}
    need({name: sha(raw) for name, raw in raw_files.items()} == report["retained_files_sha256"],
         "Actual bounded raw files differ from original full-checkpoint review")
    checkpoint = parse(raw_files["checkpoint.json"])
    for name, raw in raw_files.items():
        if name != "checkpoint.json":
            need(checkpoint["files_sha256"][name] == sha(raw), "Exported original member differs from original inventory")
    need(checkpoint["source_commit"] == observation["tested_commit"] and
         checkpoint["identity"]["compiler_sha256"] == pin["compiler_sha256"] and
         checkpoint["identity"]["configuration"] == {p: pin["files"][p]["sha256"] for p in common.CONFIGS},
         "Original checkpoint source/compiler configuration mismatch")
    for control in common.CONTROLS:
        need(sha(common.source_bytes(args.repo, checkpoint["producer"]["GITHUB_WORKFLOW_SHA"], control)) ==
             pin["files"][control]["sha256"], "Original executed common controls differ")
    tags = {name.split("/")[1] for name in raw_files if name.startswith("runs/")}
    need(len(tags) == 1, "Expected one original raw run")
    tag = tags.pop()
    run_prefix = "runs/" + tag + "/"
    plan, summary, results, inherited = [parse(raw_files[run_prefix + name]) for name in
        ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")]
    need(plan == observation["plan"] and summary["plan"] == plan and
         summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0 and
         summary["identity"] == checkpoint["identity"], "Raw plan/summary does not establish fresh success")
    need(inherited["owned_roots"] == plan["roots"] and inherited["inputs_stable"] is True and
         results["audits"] == pin["manifest"]["audits"] and
         results["acceptance"] == "compiler-results-only-independent-audit-review-required",
         "Raw inherited/audit contract mismatch")
    need([r["module"] for r in results["records"]] == observation["fresh_order"], "Raw fresh record order mismatch")
    outputs = {}
    roots = set(plan["roots"])
    owned_stems = [common.source_path(module)[:-5] for module in roots]
    for alias, item in inherited["borrowed"].items():
        need(f"/.lean-ci/runs/{tag}/strict/" in alias and
             "/.lake/build/lib/lean/" in item["source"] and common.HEX64.fullmatch(item["sha256"]),
             "Invalid inherited namespace path/digest")
        need(not any(("/" + stem + ".") in alias for stem in owned_stems),
             "An owned output was borrowed instead of freshly compiled")
    for row in results["records"]:
        module = row["module"]
        need(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True and
             row["compiler_sha256"] == pin["compiler_sha256"] and
             row["source_sha256"] == plan["source_sha256"][module], "Unsuccessful or mismatched raw owned root")
        need(row["command"] == observation["fresh_commands"][module] and
             row["command"][1:] == row["compiler_command"][1:], "Raw strict command mismatch")
        common.command_shape(row["compiler_command"], module, pin["memory_mib"], tag)
        stem = common.source_path(module)[:-5]
        need(set(row["outputs_sha256"]) == {"strict/" + stem + p for p in common.OUTPUT_PARTS},
             "Missing/extra physical output parts")
        for path, want in row["outputs_sha256"].items():
            need(sha(raw_files[run_prefix + path]) == want, "Actual output bytes disagree with strict receipt")
        need(sha(raw_files[run_prefix + "logs/" + module + ".log"]) == row["log_sha256"], "Raw compiler log hash mismatch")
        for alias, want in row["imports_sha256"].items():
            is_owned = any(("/" + stem + ".") in alias for stem in owned_stems)
            need(not is_owned or f"/.lean-ci/runs/{tag}/strict/" in alias,
                 "An owned import resolved outside the fresh namespace")
            if "/strict/" in alias:
                local = "strict/" + alias.split("/strict/", 1)[1]
                need(outputs.get(local) == want or
                     inherited["borrowed"].get(alias, {}).get("sha256") == want, "Unaccounted fresh namespace import")
        outputs.update(row["outputs_sha256"])
    actual_strict = {name[len(run_prefix):] for name in raw_files if name.startswith(run_prefix + "strict/")}
    need(actual_strict == set(outputs) and len(outputs) == 6 * len(roots), "Physical owned output inventory mismatch")
    audit_text = raw_files[run_prefix + "logs/" + pin["policy"]["audit"]["module"] + ".log"].decode()
    audit = common.check_audit(audit_text, pin["policy"]["audit"])
    need(audit == observation["audit"], "Fresh raw audit transcript differs")
    consumer_text = raw_files[run_prefix + "logs/" + pin["policy"]["consumer"]["module"] + ".log"].decode()
    need(common.check_consumer(consumer_text, pin["policy"]["consumer"], audit) == observation["consumer"],
         "Fresh raw consumer evidence differs")
    need(not args.extract_dir.exists(), "Refusing to overwrite an existing received export")
    for name, raw in kept.items():
        path = args.extract_dir / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    result = {
        "schema": "disc-trace-independent-owned-export-review-23e8/v1",
        "decision": "BOUNDED_EXPORTED_BYTES_AND_OWNED_PROOF_EVIDENCE_VERIFIED",
        "source_commit": pin["source_commit"], "tested_commit": observation["tested_commit"],
        "common_run_id": producer["run_id"], "common_attempt": producer["attempt"],
        "helper_run_id": helper_run["id"], "helper_attempt": helper_run["run_attempt"],
        "helper_job_id": helper_job["id"], "helper_source_commit": args.helper_source_commit,
        "helper_tested_commit": execution["GITHUB_SHA"], "helper_controls_sha256": checked_controls,
        "helper_log_sha256": sha(helper_log_bytes), "bounded_artifact_id": artifact["id"],
        "bounded_zip_bytes": args.zip.stat().st_size, "bounded_zip_sha256": zip_hash.hexdigest(),
        "locally_verified_members": len(kept), "locally_verified_uncompressed_bytes": size,
        "fresh_owned_roots": sorted(roots), "actual_owned_output_parts": len(outputs),
        "audit": audit, "consumer": observation["consumer"],
        "original_checkpoint_inventory_members": producer["inner_files"] + 1,
        "original_checkpoint_body_verified_in_pinned_hosted_helper": True,
        "original_checkpoint_body_reprocessed_locally": False,
        "reader_sha256": sha(Path(__file__).read_bytes()),
        "extracted_directory": str(args.extract_dir.resolve()),
        "limits": ["Complete original checkpoint byte verification occurred in the separately pinned successful hosted helper.",
                   "This receiver independently verified every bounded exported byte locally, including all six outputs of every owned root, raw receipts, audit and Consumer.",
                   "The common Lake inherited-cache trust boundary is unchanged; mathematical/original-contract review remains separate."]}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: result[k] for k in ("decision", "source_commit", "common_run_id",
        "helper_run_id", "actual_owned_output_parts", "locally_verified_members")}))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, zipfile.BadZipFile, subprocess.CalledProcessError) as error:
        print(f"INDEPENDENT_RECEIVER_REJECTED: {error}", file=sys.stderr)
        sys.exit(1)
