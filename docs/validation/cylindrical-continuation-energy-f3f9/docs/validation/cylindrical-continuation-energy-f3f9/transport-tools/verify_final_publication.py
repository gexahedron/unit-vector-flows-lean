#!/usr/bin/env python3
"""Check one actual hosted blob-publication run; this is not Lean acceptance."""
import argparse
import ast
import hashlib
import json
import pathlib
import re

REPO = "gexahedron/unit-vector-flows-lean"
SOURCE = "3616dac494274ae6d2eab28285a8da74ac0ec63e"
PROOF = "a28a9a0d9208e82a3b438a48ca3500458aa3a452"
BRANCH = "astra/energy-final-blobs-publish-f3f9"
WORKFLOW = ".github/workflows/cylindrical-continuation-energy-final-blobs-publisher-f3f9.yml"
WORKFLOW_NAME = "Publish reviewed energy file blobs (f3f9)"
JOB_NAME = "publish-reviewed-file-blobs"
STEP = "Retrieve the pinned helper and publish only the reviewed file blobs"
MANIFEST = {"bytes": 45127,
            "sha256": "1d5349eb5a8cff866cd04f723e25427af86783df699f234e4ea02f9ef1865868",
            "git_blob_sha1": "851a0eb803eb7f90156c8661ed60f634326bfdef"}
HELPER = {"bytes": 17335,
          "sha256": "13daec2805a70a1691045988fb7ef992cdbf19e8a27076270bf558027496ea5f",
          "git_blob_sha1": "df0905cd56f1f33c1958f1d17d055186dc74b7d3"}
WORKFLOW_PIN = {"bytes": 3143,
                "sha256": "59596ec5d02563c0e15c83581cdd7858b32777d9ce5010b1bed4aa17965449cd",
                "git_blob_sha1": "5da63db2e134bd5ec59912b564324c87b476d9de"}


def need(value, message):
    if not value:
        raise ValueError(message)


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        need(key not in obj, "Duplicate JSON key")
        obj[key] = value
    return obj


def loads(text):
    return json.loads(text, object_pairs_hook=unique_object)


def descriptor(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") +
                                          b"\0" + data).hexdigest()}


def read(path, bound=2 * 1024**2):
    need(path.is_file() and not path.is_symlink(), "Missing file or symlink: " + str(path))
    data = path.read_bytes()
    need(len(data) <= bound, "Input exceeds bound")
    text = data.decode("utf-8")
    need("\ufffd" not in text, "Replacement character in provider text")
    return data, text


def write_once(path, data):
    need(not path.is_symlink(), "Output symlink")
    if path.exists():
        need(path.read_bytes() == data, "Refusing to replace different evidence")
    else:
        with path.open("xb") as file:
            file.write(data)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--job-id", type=int, required=True)
    parser.add_argument("--evidence-dir", type=pathlib.Path, required=True)
    parser.add_argument("--bundle-dir", type=pathlib.Path, required=True)
    args = parser.parse_args()
    need(0 < args.run_id < 2**53 and 0 < args.job_id < 2**53, "Invalid provider IDs")
    out, bundle = args.evidence_dir, args.bundle_dir
    need(out.is_dir() and not out.is_symlink(), "Invalid evidence directory")
    inputs = {}
    for name in ("provider-run.json", "provider-jobs.json", "provider-job.log",
                 "immutable-publisher-workflow.yml"):
        inputs[name] = read(out / name)
    run = loads(inputs["provider-run.json"][1])
    jobs = loads(inputs["provider-jobs.json"][1])
    need(run.get("id") == args.run_id and run.get("run_attempt") == 1,
         "Run ID/attempt mismatch")
    need(run.get("status") == "completed" and run.get("conclusion") == "success",
         "Publication run is not successful")
    need(run.get("head_sha") == SOURCE and run.get("head_branch") == BRANCH and
         run.get("event") == "push" and run.get("path") == WORKFLOW and
         run.get("name") == WORKFLOW_NAME, "Run source/branch/event/workflow mismatch")
    need(run.get("repository", {}).get("full_name") == REPO and
         run.get("head_repository", {}).get("full_name") == REPO,
         "Run repository mismatch")
    need(run.get("url") == f"https://api.github.com/repos/{REPO}/actions/runs/{args.run_id}",
         "Run API identity mismatch")
    need(jobs.get("total_count") == 1 and isinstance(jobs.get("jobs"), list) and
         len(jobs["jobs"]) == 1, "Expected the single complete publisher job")
    job = jobs["jobs"][0]
    need(job.get("id") == args.job_id and job.get("run_id") == args.run_id and
         job.get("run_attempt") == 1 and job.get("head_sha") == SOURCE and
         job.get("name") == JOB_NAME and job.get("head_branch") == BRANCH,
         "Job identity/source/attempt mismatch")
    need(job.get("status") == "completed" and job.get("conclusion") == "success",
         "Publisher job is not successful")
    need(job.get("url") == f"https://api.github.com/repos/{REPO}/actions/jobs/{args.job_id}",
         "Job API identity mismatch")
    steps = job.get("steps")
    need(isinstance(steps, list) and 1 <= len(steps) <= 8, "Invalid job steps")
    need(sum(s.get("name") == STEP for s in steps) == 1, "Missing or repeated publisher step")
    need(all(s.get("status") == "completed" and s.get("conclusion") == "success"
             for s in steps), "Incomplete or unsuccessful job step")
    need(descriptor(inputs["immutable-publisher-workflow.yml"][0]) == WORKFLOW_PIN,
         "Immutable publisher workflow pin mismatch")
    manifest_raw, manifest_text = read(bundle / "manifest.json", 128 * 1024)
    need(descriptor(manifest_raw) == MANIFEST, "Manifest pin mismatch")
    manifest = loads(manifest_text)
    need(manifest.get("repository") == REPO and manifest.get("proof_source_commit") == PROOF,
         "Manifest proof-source binding mismatch")
    helper_raw, helper_text = read(bundle / "publish_reviewed_blobs.py", 32 * 1024)
    need(descriptor(helper_raw) == HELPER, "Reviewed helper pin mismatch")
    constants = {}
    for node in ast.parse(helper_text).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if node.targets[0].id in ("PIN", "PATHS"):
                constants[node.targets[0].id] = ast.literal_eval(node.value)
    need(constants.get("PIN") == MANIFEST, "Reviewed helper manifest binding mismatch")
    files = manifest.get("files")
    need(isinstance(files, list) and len(files) == 62 and
         tuple(item["path"] for item in files) == constants.get("PATHS"),
         "Closed ordered file list mismatch")
    expected, seen = [], set()
    for item in files:
        row = {key: item[key] for key in ("path", "bytes", "sha256", "git_blob_sha1")}
        row["same_blob_already_created_in_this_run"] = item["git_blob_sha1"] in seen
        expected.append(row)
        seen.add(item["git_blob_sha1"])
    need(len(seen) == 59, "Distinct output blob count mismatch")
    prefixes = ("ENERGY_REVIEWED_FILE_BLOB ", "ENERGY_REVIEWED_BLOBS_RECEIPT ")
    emitted, payloads, final, final_payload = [], [], None, None
    timestamp = re.compile(r"^\ufeff?\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z (.*)$")
    for line in inputs["provider-job.log"][1].splitlines():
        need("ENERGY_REVIEWED_BLOBS_FAILURE" not in line, "Publisher failure record")
        match = timestamp.fullmatch(line)
        content = match.group(1) if match else line
        if content.startswith(prefixes[0]):
            need(final is None, "File receipt after final receipt")
            payload = content[len(prefixes[0]):]
            row = loads(payload)
            need(isinstance(row, dict) and type(row.get("same_blob_already_created_in_this_run")) is bool,
                 "Invalid deduplication flag")
            emitted.append(row)
            payloads.append(payload)
        elif content.startswith(prefixes[1]):
            need(final is None, "Repeated final receipt")
            final_payload = content[len(prefixes[1]):]
            final = loads(final_payload)
    need(emitted == expected, "Ordered emitted file descriptors or deduplication flags mismatch")
    expected_final = {
        "schema": "energy-reviewed-file-blob-publication-f3f9/v1",
        "status": "all-fixed-manifest-output-blobs-created", "manifest": MANIFEST,
        "repository": REPO, "proof_source_commit": PROOF,
        "publisher_run_id": str(args.run_id), "publisher_commit": SOURCE,
        "files": expected, "post_count": 59, "tree_commit_or_ref_changes": False,
        "new_mathematical_acceptance": False}
    need(final == expected_final and type(final.get("post_count")) is int and
         final.get("tree_commit_or_ref_changes") is False and
         final.get("new_mathematical_acceptance") is False, "Final publication receipt mismatch")
    final_bytes = (final_payload + "\n").encode("utf-8")
    rows_bytes = ("\n".join(payloads) + "\n").encode("utf-8")
    write_once(out / "publisher-final-receipt.json", final_bytes)
    write_once(out / "publisher-file-receipts.jsonl", rows_bytes)
    report = {
        "schema": "energy-hosted-publication-verification-f3f9/v1",
        "status": "passed-exact-publication-receipt-check",
        "repository": REPO, "publisher_source_commit": SOURCE,
        "publisher_branch": BRANCH, "publisher_workflow_path": WORKFLOW,
        "publisher_run_id": args.run_id, "publisher_job_id": args.job_id,
        "publisher_attempt": 1, "proof_source_commit": PROOF,
        "manifest": MANIFEST, "reviewed_helper": HELPER, "reviewed_workflow": WORKFLOW_PIN,
        "ordered_file_receipts": 62, "distinct_output_blob_posts": 59,
        "output_bytes": sum(item["bytes"] for item in files),
        "deduplicated_paths": [row["path"] for row in expected if row["same_blob_already_created_in_this_run"]],
        "all_provider_identity_and_success_checks_passed": True,
        "every_descriptor_and_deduplication_flag_matches": True,
        "provider_text_preserved_without_json_reserialization": True,
        "inputs": {name: descriptor(pair[0]) for name, pair in inputs.items()},
        "extracted_exact_payloads": {"publisher-final-receipt.json": descriptor(final_bytes),
                                     "publisher-file-receipts.jsonl": descriptor(rows_bytes)},
        "tree_commit_or_ref_changes_by_publisher": False,
        "new_mathematical_acceptance": False,
        "scope": "Authenticates the actual successful publication and the exact emitted blob receipts. Existing Lean and original-contract acceptance remains bound to proof source a28a9a0d."}
    report_bytes = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("utf-8")
    write_once(out / "publication-verification.json", report_bytes)
    print(json.dumps({"status": report["status"], "report": descriptor(report_bytes),
                      "files": 62, "posts": 59}, sort_keys=True))


if __name__ == "__main__":
    main()
