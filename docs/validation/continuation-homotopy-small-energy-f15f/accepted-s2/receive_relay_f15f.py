#!/usr/bin/env python3
"""Verify the fixed read-only evidence relay and unpack its six raw files."""
import argparse
import hashlib
import json
import pathlib
import stat
import zipfile

SOURCE_REPO = "gexahedron/unit-vector-flows-lean"
SOURCE_RUN, SOURCE_JOB, SOURCE_ATTEMPT = 48515535073, 149048595514, 1
SOURCE_HEAD = "0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6"
RELAY_RUN, RELAY_JOB = 48523475291, 149071990550
RELAY_HEAD = "ebfe20a740485459ee3537eb86bb24f4ce120ec2"
RELAY_WORKFLOW = ".github/workflows/homotopy-small-energy-evidence-relay-f15f.yml"
WORKFLOW_SHA256 = "08de063d5b5184a1bb8271b18c165eeed87653ff51e72fd4683f7e4d0606bac1"
NAMES = {
    "provider-run.json", "provider-jobs-attempt-1.json", "provider-job.json",
    "provider-artifacts.json", "original-job-149048595514.log", "relay-receipt.json",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def write_exact(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.is_symlink(), "Refusing linked output")
    if path.exists():
        require(path.read_bytes() == raw, "Existing output differs: " + str(path))
    else:
        path.write_bytes(raw)


def main():
    parser = argparse.ArgumentParser()
    for name in ["zip", "out", "run", "job", "artifact", "workflow"]:
        parser.add_argument("--" + name, type=pathlib.Path, required=True)
    args = parser.parse_args()
    run = json.loads(args.run.read_bytes())
    job = json.loads(args.job.read_bytes())
    artifact = json.loads(args.artifact.read_bytes())
    require(run["id"] == RELAY_RUN and run["head_sha"] == RELAY_HEAD
            and run["head_branch"] == "codex/homotopy-small-energy-relay-20261210-f15f"
            and run["path"] == RELAY_WORKFLOW and run["event"] == "push"
            and run["run_attempt"] == 1 and run["status"] == "completed"
            and run["conclusion"] == "success"
            and run["repository"]["full_name"] == SOURCE_REPO
            and run["head_repository"]["full_name"] == SOURCE_REPO, "Relay run identity differs")
    require(job["id"] == RELAY_JOB and job["run_id"] == RELAY_RUN
            and job["status"] == "completed" and job["conclusion"] == "success"
            and job.get("run_attempt", 1) == 1, "Relay job identity differs")
    require(sha(args.workflow.read_bytes()) == WORKFLOW_SHA256, "Reviewed relay workflow differs")
    require(artifact["name"] == f"homotopy-small-energy-original-evidence-f15f-{RELAY_RUN}-1"
            and artifact["workflow_run"]["id"] == RELAY_RUN
            and artifact["workflow_run"]["head_sha"] == RELAY_HEAD
            and not artifact["expired"], "Relay artifact identity differs")
    raw_zip = args.zip.read_bytes()
    require(len(raw_zip) == artifact["size_in_bytes"]
            and "sha256:" + sha(raw_zip) == artifact["digest"], "Provider relay ZIP checksum differs")
    with zipfile.ZipFile(args.zip) as archive:
        infos = archive.infolist()
        require(len(infos) == 6 and {i.filename for i in infos} == NAMES, "Relay ZIP inventory differs")
        require(sum(i.file_size for i in infos) <= 140 * 1024**2
                and all(not i.is_dir() and not (i.flag_bits & 1)
                        and not stat.S_ISLNK(i.external_attr >> 16) for i in infos),
                "Unsafe or unexpectedly large relay ZIP")
        files = {i.filename: archive.read(i) for i in infos}
    receipt = json.loads(files["relay-receipt.json"])
    require(receipt["schema"] == "homotopy-small-energy-original-log-relay-f15f/v1"
            and receipt["source_repository"] == SOURCE_REPO
            and receipt["source_run"] == SOURCE_RUN and receipt["source_job"] == SOURCE_JOB
            and receipt["source_attempt"] == SOURCE_ATTEMPT and receipt["source_head"] == SOURCE_HEAD,
            "Relay source identity differs")
    expected = {
        "GITHUB_REPOSITORY": SOURCE_REPO, "GITHUB_RUN_ID": str(RELAY_RUN),
        "GITHUB_RUN_ATTEMPT": "1", "GITHUB_SHA": RELAY_HEAD, "GITHUB_WORKFLOW_SHA": RELAY_HEAD,
        "GITHUB_REF": "refs/heads/codex/homotopy-small-energy-relay-20261210-f15f",
    }
    require(receipt["relay"] == expected, "Relay executing workflow identity differs")
    require(set(receipt["files"]) == NAMES - {"relay-receipt.json"}, "Relay member receipt differs")
    for name, binding in receipt["files"].items():
        raw = files[name]
        require(binding == {"bytes": len(raw), "sha256": sha(raw), "git_blob_sha1": blob(raw)},
                "Relay raw member checksum differs: " + name)
    original_run = json.loads(files["provider-run.json"])
    require(all(original_run.get(k) == v for k, v in receipt["source_run_expected"].items()),
            "Original run metadata differs")
    require(original_run["id"] == SOURCE_RUN and original_run["head_sha"] == SOURCE_HEAD
            and original_run["status"] == "completed" and original_run["conclusion"] == "success"
            and original_run["run_attempt"] == SOURCE_ATTEMPT and original_run["event"] == "pull_request",
            "Original source run is not the successful expected attempt")
    attempt_jobs = json.loads(files["provider-jobs-attempt-1.json"])["jobs"]
    matching = [j for j in attempt_jobs if j["id"] == SOURCE_JOB]
    require(len(matching) == 1, "Original job not uniquely in expected run attempt")
    for current in [matching[0], json.loads(files["provider-job.json"])]:
        require(current["id"] == SOURCE_JOB and current["run_id"] == SOURCE_RUN
                and current["run_attempt"] == SOURCE_ATTEMPT
                and current["status"] == "completed" and current["conclusion"] == "success",
                "Original job is not the successful expected attempt")
    checkpoints = [a for a in json.loads(files["provider-artifacts.json"])["artifacts"]
                   if a["name"] == "lean-checkpoint-1"]
    require(len(checkpoints) == 1 and checkpoints[0] == receipt["original_checkpoint"]
            and checkpoints[0]["id"] == 16392200265
            and checkpoints[0]["size_in_bytes"] == 3616463321
            and checkpoints[0]["digest"] == "sha256:38f69411a58f7ebfec978170878d2b4644d52aca50ddeb9984d905927086ec9d",
            "Original provider checkpoint differs from independent API observation")
    for name, raw in files.items():
        write_exact(args.out / name, raw)
    result = {
        "status": "relay-transport-verified", "acceptance": "none",
        "review_tool_sha256": sha(pathlib.Path(__file__).read_bytes()),
        "relay_run": RELAY_RUN, "relay_job": RELAY_JOB, "relay_head": RELAY_HEAD,
        "relay_workflow_sha256": WORKFLOW_SHA256, "relay_artifact": artifact,
        "zip_sha256": sha(raw_zip), "relay_receipt_sha256": sha(files["relay-receipt.json"]),
        "source_run": SOURCE_RUN, "source_job": SOURCE_JOB, "source_attempt": SOURCE_ATTEMPT,
        "source_head": SOURCE_HEAD, "original_members": receipt["files"],
        "raw_original_job_log_preserved": True,
    }
    write_exact(args.out / "relay-review.json", (json.dumps(result, sort_keys=True, indent=2) + "\n").encode())
    print(json.dumps({"status": result["status"], "raw_members": 6,
                      "original_job_log_bytes": len(files["original-job-149048595514.log"]),
                      "original_job_log_sha256": sha(files["original-job-149048595514.log"])}))


if __name__ == "__main__":
    main()
