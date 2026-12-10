#!/usr/bin/env python3
"""Pinned orchestration only; does not execute Lean or checkpoint code."""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys

REPO = "gexahedron/unit-vector-flows-lean"
BASE = Path(__file__).resolve().parents[2]
CONFIG = BASE / "ci/lean/continuation-preglue-hosted-69a1.json"
WORK = Path("hosted-review")
EVIDENCE = Path("recovered/evidence")
SOURCE = Path("source")
PREFIX = "JainFirst.Unconditional.ContinuationPreglueCloseness."
NAMES = ["EnergyExhaustion", "NativeResidual", "Readings", "TwoLevelControl",
         "NativeControl", "NormalizedControl", "PreglueValues", "Windows",
         "NativeComparison", "NativeConfinement", "CompactControl", "MovingControl",
         "PaperControl", "NativeProperty", "Paper", "OriginalConvergence"]
COLLECTOR = "tools/lean/continuation_preglue_collect_69a1.py"
VERIFIER = "tools/lean/continuation_preglue_verify_parallel_69a1.py"
ORCHESTRATOR = "tools/lean/continuation_preglue_hosted_69a1.py"
EXPORTER = "tools/lean/continuation_preglue_blob_transport_69a1.py"
WORKFLOW = ".github/workflows/continuation-preglue-hosted-69a1.yml"
FIXED_TOOLS = {
    COLLECTOR: "64f2ee9bbbf5d4f77934bc1a24d4e95b4b260663c08094fc7e00320fab5b7fd8",
    VERIFIER: "92609d1333f8004b507b5be61d0f1373ca34633db8f95a03d809da84bf08aaa6",
}
HASH = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path, maximum=32 * 1024**2):
    require(path.is_file() and not path.is_symlink()
            and path.stat().st_size <= maximum, "Missing or oversized JSON: " + str(path))
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def read_config():
    config = read_json(CONFIG, 128 * 1024)
    require(set(config) == {"schema", "ready", "repository", "collector_pin",
                           "job_id", "artifact_id", "artifact_digest",
                           "git_blob_transport_enabled", "tool_sha256"},
            "Unexpected hosted configuration fields")
    require(config["schema"] == "continuation-preglue-hosted-pin-69a1/v1"
            and config["repository"] == REPO, "Wrong hosted configuration")
    require(config["ready"] is True, "Final successful-source pins are unfilled; no collection or acceptance")
    require(type(config["git_blob_transport_enabled"]) is bool, "Invalid optional transport flag")
    for field in ("job_id", "artifact_id"):
        require(type(config[field]) is int and config[field] > 0, "Unfilled " + field)
    require(isinstance(config["artifact_digest"], str)
            and re.fullmatch(r"sha256:[0-9a-f]{64}", config["artifact_digest"]),
            "Unfilled artifact digest")
    pin = config["collector_pin"]
    require(set(pin) == {"schema", "run_id", "attempt", "head_sha",
                         "compiled_source", "event", "contribution"}, "Wrong collector-pin fields")
    require(pin["schema"] == "continuation-preglue-collector-pin-69a1/v1"
            and pin["event"] == "push", "Wrong exact parallel producer kind")
    require(pin["run_id"] == 48515247291 and pin["attempt"] == 1
            and config["job_id"] == 149043525707
            and pin["head_sha"] == pin["compiled_source"]
                == "b10eb80dce8dbda315c1ee2ddd474a6db25a0314",
            "Hosted variant is restricted to the one reviewed parallel producer")
    require(all(type(pin[k]) is int and pin[k] > 0 for k in ("run_id", "attempt")),
            "Unfilled original run/attempt")
    require(all(isinstance(pin[k], str) and COMMIT.fullmatch(pin[k])
                for k in ("head_sha", "compiled_source")), "Unfilled original source")
    require(pin["contribution"] == {
        "action": "continuation-maps--breaking-preglue-closeness",
        "roots": [PREFIX + name for name in NAMES], "audits": [PREFIX + "Audit"]},
        "Original seventeen-root scope changed")
    tools = config["tool_sha256"]
    require(set(tools) == {COLLECTOR, VERIFIER, ORCHESTRATOR, EXPORTER, WORKFLOW},
            "Unexpected executable inventory")
    for name, expected in tools.items():
        require(isinstance(expected, str) and HASH.fullmatch(expected)
                and not (BASE / name).is_symlink()
                and digest(BASE / name) == expected, "Unreviewed helper bytes: " + name)
    require(all(tools[k] == v for k, v in FIXED_TOOLS.items()),
            "Collector or verifier differs from the reviewed executable")
    return config


def check_packet(config, evidence):
    manifest = read_json(evidence / "manifest.json")
    pin = config["collector_pin"]
    require(manifest["schema"] == "continuation-preglue-recovered-evidence-69a1/v1"
            and manifest["pin"] == pin
            and read_json(evidence / "collector-pin.json") == pin,
            "Recovered packet has a different original pin")
    require(manifest["artifact_id"] == config["artifact_id"]
            and manifest["artifact_digest"] == config["artifact_digest"],
            "Recovered original artifact differs from the explicit pin")
    provider = evidence / "provider"
    run = read_json(provider / "run.json")
    require(run["id"] == pin["run_id"] and run["run_attempt"] == pin["attempt"]
            and run["head_sha"] == pin["head_sha"] and run["event"] == "push"
            and run["head_branch"] == "codex/continuation-preglue-checkpoint-parallel-69a1"
            and run["path"] == ".github/workflows/lean-ci.yml"
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["repository"]["full_name"] == REPO
            and run["head_repository"]["full_name"] == REPO,
            "Pinned standard producer did not succeed")
    artifact = read_json(provider / "artifact.json")
    require(artifact["id"] == config["artifact_id"]
            and artifact["digest"] == config["artifact_digest"]
            and artifact["expired"] is False
            and artifact["workflow_run"]["id"] == pin["run_id"]
            and artifact["workflow_run"]["head_sha"] == pin["head_sha"],
            "Pinned provider artifact differs")
    jobs = read_json(provider / "jobs.json")
    require(jobs["total_count"] == len(jobs["jobs"]), "Truncated original job list")
    selected = [j for j in jobs["jobs"] if j["id"] == config["job_id"]]
    require(len(selected) == 1, "Pinned standard job missing or duplicated")
    job = selected[0]
    require(job["run_id"] == pin["run_id"] and job["run_attempt"] == pin["attempt"]
            and job["head_sha"] == pin["head_sha"]
            and job["status"] == "completed" and job["conclusion"] == "success",
            "Pinned standard job did not succeed")
    return manifest


def prepare(config):
    raw = CONFIG.read_bytes()
    (WORK / "pin-config.json").write_bytes(raw)
    write_json(WORK / "collector-pin.json", config["collector_pin"])
    write_json(WORK / "tooling.json", {"config_sha256": hashlib.sha256(raw).hexdigest(),
                                     "tool_sha256": config["tool_sha256"]})
    with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
        stream.write("source=" + config["collector_pin"]["compiled_source"] + "\n")
        stream.write("blob_transport=" + str(config["git_blob_transport_enabled"]).lower() + "\n")
    return {"status": "prepared-no-proof-acceptance", "pin": config["collector_pin"]}


def review(config):
    require((WORK / "pin-config.json").read_bytes() == CONFIG.read_bytes(),
            "Configuration changed after preparation")
    check_packet(config, EVIDENCE)
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=SOURCE,
                                    text=True).strip() == config["collector_pin"]["compiled_source"],
            "Source checkout differs from exact compiled source")
    command = [sys.executable, str(BASE / VERIFIER), "--evidence", str(EVIDENCE),
               "--source", str(SOURCE), "--output", str(WORK / "verifier")]
    def cap():
        resource.setrlimit(resource.RLIMIT_FSIZE, (64 * 1024**2, 64 * 1024**2))
    with (WORK / "verifier.log").open("xb") as stream:
        completed = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT,
                                   timeout=900, preexec_fn=cap, check=False)
    result = read_json(WORK / "verifier/review.json")
    require(completed.returncode == 0
            and result["status"] == "mechanical-checks-passed-independent-review-required",
            "Unchanged verifier did not pass; inspect preserved report and log")
    return {"status": "mechanical-checks-passed-independent-review-required",
            "pin": config["collector_pin"], "job_id": config["job_id"],
            "artifact_id": config["artifact_id"], "artifact_digest": config["artifact_digest"],
            "packet_manifest_sha256": digest(EVIDENCE / "manifest.json"),
            "verifier_report_sha256": digest(WORK / "verifier/review.json"),
            "verifier_log_sha256": digest(WORK / "verifier.log"),
            "strict_roots": result["strict_roots"],
            "fresh_output_companions": result["fresh_output_companions"],
            "audit": result["audit"], "mathematical_acceptance": "none"}


def main():
    require(len(sys.argv) == 2 and sys.argv[1] in ("prepare", "review"), "Expected prepare or review")
    mode = sys.argv[1]
    if mode == "prepare":
        require(not WORK.exists(), "Hosted review output already exists")
        WORK.mkdir()
    require(WORK.is_dir() and not WORK.is_symlink(), "Unsafe hosted review output")
    result = {"status": "failed-no-proof-acceptance"}
    try:
        config = read_config()
        result = prepare(config) if mode == "prepare" else review(config)
        write_json(WORK / "hosted-review.json", result)
        print(json.dumps(result, sort_keys=True), flush=True)
        return 0
    except Exception as error:
        result["error"] = type(error).__name__ + ": " + str(error)[:1024]
        write_json(WORK / "hosted-review.json", result)
        print(json.dumps(result, sort_keys=True), flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())
