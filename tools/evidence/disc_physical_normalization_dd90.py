#!/usr/bin/env python3
"""Export original successful Lean CI receipts; never run Lean or accept the action.

Run only in the separately reviewed evidence branch. The exact producer pins
must be filled after a successful proof run. All downloaded code is data.
"""

import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import tempfile
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
ACTION = "face-pregluing--disc-physical-normalization"
BRANCH = "codex/disc-physical-normalization-evidence-20261211-dd90"
PROOF_BRANCH = "codex/disc-physical-normalization-20261211-dd90"
PREFIX = "JainFirst.Unconditional.DiscPhysicalNormalization."
AUDIT = PREFIX + "Audit"
CONTRIBUTION = "ci/lean/contributions/disc-physical-normalization-20261211-dd90.json"
CONTROL = Path("ci/evidence/disc-physical-normalization-dd90.json")
OUTPUT = Path("disc-physical-normalization-evidence-dd90")
SCHEMA = "jain-lean-checkpoint-v1"
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")
MAX_ZIP = 16 * 1024**3
MAX_UNPACKED = 64 * 1024**3
MAX_EXPORT = 256 * 1024**2
RUN_RECORDS = {"plan.json", "summary.json", "strict-results.json", "strict-inherited.json"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


def save_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def api(route, path):
    # All callers below supply fixed repository GET routes, never arbitrary URLs.
    require(route.startswith(f"repos/{REPO}/"), "Unexpected API repository")
    raw = subprocess.check_output(["gh", "api", "--method", "GET", route])
    require(len(raw) <= 16 * 1024**2, "Provider response exceeds its bounded JSON budget")
    value = parse(raw)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    return value


def check_control(control):
    require(control["schema"] == "disc-physical-normalization-evidence-dd90-v1", "Wrong control schema")
    require(control["repository"] == REPO and control["action"] == ACTION, "Wrong contribution")
    require(control["workflow"] == ".github/workflows/lean-ci.yml", "Wrong producer workflow")
    for key in ("run_id", "run_attempt", "artifact_id", "artifact_bytes"):
        require(type(control[key]) is int and control[key] > 0, f"Unfilled/invalid pin: {key}")
    require(control["artifact_bytes"] <= MAX_ZIP, "Artifact exceeds the fixed download budget")
    for key in ("proof_head", "checked_commit"):
        require(isinstance(control[key], str) and HEX40.fullmatch(control[key]), f"Unfilled/invalid pin: {key}")
    require(isinstance(control["artifact_sha256"], str) and HEX64.fullmatch(control["artifact_sha256"]),
            "Unfilled/invalid artifact digest")
    require(control["artifact_name"] == f'lean-checkpoint-{control["run_attempt"]}', "Wrong artifact attempt")
    spec = parse(Path(CONTRIBUTION).read_bytes())
    require(spec["action"] == ACTION and spec["audits"] == [AUDIT], "Wrong local manifest")
    roots = sorted(spec["roots"] + spec["audits"])
    require(len(roots) == 17 and len(set(roots)) == 17 and all(x.startswith(PREFIX) for x in roots),
            "The reviewed contribution must contain exactly 16 implementations and Audit")
    require(set(control["source_sha256"]) == set(roots), "Control source inventory differs")
    for module in roots:
        require(sha(Path(*module.split(".")).with_suffix(".lean")) == control["source_sha256"][module],
                f"Reviewed local proof source changed: {module}")
    require(set(control["producer_files_sha256"]) == {
        "tools/lean/ci.py", "tools/lean/lean_gate.py", ".github/workflows/lean-ci.yml",
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", CONTRIBUTION},
        "Producer driver/configuration inventory differs")
    for path, digest in control["producer_files_sha256"].items():
        require(sha(path) == digest, f"Reviewed local producer input changed: {path}")
    return roots


def authenticate(control, provider):
    run_id, attempt = control["run_id"], control["run_attempt"]
    run = api(f"repos/{REPO}/actions/runs/{run_id}/attempts/{attempt}", provider / "run.json")
    require(run["id"] == run_id and run["run_attempt"] == attempt, "Wrong producer run/attempt")
    require(run["status"] == "completed" and run["conclusion"] == "success", "Producer has not succeeded")
    require(run["path"] == control["workflow"] and run["event"] == "pull_request", "Wrong producer route")
    require(run["head_sha"] == control["proof_head"] and run["head_branch"] == PROOF_BRANCH,
            "Wrong producer proof head/branch")
    require(run["repository"]["full_name"] == REPO and run["head_repository"]["full_name"] == REPO,
            "Producer is from another repository")
    checked = api(f'repos/{REPO}/commits/{control["checked_commit"]}', provider / "checked-commit.json")
    require(checked["sha"] == control["checked_commit"] and
            (checked["sha"] == control["proof_head"] or
             control["proof_head"] in [p["sha"] for p in checked["parents"]]),
            "Checked commit is neither the proof head nor its actual PR merge")
    artifact = api(f'repos/{REPO}/actions/artifacts/{control["artifact_id"]}', provider / "artifact.json")
    for key, expected in {"id": control["artifact_id"], "name": control["artifact_name"],
                          "expired": False, "size_in_bytes": control["artifact_bytes"],
                          "digest": "sha256:" + control["artifact_sha256"]}.items():
        require(artifact.get(key) == expected, f"Provider artifact differs: {key}")
    require(artifact["workflow_run"]["id"] == run_id and
            artifact["workflow_run"]["head_sha"] == control["proof_head"] and
            artifact["workflow_run"]["head_branch"] == PROOF_BRANCH, "Artifact producer differs")
    # Authenticate the original driver/configuration bytes, without executing them.
    for index, (path, expected) in enumerate(sorted(control["producer_files_sha256"].items())):
        blob = api(f'repos/{REPO}/contents/{path}?ref={control["checked_commit"]}',
                   provider / f"producer-file-{index}.json")
        require(blob.get("encoding") == "base64", "Missing original producer file bytes")
        raw = base64.b64decode(blob["content"], validate=False)
        require(hashlib.sha256(raw).hexdigest() == expected, f"Original producer input differs: {path}")
    return run, artifact


class HashReader:
    def __init__(self, source):
        self.source = source
        self.digest = hashlib.sha256()

    def read(self, size=-1):
        require(size >= 0, "Unbounded checkpoint stream read")
        block = self.source.read(size)
        self.digest.update(block)
        return block


def extract_checkpoint(outer, destination, roots):
    with zipfile.ZipFile(outer) as archive:
        entries = archive.infolist()
        require(len(entries) == 2 and {p.filename for p in entries} == {"checkpoint.tar.gz", "checkpoint.sha256"},
                "Unexpected original ZIP inventory")
        require(all(not p.is_dir() and not p.flag_bits & 1 and
                    not stat.S_ISLNK(p.external_attr >> 16) and p.compress_type == zipfile.ZIP_STORED
                    for p in entries), "Linked, encrypted or unexpectedly compressed ZIP member")
        require(archive.getinfo("checkpoint.sha256").file_size < 1024, "Oversized checksum record")
        checksum = archive.read("checkpoint.sha256")
        fields = checksum.decode("ascii").split()
        require(len(fields) == 2 and HEX64.fullmatch(fields[0]) and fields[1] == "checkpoint.tar.gz",
                "Malformed checkpoint checksum")
        destination.mkdir(parents=True, exist_ok=True)
        (destination / "checkpoint.sha256").write_bytes(checksum)
        observed, retained, total, exported = {}, {}, 0, 0
        metadata = None
        with archive.open("checkpoint.tar.gz") as compressed:
            reader = HashReader(compressed)
            with tarfile.open(fileobj=reader, mode="r|gz") as tar:
                for member in tar:
                    name = member.name
                    parts = PurePosixPath(name).parts
                    require(member.isfile() and parts and not PurePosixPath(name).is_absolute()
                            and str(PurePosixPath(name)) == name and ".." not in parts,
                            "Nonregular or unsafe checkpoint member")
                    require(name not in observed, "Duplicate checkpoint member")
                    total += member.size
                    require(total <= MAX_UNPACKED, "Checkpoint exceeds original common unpacked budget")
                    if metadata is None:
                        require(name == "checkpoint.json" and member.size <= MAX_EXPORT, "Missing initial inventory")
                    else:
                        require(parts[0] in {"cache", "runs"} and name in metadata["files_sha256"],
                                "Checkpoint member outside its declared inventory")
                    keep = name == "checkpoint.json" or (len(parts) == 3 and parts[0] == "runs" and
                           parts[2] in RUN_RECORDS) or (len(parts) == 4 and parts[0] == "runs" and
                           parts[2] == "logs" and parts[3] in {*(m + ".log" for m in roots),
                                                              "fresh-driver.log", "incremental.log"})
                    if keep:
                        exported += member.size
                        require(exported <= MAX_EXPORT, "Original evidence exceeds bounded export budget")
                    digest = hashlib.sha256()
                    target = destination / name
                    if keep:
                        target.parent.mkdir(parents=True, exist_ok=True)
                    with tar.extractfile(member) as source:
                        sink = target.open("xb") if keep else None
                        try:
                            for block in iter(lambda: source.read(1024 * 1024), b""):
                                digest.update(block)
                                if sink:
                                    sink.write(block)
                        finally:
                            if sink:
                                sink.close()
                    observed[name] = digest.hexdigest()
                    if keep:
                        retained[name] = digest.hexdigest()
                    if name == "checkpoint.json":
                        metadata = parse(target.read_bytes())
                        require(metadata["schema"] == SCHEMA, "Wrong original checkpoint schema")
                        require(isinstance(metadata["files_sha256"], dict) and all(
                            isinstance(n, str) and n.startswith(("cache/", "runs/"))
                            and isinstance(h, str) and HEX64.fullmatch(h)
                            for n, h in metadata["files_sha256"].items()), "Malformed original file inventory")
                    else:
                        require(observed[name] == metadata["files_sha256"][name], "Original member digest differs")
            while reader.read(1024 * 1024):
                pass
            require(reader.digest.hexdigest() == fields[0], "Original compressed checkpoint digest differs")
        require(set(observed) == {"checkpoint.json", *metadata["files_sha256"]}, "Incomplete checkpoint inventory")
        return metadata, observed, retained, fields[0], total, exported


def check_receipts(control, metadata, observed, evidence, roots):
    require(metadata["source_commit"] == control["checked_commit"], "Checkpoint checked source differs")
    producer = metadata["producer"]
    require(producer["GITHUB_REPOSITORY"] == REPO and producer["GITHUB_EVENT_NAME"] == "pull_request"
            and producer["GITHUB_RUN_ID"] == str(control["run_id"])
            and producer["GITHUB_RUN_ATTEMPT"] == str(control["run_attempt"])
            and producer["GITHUB_SHA"] == control["checked_commit"], "Checkpoint producer pins differ")
    workflow_sha = producer["GITHUB_WORKFLOW_SHA"]
    require(isinstance(workflow_sha, str) and HEX40.fullmatch(workflow_sha), "Missing actual workflow revision")
    workflow = api(f'repos/{REPO}/contents/{control["workflow"]}?ref={workflow_sha}',
                   evidence / "provider" / "actual-workflow.json")
    require(workflow.get("encoding") == "base64" and
            hashlib.sha256(base64.b64decode(workflow["content"])).hexdigest() ==
            control["producer_files_sha256"][control["workflow"]], "Actual producer workflow differs")
    require(metadata["identity"]["configuration"] == {p: control["producer_files_sha256"][p]
            for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")},
            "Original compiler configuration differs")
    runs = list((evidence / "runs").iterdir())
    require(len(runs) == 1 and runs[0].is_dir(), "Expected exactly the original latest run")
    directory = runs[0]
    plan, summary, strict, inherited = [parse((directory / name).read_bytes()) for name in
                                       ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")]
    require(plan["schema"] == SCHEMA and plan["source_commit"] == control["checked_commit"]
            and plan["action"] == ACTION and plan["roots"] == roots and plan["audits"] == [AUDIT]
            and plan["whole_project"] is False and plan["source_sha256"] == control["source_sha256"],
            "Original strict plan differs from the reviewed contribution")
    require(summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0
            and summary["plan"] == plan and summary["identity"] == metadata["identity"], "Original summary failed")
    require(strict["audits"] == [AUDIT] and len(strict["records"]) == len(roots)
            and {r["module"] for r in strict["records"]} == set(roots), "Strict record inventory differs")
    compiler = metadata["identity"]["compiler_sha256"]
    relative = directory.relative_to(evidence).as_posix()
    for record in strict["records"]:
        module = record["module"]
        require(record["status"] == "passed" and record["exit_code"] == 0 and record["inputs_stable"] is True
                and record["source_sha256"] == control["source_sha256"][module]
                and record["compiler_sha256"] == compiler, f"Original fresh record did not pass: {module}")
        require("-DwarningAsError=true" in record["compiler_command"] and "-j1" in record["compiler_command"],
                "Original fresh compiler flags differ")
        require(observed[f"{relative}/logs/{module}.log"] == record["log_sha256"], "Original strict log differs")
        require(record["outputs_sha256"], "Missing original fresh outputs")
        for path, digest in record["outputs_sha256"].items():
            require(observed.get(f"{relative}/{path}") == digest, "Original fresh output digest differs")
    require(inherited["owned_roots"] == roots and inherited["inputs_stable"] is True,
            "Original dependency inheritance did not remain stable")
    audit = (directory / "logs" / (AUDIT + ".log")).read_text()
    summaries = re.findall(r"DISC_PHYSICAL_NORMALIZATION_SUMMARY (\{[^\n]+\})", audit)
    require(len(summaries) == 1, "Missing or repeated original exhaustive audit summary")
    result = parse(summaries[0])
    require(result["origins"] == 16 and result["required_public"] == 158
            and set(result["distinct_axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
            "Original exhaustive audit summary differs")
    return result


def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and
            os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Use only the reviewed evidence branch")
    require(not OUTPUT.exists(), "Evidence output already exists")
    control = parse(CONTROL.read_bytes())
    roots = check_control(control)
    bundle = OUTPUT / "evidence"
    run, artifact = authenticate(control, bundle / "provider")
    with tempfile.TemporaryDirectory(prefix="disc-normalization-original-") as temporary:
        outer = Path(temporary) / "original.zip"
        with outer.open("xb") as sink:
            subprocess.run(["gh", "api", "--method", "GET",
                            f'repos/{REPO}/actions/artifacts/{control["artifact_id"]}/zip'], stdout=sink, check=True)
        require(outer.stat().st_size == control["artifact_bytes"] and sha(outer) == control["artifact_sha256"],
                "Original ZIP bytes differ from authenticated provider pins")
        metadata, observed, retained, checkpoint_sha, total, exported = extract_checkpoint(outer, bundle, roots)
    audit = check_receipts(control, metadata, observed, bundle, roots)
    save_json(bundle / "request.json", control)
    save_json(bundle / "extraction.json", {
        "status": "original-evidence-exported-for-independent-review", "action": ACTION,
        "run_id": run["id"], "run_attempt": run["run_attempt"], "proof_head": control["proof_head"],
        "checked_commit": control["checked_commit"], "artifact_id": artifact["id"],
        "artifact_sha256": control["artifact_sha256"], "checkpoint_sha256": checkpoint_sha,
        "streamed_members": len(observed), "streamed_bytes": total, "exported_bytes": exported,
        "original_files_sha256": retained, "original_audit_summary": audit,
        "extractor_sha256": sha(__file__), "acceptance": "none-independent-mathematical-and-evidence-review-required"})
    archive = OUTPUT / "evidence.tar.gz"
    with tarfile.open(archive, "w:gz", compresslevel=6) as target:
        target.add(bundle, arcname="evidence")
    (OUTPUT / "evidence.sha256").write_text(sha(archive) + "  evidence.tar.gz\n")
    print(json.dumps({"status": "evidence-exported", "archive_bytes": archive.stat().st_size,
                      "archive_sha256": sha(archive), "original_audit_summary": audit}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"Evidence extraction rejected: {error}", file=sys.stderr)
        raise
