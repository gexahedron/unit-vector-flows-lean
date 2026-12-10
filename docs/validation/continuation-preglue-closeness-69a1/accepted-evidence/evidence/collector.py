#!/usr/bin/env python3
"""Read-only recovery of one pinned standard-CI checkpoint into bounded evidence.

No checkpoint code is executed; every archive member is hashed before evidence
is published. This collector does not compile Lean or accept any mathematical
claim. The original source, commands, receipts, logs, inherited input inventory
and all owned output facets are retained without rewriting their contents.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import tarfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
WORKFLOW = ".github/workflows/lean-ci.yml"
PREFIX = "JainFirst.Unconditional.ContinuationPreglueCloseness."
CONTRIBUTION = "ci/lean/contributions/continuation-preglue-closeness-20261210-69a1.json"
ACTION = "continuation-maps--breaking-preglue-closeness"
ABI = "46bc52e7df9951794fac271d46a5013a"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
MAX_EVIDENCE = 512 * 1024**2
MAX_ARCHIVE = 16 * 1024**3
MAX_UNPACKED = 64 * 1024**3


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def api(endpoint, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("xb") as output:
        subprocess.run(["gh", "api", "--method", "GET", endpoint], stdout=output, check=True)
    return json.loads(destination.read_text())


def safe(name):
    p = PurePosixPath(name)
    return bool(name) and not p.is_absolute() and ".." not in p.parts and "\\" not in name and p.as_posix() == name


def copy_verified(source, target, expected):
    require(source.is_file() and not source.is_symlink(), "Nonregular evidence source")
    require(sha(source) == expected, "Evidence source hash changed")
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
    require(sha(source) == sha(target) == expected, "Evidence changed during copy")


def unpack_checkpoint(archive, output, pin, source, specification):
    evidence = output / "evidence"
    evidence.mkdir()
    observed, metadata, total, selected_bytes = set(), None, 0, 0
    expected = None
    with tarfile.open(archive, "r|gz") as tar:
        for member in tar:
            name = member.name
            require(member.isfile() and safe(name) and name not in observed, "Invalid or duplicate checkpoint member")
            observed.add(name)
            total += member.size
            require(total <= MAX_UNPACKED, "Checkpoint exceeds unpacked bound")
            if metadata is None:
                require(name == "checkpoint.json" and member.size <= 64 * 1024**2, "Missing first bounded marker")
                raw = tar.extractfile(member).read()
                metadata = json.loads(raw)
                (evidence / "checkpoint.json").write_bytes(raw)
                require(metadata.get("schema") == "jain-lean-checkpoint-v1", "Wrong checkpoint schema")
                require(metadata.get("source_commit") == pin["compiled_source"], "Wrong compiled source")
                producer = metadata.get("producer", {})
                require(producer == {
                    "GITHUB_REPOSITORY": REPOSITORY,
                    "GITHUB_RUN_ID": str(pin["run_id"]),
                    "GITHUB_RUN_ATTEMPT": str(pin["attempt"]),
                    "GITHUB_WORKFLOW_SHA": pin["compiled_source"],
                    "GITHUB_EVENT_NAME": pin["event"],
                    "GITHUB_SHA": pin["compiled_source"],
                }, "Checkpoint producer differs from exact run")
                identity = metadata.get("identity", {})
                require(identity.get("platform") == "Linux" and identity.get("architecture") == "x86_64"
                        and identity.get("compiler_sha256") == COMPILER, "Wrong compiler/platform")
                require(hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32] == ABI,
                        "Wrong compiler/configuration ABI")
                for name, digest in identity.get("configuration", {}).items():
                    require(name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
                            and sha(source / name) == digest, "Pinned source configuration differs")
                require(set(identity.get("configuration", {})) == {"lean-toolchain", "lakefile.toml", "lake-manifest.json"},
                        "Incomplete configuration binding")
                expected = metadata.get("files_sha256")
                require(isinstance(expected, dict) and "checkpoint.json" not in expected
                        and len(expected) <= 1000000, "Invalid inventory")
                require(all(safe(k) and re.fullmatch(r"[0-9a-f]{64}", v) for k, v in expected.items()),
                        "Invalid inventory row")
                continue
            require(name in expected and (name.startswith("cache/" + ABI + "/") or name.startswith("runs/")),
                    "Unexpected or out-of-namespace checkpoint member")
            selected = name.startswith("runs/")
            destination = evidence / name
            if selected:
                selected_bytes += member.size
                require(selected_bytes <= MAX_EVIDENCE, "Run evidence exceeds bounded size")
                destination.parent.mkdir(parents=True, exist_ok=True)
            h = hashlib.sha256()
            with tar.extractfile(member) as incoming:
                target = destination.open("xb") if selected else None
                try:
                    copied = 0
                    for block in iter(lambda: incoming.read(1024 * 1024), b""):
                        h.update(block); copied += len(block)
                        if target is not None:
                            target.write(block)
                finally:
                    if target is not None:
                        target.close()
            require(copied == member.size and h.hexdigest() == expected[name], "Checkpoint member corruption")
    require(metadata is not None and observed == set(expected) | {"checkpoint.json"}, "Incomplete checkpoint inventory")
    roots = sorted(specification["roots"] + specification["audits"])
    candidates = []
    for plan_path in (evidence / "runs").glob("*/plan.json"):
        plan = json.loads(plan_path.read_text())
        if plan.get("source_commit") == pin["compiled_source"]:
            require(plan.get("schema") == "jain-lean-checkpoint-v1"
                    and plan.get("roots") == roots and plan.get("audits") == specification["audits"]
                    and plan.get("action") == ACTION and plan.get("whole_project") is False,
                    "Original current-source plan has different scope")
            candidates.append((plan_path.parent, plan))
    require(len(candidates) == 1, "No unique original current-source plan")
    run, plan = candidates[0]
    for module in roots:
        name = module.replace(".", "/") + ".lean"
        require(plan["source_sha256"].get(module) == sha(source / name), "Original plan source differs")
    summary_path = run / "summary.json"
    summary = json.loads(summary_path.read_text()) if summary_path.exists() else {}
    require(not summary or (summary.get("plan") == plan and summary.get("identity") == metadata["identity"]),
            "Original summary/plan/identity disagreement")
    results = run / "strict-results.json"
    if results.exists():
        strict = json.loads(results.read_text())
        require(strict.get("audits") == specification["audits"], "Wrong original audit inventory")
        seen = set()
        for row in strict.get("records", []):
            module = row.get("module")
            require(module in roots and module not in seen, "Unknown/duplicate strict record")
            seen.add(module)
            if row.get("status") == "blocked-by-failed-owned-import":
                continue
            require(row.get("source_sha256") == plan["source_sha256"][module]
                    and row.get("compiler_sha256") == COMPILER, "Strict receipt source/compiler mismatch")
            log = run / "logs" / (module + ".log")
            require(log.is_file() and sha(log) == row.get("log_sha256"), "Original strict log mismatch")
            for name, digest in row.get("outputs_sha256", {}).items():
                require(safe(name) and name.startswith("strict/" + module.replace(".", "/") + ".")
                        and (run / name).is_file() and sha(run / name) == digest, "Missing/corrupt owned output facet")
    return evidence, {
        "status": summary.get("status", "incomplete-no-summary"),
        "selected_run": run.relative_to(evidence).as_posix(),
        "verified_archive_members": len(observed),
        "verified_unpacked_bytes": total,
        "owned_roots": roots,
        "acceptance": "raw compiler evidence only; independent original-contract and executable-evidence review required",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pin", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    pin = json.loads(args.pin.read_text())
    source, output = args.source.resolve(), args.output.resolve()
    require(not output.exists(), "Output already exists")
    output.mkdir(parents=True)
    require(pin.get("schema") == "continuation-preglue-collector-pin-69a1/v1", "Unknown pin schema")
    require(type(pin.get("run_id")) is int and type(pin.get("attempt")) is int and pin["attempt"] > 0,
            "Invalid run/attempt")
    require(pin.get("event") in ("push", "pull_request"), "Unsupported producer event")
    require(all(re.fullmatch(r"[0-9a-f]{40}", pin.get(k, "")) for k in ("head_sha", "compiled_source")),
            "Invalid source pin")
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
    require(actual == pin["compiled_source"], "Source checkout is not the pinned compiler source")
    specification = json.loads((source / CONTRIBUTION).read_text())
    require(specification == pin["contribution"] and specification.get("action") == ACTION,
            "Contribution differs from reviewed scope")
    require(set(specification) == {"action", "roots", "audits"}, "Unexpected contribution fields")
    roots = specification["roots"] + specification["audits"]
    require(roots and len(set(roots)) == len(roots)
            and all(isinstance(m, str) and m.startswith(PREFIX)
                    and re.fullmatch(r"[A-Za-z0-9_.]+", m) for m in roots), "Invalid owned scope")
    provider = output / "provider"
    run = api(f"repos/{REPOSITORY}/actions/runs/{pin['run_id']}/attempts/{pin['attempt']}", provider / "run.json")
    require(all(run.get(k) == v for k, v in {
        "id": pin["run_id"], "run_attempt": pin["attempt"], "head_sha": pin["head_sha"],
        "event": pin["event"], "path": WORKFLOW, "status": "completed",
    }.items()), "Provider run differs from reviewed pin")
    require(run.get("head_repository", {}).get("full_name") == REPOSITORY
            and run.get("repository", {}).get("full_name") == REPOSITORY, "Wrong provider repository")
    listing = api(f"repos/{REPOSITORY}/actions/runs/{pin['run_id']}/artifacts?per_page=100", provider / "artifacts.json")
    require(listing.get("total_count") == len(listing.get("artifacts", [])), "Truncated artifact listing")
    selected = [a for a in listing["artifacts"] if a.get("name") == f"lean-checkpoint-{pin['attempt']}"]
    require(len(selected) == 1, "Checkpoint missing or ambiguous")
    artifact = selected[0]
    require(artifact.get("expired") is False and 0 < artifact.get("size_in_bytes", 0) <= MAX_ARCHIVE
            and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact.get("digest", "")), "Invalid artifact metadata")
    require(artifact.get("workflow_run", {}).get("id") == pin["run_id"]
            and artifact["workflow_run"].get("head_sha") == pin["head_sha"], "Artifact producer mismatch")
    write(provider / "artifact.json", artifact)
    jobs = api(f"repos/{REPOSITORY}/actions/runs/{pin['run_id']}/attempts/{pin['attempt']}/jobs?per_page=100", provider / "jobs.json")
    require(jobs.get("total_count") == len(jobs.get("jobs", [])), "Truncated jobs listing")
    for job in jobs["jobs"]:
        require(job.get("run_id") == pin["run_id"] and job.get("head_sha") == pin["head_sha"], "Job producer mismatch")
        log = provider / ("job-" + str(job["id"]) + ".log")
        with log.open("xb") as stream:
            subprocess.run(["gh", "api", "--allow-escape-sequences", "--method", "GET", f"repos/{REPOSITORY}/actions/jobs/{job['id']}/logs"],
                           stdout=stream, check=True)
        require(log.stat().st_size <= 256 * 1024**2, "Job log exceeds bound")
    download = output / "checkpoint.zip"
    with download.open("xb") as stream:
        subprocess.run(["gh", "api", "--allow-escape-sequences", "--method", "GET", f"repos/{REPOSITORY}/actions/artifacts/{artifact['id']}/zip"],
                       stdout=stream, check=True)
    require(download.stat().st_size == artifact["size_in_bytes"]
            and sha(download) == artifact["digest"].removeprefix("sha256:"), "Outer artifact integrity failure")
    archive = output / "checkpoint.tar.gz"
    with zipfile.ZipFile(download) as zipped:
        infos = zipped.infolist()
        require(len(infos) == 2 and {i.filename for i in infos} == {"checkpoint.tar.gz", "checkpoint.sha256"},
                "Unexpected checkpoint ZIP members")
        require(all(not i.is_dir() and not stat.S_ISLNK(i.external_attr >> 16) for i in infos), "Invalid ZIP member type")
        require(zipped.getinfo("checkpoint.sha256").file_size <= 256, "Oversize checksum")
        checksum = zipped.read("checkpoint.sha256")
        fields = checksum.decode("ascii").split()
        require(len(fields) in (1, 2) and re.fullmatch(r"[0-9a-f]{64}", fields[0])
                and (len(fields) == 1 or fields[1] == "checkpoint.tar.gz"), "Invalid original checksum")
        require(zipped.getinfo("checkpoint.tar.gz").file_size <= MAX_ARCHIVE, "Oversize inner archive")
        with zipped.open("checkpoint.tar.gz") as incoming, archive.open("xb") as outgoing:
            shutil.copyfileobj(incoming, outgoing, 1024 * 1024)
    require(sha(archive) == fields[0], "Inner checkpoint checksum mismatch")
    (provider / "checkpoint.sha256").write_bytes(checksum)
    download.unlink()  # only this verified reproducible transport copy
    evidence, result = unpack_checkpoint(archive, output, pin, source, specification)
    archive.unlink()  # only this verified reproducible transport copy
    for path in provider.iterdir():
        copy_verified(path, evidence / "provider" / path.name, sha(path))
    names = [m.replace(".", "/") + ".lean" for m in roots] + [
        CONTRIBUTION, "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        "tools/lean/ci.py", "tools/lean/lean_gate.py", WORKFLOW,
    ]
    for name in names:
        frozen = subprocess.check_output(["git", "show", pin["compiled_source"] + ":" + name], cwd=source)
        digest = hashlib.sha256(frozen).hexdigest()
        copy_verified(source / name, evidence / "source" / name, digest)
    copy_verified(args.pin, evidence / "collector-pin.json", sha(args.pin))
    copy_verified(Path(__file__), evidence / "collector.py", sha(Path(__file__)))
    inventory = {p.relative_to(evidence).as_posix(): {"sha256": sha(p), "bytes": p.stat().st_size}
                 for p in evidence.rglob("*") if p.is_file()}
    require(sum(v["bytes"] for v in inventory.values()) <= MAX_EVIDENCE, "Complete evidence exceeds bound")
    result.update(schema="continuation-preglue-recovered-evidence-69a1/v1", pin=pin,
                  artifact_id=artifact["id"], artifact_digest=artifact["digest"],
                  checkpoint_sha256=fields[0], files=inventory,
                  borrowed_binaries_included=False, checkpoint_code_executed=False)
    write(evidence / "manifest.json", result)
    print(json.dumps({k: v for k, v in result.items() if k != "files"}, sort_keys=True))


if __name__ == "__main__":
    main()
