#!/usr/bin/env python3
"""Transport sixteen immutable existing dependency outputs; never compile/adopt.

No proof source or cache is modified.  The original full checkpoint ZIP, tar,
inventory, successful receipts, logs and six output hashes are authenticated
before a small selected archive is emitted.  The receiver must still check
its actual compiler, source/import closure and fresh owned roots.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import tarfile
import time
import zipfile

HERE = Path(__file__).resolve().parent
SPEC = json.loads((HERE / "selection.json").read_text())
REPO = "gexahedron/unit-vector-flows-lean"
REPO_ID = 1477884363
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
OWNED = {
    "JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionCompactAttachment",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionNativeZero",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionReadoutAudit",
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    result = hashlib.sha256()
    with Path(path).open("rb") as handle:
        for data in iter(lambda: handle.read(1024 * 1024), b""):
            result.update(data)
    return result.hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def relative(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts
            and str(path) == name and name not in {"", "."},
            "Unsafe or noncanonical relative member: " + name)
    return path


def source_relative(name):
    """Normalize only the documented producer/current source-root prefixes."""
    if "/.lake/packages/" in name:
        return ".lake/packages/" + name.split("/.lake/packages/", 1)[1]
    for marker in ("/unit-vector-flows-lean/", "/jain-session-00296802fa1d/repo/"):
        if marker in name:
            return name.split(marker, 1)[1]
    raise RuntimeError("Unrecognized source binding: " + name)


def check_selection(proof):
    require(SPEC["repository"] == REPO and SPEC["repository_id"] == REPO_ID,
            "Selection repository mismatch")
    modules = SPEC["modules"]
    require(len(modules) == 16 and set(modules) == set(SPEC["requested_modules"])
            and not (set(modules) & OWNED), "Selected module set differs")
    current_files = {}
    external_bindings = {}
    for module, item in modules.items():
        q = item["original_receipt"]
        require(q["module"] == module and q["exit_code"] == 0
                and q["stable"] is True and q["all_six_artifacts"] is True,
                "Selected receipt is not successful and stable: " + module)
        require(q["source_and_imports_before"] == q["source_and_imports_after"],
                "Receipt input snapshots differ: " + module)
        require(q["compilerDistribution"]["lean_binary_sha256"] == item["compiler_sha256"]
                and item["compiler_sha256"] ==
                "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
                "Compiler receipt binding differs")
        require(q["log_sha256"] == item["log_sha256"], "Log receipt binding differs")
        stem = module.replace(".", "/")
        expected = {"project-artifacts/" + stem + part: item["artifacts"][
            "project-artifacts/" + stem + part] for part in PARTS}
        require(expected == item["artifacts"], "Expected six-part selection differs")
        artifacts = q["artifacts"]
        require(len(artifacts) == 6, "Receipt six-part output count differs")
        for part in PARTS:
            matches = [value for path, value in artifacts.items()
                       if path.endswith("/.lake/build/lib/lean/" + stem + part)]
            require(matches == [expected["project-artifacts/" + stem + part]],
                    "Output receipt binding differs: " + module + part)
        normalized = {}
        for old, digest in q["source_and_imports_after"].items():
            if old.endswith(".lean") or old.endswith(("/lean-toolchain", "/lakefile.toml", "/lake-manifest.json")):
                rel = source_relative(old)
                require(rel not in normalized or normalized[rel] == digest,
                        "Ambiguous original source binding")
                normalized[rel] = digest
        for current, digest in item["current_source_hashes"].items():
            rel = source_relative(current)
            relative(rel)
            require(normalized.get(rel) == digest, "Current/receipt source binding differs: " + rel)
            if rel.startswith(".lake/packages/"):
                external_bindings[rel] = digest
            else:
                require(sha(proof / rel) == digest, "Pinned project source/configuration differs: " + rel)
                current_files[rel] = digest
        require(normalized == {source_relative(path): digest for path, digest
                               in item["current_source_hashes"].items()},
                "Selected source/configuration bindings are incomplete: " + module)
    return current_files, external_bindings


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", "repos/" + REPO + "/" + path], text=True))


def download_checkpoint(archive):
    """Retry only temporary transport failures; every success still needs its hash."""
    command = ["gh", "api", "repos/" + REPO + "/actions/artifacts/"
               + str(SPEC["artifact_id"]) + "/zip"]
    for attempt in range(1, 5):
        try:
            with archive.open("wb") as output:
                result = subprocess.run(command, stdout=output, stderr=subprocess.PIPE, timeout=300)
            if result.returncode == 0:
                return
            error = result.stderr.decode("utf-8", errors="replace")
            status = re.search(r"HTTP (\d{3})\b", error)
            retryable = (status is not None and (status.group(1) in {"408", "429"}
                         or status.group(1).startswith("5")))
            retryable = retryable or (status is None and bool(re.search(
                r"EOF|connection reset|TLS handshake timeout|i/o timeout|context deadline exceeded",
                error, flags=re.IGNORECASE)))
            reason = "HTTP " + status.group(1) if status else "transport failure"
        except subprocess.TimeoutExpired:
            retryable = True
            reason = "300 second timeout"
        require(retryable and attempt < 4,
                "Original checkpoint download failed on attempt " + str(attempt) + ": " + reason)
        archive.unlink(missing_ok=True)
        print("Retrying original checkpoint download after " + reason
              + "; completed attempt " + str(attempt), flush=True)
        time.sleep(2 ** attempt)


def verify_external_sources(proof, bindings, meta):
    """Check both package source files at the revisions in the pinned manifest."""
    packages = {p["name"]: p for p in json.loads((proof / "lake-manifest.json").read_text())["packages"]}
    verified = {}
    for path, digest in bindings.items():
        parts = relative(path).parts
        require(parts[:2] == (".lake", "packages") and len(parts) > 3,
                "Unexpected package source path")
        package = packages[parts[2]]
        require(package["type"] == "git" and package.get("subDir") is None,
                "Unsupported locked package")
        match = re.fullmatch(r"https://github.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+?)(?:\.git)?",
                             package["url"])
        require(match is not None and re.fullmatch(r"[0-9a-f]{40}", package["rev"]),
                "Package source is not an immutable GitHub revision")
        repository = match.group(1)
        source = "/".join(parts[3:])
        raw = json.loads(subprocess.check_output([
            "gh", "api", "repos/" + repository + "/contents/" + source + "?ref=" + package["rev"]
        ], text=True))
        require(raw["type"] == "file" and raw["encoding"] == "base64"
                and raw["path"] == source, "Unexpected locked package content response")
        content = base64.b64decode(raw["content"])
        require(hashlib.sha256(content).hexdigest() == digest,
                "Locked external source differs: " + path)
        destination = meta / "locked-package-sources" / Path(*parts[2:])
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(content)
        verified[path] = {"sha256": digest, "repository": repository,
                          "revision": package["rev"], "git_blob_sha": raw["sha"]}
    return verified


def runtime_guard():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    require(os.environ["GITHUB_REPOSITORY"] == REPO and event["repository"]["id"] == REPO_ID,
            "Unexpected helper repository")
    head = event["pull_request"]["head"]
    require(head["repo"]["full_name"] == REPO and head["ref"] == SPEC["helper_branch"],
            "Unexpected helper branch")
    helper = HERE.parents[2]
    require(subprocess.check_output(["git", "-C", str(helper), "rev-parse", "HEAD"],
                                   text=True).strip() == head["sha"], "Helper checkout is not exact head")
    workflow_sha = os.environ["TRANSPORT_WORKFLOW_SHA"]
    executed = api("contents/" + SPEC["helper_workflow_path"] + "?ref=" + workflow_sha)
    workflow_bytes = base64.b64decode(executed["content"])
    require(hashlib.sha256(workflow_bytes).hexdigest() == sha(helper / SPEC["helper_workflow_path"]),
            "Actually executed workflow bytes differ from reviewed helper")
    return {"head_sha": head["sha"], "workflow_sha": workflow_sha,
            "workflow_sha256": hashlib.sha256(workflow_bytes).hexdigest(),
            "script_sha256": sha(__file__), "selection_sha256": sha(HERE / "selection.json"),
            "run_id": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--proof-dir", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check-selection", action="store_true")
    args = parser.parse_args()
    proof = args.proof_dir.resolve()
    project_bindings, external_bindings = check_selection(proof)
    if args.check_selection:
        print(json.dumps({"selected_modules": 16, "checked_project_sources": len(project_bindings),
                          "retained_external_source_bindings": len(external_bindings)}))
        return
    require(args.output is not None, "Missing output directory")
    run_identity = runtime_guard()
    require(subprocess.check_output(["git", "-C", str(proof), "rev-parse", "HEAD"], text=True).strip()
            == SPEC["source_check_commit"], "Pinned source checkout differs")
    out = args.output.resolve()
    require(not out.exists(), "Refusing an existing output directory")
    work = out.parent / "relative-readout-transport-private"
    require(not work.exists(), "Refusing existing transport work directory")
    work.mkdir(parents=True)
    payload = work / "selected"
    payload.mkdir()
    meta = payload / "metadata"
    meta.mkdir()
    verified_external = verify_external_sources(proof, external_bindings, meta)
    provider = api("actions/artifacts/" + str(SPEC["artifact_id"]))
    producer = api("actions/runs/" + str(SPEC["run_id"]))
    require(provider["id"] == SPEC["artifact_id"] and not provider["expired"]
            and provider["size_in_bytes"] == SPEC["provider_size_bytes"]
            and provider["digest"] == "sha256:" + SPEC["provider_sha256"]
            and provider["workflow_run"]["id"] == SPEC["run_id"]
            and provider["workflow_run"]["head_sha"] == SPEC["producer_workflow_sha"]
            and provider["workflow_run"]["repository_id"] == REPO_ID,
            "Original checkpoint provider mismatch")
    require(producer["id"] == SPEC["run_id"] and producer["run_attempt"] == SPEC["attempt"]
            and producer["head_sha"] == SPEC["producer_workflow_sha"]
            and producer["status"] == "completed" and producer["conclusion"] == "success"
            and producer["repository"]["id"] == REPO_ID, "Original producer mismatch")
    write_json(meta / "provider.json", provider)
    write_json(meta / "producer-run.json", producer)
    shutil.copyfile(HERE / "selection.json", meta / "selection.json")
    archive = work / "original.zip"
    download_checkpoint(archive)
    require(archive.stat().st_size == SPEC["provider_size_bytes"]
            and sha(archive) == SPEC["provider_sha256"], "Original ZIP bytes differ")
    zip_names = {"archive.json", "inventory.json", "project-checkpoint.tar.gz"}
    with zipfile.ZipFile(archive) as source:
        members = source.infolist()
        require(len(members) == 3 and {m.filename for m in members} == zip_names,
                "Original ZIP member set differs")
        for member in members:
            relative(member.filename)
            require(not member.is_dir() and not stat.S_ISLNK(member.external_attr >> 16),
                    "Unsafe ZIP member type")
            target = work / member.filename
            with source.open(member) as reader, target.open("xb") as output:
                shutil.copyfileobj(reader, output, length=1024 * 1024)
    invpath = work / "inventory.json"
    tarpath = work / "project-checkpoint.tar.gz"
    require(sha(invpath) == SPEC["inventory_sha256"], "Inventory bytes differ")
    require(tarpath.stat().st_size == SPEC["tar_size_bytes"] and sha(tarpath) == SPEC["tar_sha256"],
            "Original inner tar bytes differ")
    inventory = json.loads(invpath.read_text())
    recorded = json.loads((work / "archive.json").read_text())
    require(recorded["archive_sha256"] == SPEC["tar_sha256"]
            and recorded["archive_bytes"] == SPEC["tar_size_bytes"]
            and recorded["inventory_sha256"] == SPEC["inventory_sha256"]
            and recorded["files"] == len(inventory["files"]) == SPEC["original_file_count"]
            and recorded["modules"] == len(inventory["accepted_modules"]) == SPEC["original_module_count"]
            and recorded["uncompressed_bytes"] == SPEC["original_uncompressed_bytes"]
            and recorded["producer_marker"] == SPEC["producer_marker"], "Archive metadata differs")
    require(inventory["repository"] == REPO
            and inventory["schema"] == "jain-transferable-project-checkpoint/v1"
            and inventory["producer_marker"] == SPEC["producer_marker"]
            and inventory["export"]["head_sha"] == SPEC["producer_workflow_sha"]
            and inventory["export"]["workflow_commit"] == SPEC["producer_executed_workflow_sha"]
            and inventory["export"]["workflow_sha"] == SPEC["producer_executed_workflow_sha"]
            and inventory["export"]["run_id"] == str(SPEC["run_id"])
            and inventory["export"]["run_attempt"] == str(SPEC["attempt"]),
            "Inventory producer identity differs")
    require(inventory["uncompressed_bytes"] == SPEC["original_uncompressed_bytes"]
            and inventory["uncompressed_bytes"] < 4_000_000_000, "Unexpected uncompressed checkpoint size")
    shutil.copyfile(invpath, meta / "original-inventory.json")
    shutil.copyfile(work / "archive.json", meta / "original-archive.json")
    selected = {}
    logical_base = inventory["logical_base"].rstrip("/") + "/"

    def select(original, target, digest):
        relative(original)
        relative(target)
        require(original in inventory["files"] and inventory["files"][original]["sha256"] == digest,
                "Selected file differs from authenticated inventory: " + original)
        require(original not in selected, "Duplicate selected input")
        selected[original] = {"target": target, "sha256": digest,
                              "bytes": inventory["files"][original]["bytes"]}

    marker_rel = "build/ci-cache-pin.json"
    select(marker_rel, "metadata/original-ci-cache-pin.json", inventory["files"][marker_rel]["sha256"])
    for module, item in SPEC["modules"].items():
        q = item["original_receipt"]
        accepted = inventory["accepted_modules"][module]
        require(accepted["source_and_imports"] == q["source_and_imports_after"],
                "Inventory/receipt source-import snapshots differ")
        receipt_rel = accepted["receipt"]
        select(receipt_rel, "receipts/" + module + ".json", inventory["files"][receipt_rel]["sha256"])
        log_rel = str(PurePosixPath(receipt_rel).parent.parent / "logs" / (module + ".log"))
        select(log_rel, "logs/" + module + ".log", item["log_sha256"])
        for old, digest in q["artifacts"].items():
            require(old.startswith(logical_base), "Output outside original logical base")
            original = old[len(logical_base):]
            marker = "unit-vector-flows-lean/.lake/build/lib/lean/"
            require(original.startswith(marker), "Unexpected original output prefix")
            select(original, "artifacts/" + original[len(marker):], digest)
        if "memoryRetry" in q:
            for label, h in q["memoryRetry"]["history"].items():
                require(h["path"].startswith(logical_base), "History outside original base")
                select(h["path"][len(logical_base):], "history/" + module + "/" + label, h["sha256"])
    require(sum(v["bytes"] for v in selected.values()) < 400_000_000,
            "Selected output exceeds bounded transport limit")
    seen = set()
    total = 0
    appended_inventory = False
    with tarfile.open(tarpath, mode="r|gz") as source:
        for member in source:
            relative(member.name)
            require(member.isfile() and not appended_inventory, "Unsafe tar type or member after inventory")
            if member.name == "inventory.json":
                require(seen == set(inventory["files"]) and member.size == invpath.stat().st_size,
                        "Unexpected final inventory")
                reader = source.extractfile(member)
                require(hashlib.sha256(reader.read()).hexdigest() == SPEC["inventory_sha256"],
                        "Final inventory bytes differ")
                appended_inventory = True
                continue
            require(member.name not in seen and member.name in inventory["files"],
                    "Duplicate or unlisted tar member")
            entry = inventory["files"][member.name]
            require(member.size == entry["bytes"], "Tar member size differs")
            digest = hashlib.sha256()
            target = None
            output = None
            if member.name in selected:
                target = payload / selected[member.name]["target"]
                target.parent.mkdir(parents=True, exist_ok=True)
                require(target.resolve().is_relative_to(payload.resolve()), "Selected target escaped")
                output = target.open("xb")
            try:
                with source.extractfile(member) as reader:
                    for block in iter(lambda: reader.read(1024 * 1024), b""):
                        digest.update(block)
                        if output is not None:
                            output.write(block)
            finally:
                if output is not None:
                    output.close()
            require(digest.hexdigest() == entry["sha256"], "Tar member digest differs: " + member.name)
            seen.add(member.name)
            total += member.size
    require(seen == set(inventory["files"]) and total == inventory["uncompressed_bytes"]
            and appended_inventory, "Incomplete original archive verification")
    require(json.loads((meta / "original-ci-cache-pin.json").read_text()) == SPEC["producer_marker"],
            "Original checkpoint marker differs from its export")
    for module, item in SPEC["modules"].items():
        require(json.loads((payload / "receipts" / (module + ".json")).read_text())
                == item["original_receipt"], "Actual selected receipt differs from expected receipt")
    report = {"schema": "jain-selected-dependency-transport/v1", "repository": REPO,
              "helper": run_identity, "original_artifact_id": SPEC["artifact_id"],
              "original_provider_sha256": SPEC["provider_sha256"],
              "original_tar_sha256": SPEC["tar_sha256"],
              "original_inventory_sha256": SPEC["inventory_sha256"],
              "verified_original_members": len(seen), "verified_original_bytes": total,
              "selected_modules": sorted(SPEC["modules"]), "selected_files": selected,
              "checked_pinned_project_sources": project_bindings,
              "checked_locked_external_sources": verified_external,
              "scope": "Transport only. No compiler invocation, cache adoption, source modification or proof-status credit. Receiver must validate its actual compiler and complete source/import closure, including external source bindings, before reuse; all owned roots remain fresh."}
    write_json(meta / "transport-report.json", report)
    output_files = {}
    for path in sorted(payload.rglob("*")):
        if path.is_file():
            require(not path.is_symlink(), "Unexpected output link")
            output_files[str(path.relative_to(payload))] = {"bytes": path.stat().st_size, "sha256": sha(path)}
    write_json(payload / "manifest.json", {"files": output_files, "scope": report["scope"]})
    out.mkdir()
    selected_tar = out / "selected-dependencies.tar.gz"
    with tarfile.open(selected_tar, "w:gz", compresslevel=3, format=tarfile.PAX_FORMAT) as target:
        for path in sorted(payload.rglob("*")):
            if path.is_file():
                target.add(path, arcname=str(path.relative_to(payload)), recursive=False)
    require(selected_tar.stat().st_size < 450_000_000, "Selected archive exceeds connector limit reserve")
    write_json(out / "selected-archive.json", {"archive_sha256": sha(selected_tar),
               "archive_bytes": selected_tar.stat().st_size, "modules": 16,
               "files": len(output_files) + 1, "helper": run_identity,
               "original_artifact_id": SPEC["artifact_id"], "scope": report["scope"]})
    runtime_guard()
    print(json.dumps(json.loads((out / "selected-archive.json").read_text()), sort_keys=True))


if __name__ == "__main__":
    main()
