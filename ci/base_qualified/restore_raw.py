#!/usr/bin/env python3
"""Authenticate the original full checkpoint; expose only frozen dependencies.

This phase does not certify the dependency namespace. Inherited bytes stay in
quarantine and are hardlinked into an owned logical workspace only after every
archive member has matched the authenticated complete inventory. No Lake trace
or cache success marker is manufactured.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import tarfile
import zipfile
import checkpoint_transport as transport
from ci_common import BASE, REPO, BUILD, EVIDENCE, SPEC, guard, require, sha, write_json

SMALL_ARTIFACT = 16086017591
SMALL_BYTES = 45448753
SMALL_SHA = "d70d503a29bee55592184692320e661bffa09c86c0e830e502478a87a0eb7ef5"


def provider(qualification):
    endpoint = "repos/" + SPEC["repository"]
    raw, run = transport.gh_json(f"{endpoint}/actions/runs/{transport.PRODUCER_RUN}/attempts/{transport.PRODUCER_ATTEMPT}")
    require(run["id"] == transport.PRODUCER_RUN and run["run_attempt"] == transport.PRODUCER_ATTEMPT
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["event"] == "push" and run["head_sha"] == transport.PRODUCER_HEAD
            and run["head_branch"] == transport.PRODUCER_BRANCH and run["path"] == transport.PRODUCER_WORKFLOW
            and run["repository"]["full_name"] == SPEC["repository"]
            and run["head_repository"]["full_name"] == SPEC["repository"], "Original producer identity differs")
    (qualification / "producer-run.json").write_bytes(raw)
    raw, job = transport.gh_json(f"{endpoint}/actions/jobs/{transport.PRODUCER_JOB}")
    require(job["id"] == transport.PRODUCER_JOB and job["run_id"] == transport.PRODUCER_RUN
            and job["status"] == "completed" and job["conclusion"] == "success", "Producer job differs")
    (qualification / "producer-job.json").write_bytes(raw)
    for identifier, size, digest, filename in (
        (transport.ARTIFACT_ID, transport.ZIP_BYTES, transport.ZIP_SHA256, "producer-artifact.json"),
        (SMALL_ARTIFACT, SMALL_BYTES, SMALL_SHA, "producer-small-evidence-artifact.json"),
    ):
        raw, artifact = transport.gh_json(f"{endpoint}/actions/artifacts/{identifier}")
        require(artifact["id"] == identifier and artifact["expired"] is False
                and artifact["size_in_bytes"] == size and artifact["digest"] == "sha256:" + digest,
                "Original provider artifact metadata differs")
        arun = artifact["workflow_run"]
        require(arun["id"] == transport.PRODUCER_RUN and arun["head_sha"] == transport.PRODUCER_HEAD
                and arun["head_branch"] == transport.PRODUCER_BRANCH
                and arun["repository_id"] == arun["head_repository_id"] == run["repository"]["id"],
                "Artifact producer/repository binding differs")
        if identifier == transport.ARTIFACT_ID:
            require(artifact["name"] == transport.ARTIFACT_NAME, "Checkpoint artifact name differs")
        (qualification / filename).write_bytes(raw)


def selected_files(inventory):
    dependencies = set(SPEC["dependencies"])
    present = dependencies & set(inventory["accepted_modules"])
    missing = dependencies - present
    require(missing <= set(SPEC["source_replay"]["mandatory"]), "Unplanned missing dependency outside mandatory replay")
    require(not dependencies & set(SPEC["targets"]), "Owned proof root requested from checkpoint")
    files = {"build/ci-cache-pin.json"}
    for module in present:
        files.update(transport.module_files(module))
    prefix = "build/receipts/history/"
    for name in inventory["files"]:
        if name.startswith(prefix):
            leaf = name[len(prefix):]
            # History filename = module + '.' + SHA256 + '.json' or '.log'.
            bits = leaf.rsplit(".", 2)
            if len(bits) == 3 and bits[0] in present:
                files.add(name)
    require(files <= set(inventory["files"]), "Selected dependency has incomplete raw physical inventory")
    return sorted(present), sorted(missing), files


def stream_verified(archive, inventory_bytes, inventory, chosen, quarantine):
    seen, selected = set(), {}
    with tarfile.open(archive, "r|gz") as tar:
        for member in tar:
            name = transport.canonical(member.name)
            require(member.isfile() and not member.issym() and not member.islnk()
                    and not member.sparse and not any("sparse" in key.lower() for key in member.pax_headers)
                    and name not in seen, "Nonregular, sparse, linked or duplicate checkpoint member")
            seen.add(name)
            if name == "inventory.json":
                require(member.size == len(inventory_bytes), "Trailing inventory size differs")
                raw = tar.extractfile(member).read()
                require(raw == inventory_bytes, "Trailing inventory bytes differ")
                continue
            require(name in inventory["files"], "Uninventoried checkpoint member")
            expected = inventory["files"][name]
            require(member.size == expected["bytes"], "Checkpoint member length differs")
            target = transport.safe_new_file(quarantine, name) if name in chosen else None
            output = target.open("xb") if target is not None else None
            total, digest = 0, hashlib.sha256()
            try:
                with tar.extractfile(member) as source:
                    for block in iter(lambda: source.read(1024 * 1024), b""):
                        total += len(block)
                        require(total <= expected["bytes"], "Checkpoint member exceeded bound")
                        digest.update(block)
                        if output is not None:
                            output.write(block)
            finally:
                if output is not None:
                    output.close()
            require(total == expected["bytes"] and digest.hexdigest() == expected["sha256"],
                    "Checkpoint member hash differs: " + name)
            if target is not None:
                selected[name] = expected
    require(seen == set(inventory["files"]) | {"inventory.json"}, "Incomplete full checkpoint stream")
    require(set(selected) == chosen, "Incomplete selected checkpoint stream")
    marker = transport.read_json((quarantine / "build/ci-cache-pin.json").read_bytes())
    require(marker == transport.MARKER, "Actual checkpoint marker differs")
    return selected


def main():
    guard()
    qualification = EVIDENCE / "raw-checkpoint"
    qualification.mkdir()
    work = BASE / "raw-download"
    work.mkdir()
    quarantine = BASE / "raw-quarantine"
    quarantine.mkdir()
    provider(qualification)
    endpoint = "repos/" + SPEC["repository"] + "/actions/artifacts/"
    archive = work / "checkpoint.zip"
    transport.download(endpoint + str(transport.ARTIFACT_ID) + "/zip", archive,
                       transport.ZIP_BYTES, transport.ZIP_SHA256)
    inner, inventory_bytes, inventory = transport.unwrap_checkpoint(archive, work, qualification)
    transport.validate_inventory(inventory)
    archive.unlink()
    present, missing, chosen = selected_files(inventory)
    selected = stream_verified(inner, inventory_bytes, inventory, chosen, quarantine)
    inner.unlink()
    # Preserve all raw receipts/logs/history at their exact old logical paths;
    # later fresh receipts use separate directories and never replace them.
    for name in sorted(selected):
        if name == "build/ci-cache-pin.json":
            continue
        source = quarantine / name
        target = BASE / name
        require(not target.exists() and not target.is_symlink(), "Refusing to overwrite active namespace output")
        target.parent.mkdir(parents=True, exist_ok=True)
        require(not any(p.is_symlink() for p in target.parents if p == BASE or BASE in p.parents),
                "Linked active namespace parent")
        os.link(source, target)
    small = work / "small-evidence.zip"
    transport.download(endpoint + str(SMALL_ARTIFACT) + "/zip", small, SMALL_BYTES, SMALL_SHA)
    names = ("ci-bootstrap/external-artifacts.json", "ci-bootstrap/source-config-after.json",
             "ci-bootstrap/provenance.json", "transitive-source-replay-policy.json")
    with zipfile.ZipFile(small) as archive:
        for name in names:
            matching = [item for item in archive.infolist() if item.filename == name]
            require(len(matching) == 1 and matching[0].file_size <= 64 * 1024 * 1024,
                    "Missing, duplicate or oversized original external qualification file")
            target = qualification / ("original-" + name.replace("/", "-"))
            target.write_bytes(archive.read(name))
    small.unlink()
    require(sha(qualification / "original-transitive-source-replay-policy.json")
            == SPEC["source_replay"]["policy_sha256"], "Original checkpoint source replay policy differs")
    write_json(qualification / "selected-physical-files.json", selected)
    write_json(EVIDENCE / "raw-restoration.json", {"schema": "f409-raw-restoration/v1",
               "source_commit": SPEC["source_commit"], "producer": transport.ARCHIVE,
               "outer_zip_sha256": transport.ZIP_SHA256, "outer_zip_bytes": transport.ZIP_BYTES,
               "selected_modules": present, "missing_modules": missing,
               "selected_inventory_sha256": sha(qualification / "selected-physical-files.json"),
               "original_inventory_sha256": transport.INVENTORY_SHA256,
               "active_namespace": str(REPO / ".lake/build/lib/lean"),
               "owned_roots_excluded": SPEC["targets"], "status": "authenticated-bytes-awaiting-namespace-qualification",
               "acceptance": "No cache adoption, Lake build, or mathematical acceptance"})
    print(f"Authenticated {len(present)} dependency records; {len(missing)} frozen fresh dependencies remain", flush=True)


if __name__ == "__main__":
    main()
