#!/usr/bin/env python3
"""Read-only, exact-provider verification of the homotopy end-preglue packet.

This checker does not run artifact code, install Lean, alter the blueprint, or
accept mathematical meaning. It preserves complete original bytes and checks
the actual producer's strict receipts and lossless exhaustive audit records.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import time
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/homotopy-end-breaking-preglue-20261210-158e49"
PROOF_REFERENCE = "90e364f43d938edcbd035589af703c1e8cdfa237"
BASE = "d855dd8be64e623de20c7cb925f95946f21bb452"
ACTION = "continuation-homotopies--end-breaking-preglue"
PREFIX = "JainFirst.Unconditional.HomotopyEndBreakingPreglue."
OLD_PREFIX = "JainFirst.Unconditional.ContinuationBreakingPreglue."
ORIGINS = [PREFIX + "Generic", PREFIX + "Main"]
AUDIT = PREFIX + "Audit"
ROOTS = sorted(ORIGINS + [AUDIT])
SPEC = "ci/lean/contributions/homotopy-end-breaking-preglue-20261210-158e49.json"
EXPECTED = {"action": ACTION, "roots": ORIGINS, "audits": [AUDIT]}
PRODUCER_WORKFLOW = ".github/workflows/homotopy-end-preglue-check-158e49.yml"
PRODUCER_HELPER = "tools/lean/homotopy_end_preglue_evidence_158e49.py"
HELPER = "tools/lean/homotopy_end_preglue_receive_158e49.py"
WORKFLOW = ".github/workflows/homotopy-end-preglue-review-158e49.yml"
REQUEST = "ci/lean/homotopy-end-preglue-review-158e49.json"
OUT = Path(".homotopy-end-preglue-review-158e49")
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SOURCE_SHA256 = {
    PREFIX + "Generic": "3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488",
    PREFIX + "Main": "4ec011e6be44a8e67c1cdcd329fe98f2b464e768d60627fe80bfea063b15e786",
    AUDIT: "08aa196b4773ca8446a79ef8f7597dfd25e0c5d4470835e62192039425d44909",
}
BOOTSTRAP = "tools/lean/continuation_class_constancy_577a_bootstrap.py"
COMMON_BLOBS = {
    "tools/lean/ci.py": "e54aab6a61d786c96d0ea94301f92240e4296ae5",
    "tools/lean/lean_gate.py": "6ca3bf0ddf9629f721a4c1c494534d33da641d4b",
    BOOTSTRAP: "492d86785840247bb4f86c2d68754046f03de27d",
}
CONTROL_SHA256 = {
    PRODUCER_HELPER: "a9192e948e8717658d38e3a699a63552635e1afa7cdfa6bb2258f78aabed168d",
    PRODUCER_WORKFLOW: "7fe7ff9c568b6fc24c8ca6cab0f82a489e4558ba583755231daf89db52915c55",
}
CONFIGURATION = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
ABI = "46bc52e7df9951794fac271d46a5013a"
MAX_ZIP = 520 * 1024**2
MAX_PACKET = 513 * 1024**2
MAX_JSON = 64 * 1024**2
MAX_NODES = 2000000
PUBLIC = {
    **{PREFIX + n: (ORIGINS[0], k) for n, k in (
        ("NegativeExactTail", "inductive"), ("PositiveExactTail", "inductive"),
        ("negativeBreakingPreglueAtLength_of_tail", "theorem"),
        ("exists_negativeBreakingPreglueAt_of_tail", "theorem"),
        ("positiveBreakingPreglueAtLength_of_tail", "theorem"),
        ("exists_positiveBreakingPreglueAt_of_tail", "theorem"),
        ("NegativeExactTail.mk", "constructor"),
        ("NegativeExactTail.coefficients", "theorem"),
        ("NegativeExactTail.lower_eq", "theorem"), ("NegativeExactTail.upper_eq", "theorem"),
        ("PositiveExactTail.mk", "constructor"),
        ("PositiveExactTail.coefficients", "theorem"),
        ("PositiveExactTail.lower_eq", "theorem"), ("PositiveExactTail.upper_eq", "theorem"))},
    **{PREFIX + n: (ORIGINS[1], k) for n, k in (
        ("lowerTrack_negative_tail", "theorem"), ("lowerTrack_positive_tail", "theorem"),
        ("coordinates", "definition"), ("negativeExactTail", "theorem"),
        ("positiveExactTail", "theorem"),
        ("PaperHomotopyEndBreakingPreglues", "definition"),
        ("paperHomotopyEndBreakingPreglues", "theorem"))},
}
INHERITED = {
    OLD_PREFIX + n: (OLD_PREFIX + "Main", k) for n, k in (
        ("negativeRaw", "definition"), ("negativeBreakingPreglue", "definition"),
        ("NegativeBreakingPreglueAtLength.mk", "constructor"),
        ("NegativeBreakingPreglueAt.mk", "constructor"),
        ("positiveRaw", "definition"), ("positiveBreakingPreglue", "definition"),
        ("PositiveBreakingPreglueAtLength.mk", "constructor"),
        ("PositiveBreakingPreglueAt.mk", "constructor"))
}
INHERITED[OLD_PREFIX + "BreakingPreglues"] = (OLD_PREFIX + "ClassesMoving", "definition")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def blob_sha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(raw):
    def invalid(value):
        raise ValueError("Nonfinite JSON constant: " + value)
    return json.loads(raw, object_pairs_hook=unique_keys, parse_constant=invalid)


def read_json(path):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= MAX_JSON,
            "Missing, linked or oversized JSON file: " + str(path))
    return decode(path.read_bytes())


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n")


def safe_path(name, absolute=False):
    require(isinstance(name, str) and name and "\\" not in name
            and not any(ord(c) < 32 for c in name), "Invalid path")
    path = PurePosixPath(name)
    require(path.is_absolute() == absolute and str(path) == name and ".." not in path.parts,
            "Noncanonical or escaping path: " + name)
    return path


def hex_hash(value, digits=64):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(digits) + "}", value) is not None


def module_path(module):
    return module.replace(".", "/") + ".lean"


def git(*args):
    return subprocess.check_output(["git", *args], stderr=subprocess.PIPE)


def frozen(commit, path):
    return git("show", commit + ":" + path)


def numeric(value):
    return type(value) in (int, float) and math.isfinite(value)


def hosted_guard():
    head = git("rev-parse", "HEAD").decode().strip()
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
            and os.environ.get("GITHUB_SHA") == head, "Wrong exact receiver source context")
    for path in (HELPER, WORKFLOW, REQUEST, *COMMON_BLOBS):
        raw = Path(path).read_bytes()
        require(not Path(path).is_symlink() and raw == frozen(head, path),
                "Receiver working-tree input differs from its commit: " + path)
        if path in COMMON_BLOBS:
            require(blob_sha(raw) == COMMON_BLOBS[path], "Common reader changed: " + path)
    request = read_json(Path(REQUEST))
    require(set(request) == {"schema", "producer_run_id", "producer_attempt", "producer_head",
                            "artifact_id", "artifact_name", "artifact_bytes", "artifact_sha256"}
            and request["schema"] == "homotopy-end-preglue-review-request-158e49/v1",
            "Wrong literal receiver request schema")
    require(all(type(request[k]) is int and request[k] > 0 for k in
                ("producer_run_id", "producer_attempt", "artifact_id", "artifact_bytes"))
            and request["artifact_bytes"] <= MAX_ZIP
            and hex_hash(request["producer_head"], 40) and hex_hash(request["artifact_sha256"]),
            "Incomplete or invalid provider pins")
    require(request["artifact_name"] ==
            f"homotopy-end-preglue-158e49-{request['producer_run_id']}-{request['producer_attempt']}",
            "Artifact name does not bind the exact run and attempt")
    subprocess.run(["git", "merge-base", "--is-ancestor", PROOF_REFERENCE,
                    request["producer_head"]], check=True)
    subprocess.run(["git", "merge-base", "--is-ancestor", request["producer_head"], head], check=True)
    return head, request


def capture_api(endpoint, destination, limit):
    """Only fixed repository GET routes; no mutation or artifact-code execution."""
    destination.parent.mkdir(parents=True, exist_ok=True)
    require(not destination.exists(), "Refusing to overwrite original provider data")
    command = ["gh", "api", "--method", "GET", endpoint]
    with destination.open("xb") as output:
        process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        size = 0
        try:
            while True:
                block = process.stdout.read(1024 * 1024)
                if not block:
                    break
                size += len(block)
                require(size <= limit, "Provider response exceeds its fixed bound")
                output.write(block)
            error = process.stderr.read(64 * 1024)
            require(process.wait(timeout=30) == 0, "GitHub GET failed: " + error.decode(errors="replace"))
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()


def provider(request):
    run_path = OUT / "provider" / "run.json"
    artifact_path = OUT / "provider" / "artifact.json"
    run_id, attempt, artifact_id = (request[k] for k in
                                   ("producer_run_id", "producer_attempt", "artifact_id"))
    capture_api(f"repos/{REPO}/actions/runs/{run_id}/attempts/{attempt}", run_path, MAX_JSON)
    capture_api(f"repos/{REPO}/actions/artifacts/{artifact_id}", artifact_path, MAX_JSON)
    run, artifact = read_json(run_path), read_json(artifact_path)
    require(run["id"] == run_id and run["run_attempt"] == attempt
            and run["head_sha"] == request["producer_head"] and run["head_branch"] == BRANCH
            and run["event"] == "push" and run["path"].split("@", 1)[0] == PRODUCER_WORKFLOW
            and run["repository"]["full_name"] == REPO
            and run["head_repository"]["full_name"] == REPO
            and run["status"] == "completed" and run["conclusion"] == "success",
            "Original exact producer has not successfully completed")
    expected = {"id": artifact_id, "name": request["artifact_name"], "expired": False,
                "size_in_bytes": request["artifact_bytes"],
                "digest": "sha256:" + request["artifact_sha256"]}
    require(all(artifact.get(k) == v for k, v in expected.items())
            and artifact["workflow_run"]["id"] == run_id
            and artifact["workflow_run"]["head_sha"] == request["producer_head"]
            and artifact["workflow_run"]["head_branch"] == BRANCH,
            "Provider artifact differs from independently fixed pins")
    archive = OUT / "original-artifact.zip"
    capture_api(f"repos/{REPO}/actions/artifacts/{artifact_id}/zip", archive, request["artifact_bytes"])
    require(archive.stat().st_size == request["artifact_bytes"]
            and file_sha(archive) == request["artifact_sha256"],
            "Downloaded original ZIP differs from provider size or digest")
    return run, artifact


def packet(request):
    outer = OUT / "original"
    outer.mkdir()
    with zipfile.ZipFile(OUT / "original-artifact.zip") as archive:
        entries = archive.infolist()
        require(len(entries) == 3 and {x.filename for x in entries}
                == {"manifest.json", "evidence.tar.gz", "evidence.sha256"},
                "Missing, additional or duplicate original ZIP members")
        for entry in entries:
            safe_path(entry.filename)
            require(not entry.is_dir() and not (entry.flag_bits & 1)
                    and stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG),
                    "Linked, encrypted or nonregular original ZIP member")
            limit = {"manifest.json": MAX_JSON, "evidence.tar.gz": MAX_ZIP,
                     "evidence.sha256": 256}[entry.filename]
            require(0 <= entry.file_size <= limit, "Expanded ZIP member exceeds its bound")
            with archive.open(entry) as stream, (outer / entry.filename).open("xb") as output:
                size = 0
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    size += len(block)
                    require(size <= entry.file_size, "Expanded ZIP exceeds declared size")
                    output.write(block)
                require(size == entry.file_size, "Truncated ZIP member")
    archive_sha = file_sha(outer / "evidence.tar.gz")
    require((outer / "evidence.sha256").read_text().strip() == archive_sha + "  evidence.tar.gz",
            "Inner archive differs from the original sidecar")
    manifest = read_json(outer / "manifest.json")
    require(manifest["schema"] == "homotopy-end-preglue-scoped-evidence-158e49/v1"
            and manifest["source_commit"] == request["producer_head"]
            and manifest["proof_reference_commit"] == PROOF_REFERENCE
            and manifest["action"] == ACTION and manifest["expected_contribution"] == EXPECTED
            and manifest["run_id"] == str(request["producer_run_id"])
            and manifest["run_attempt"] == str(request["producer_attempt"])
            and manifest["workflow"] == PRODUCER_WORKFLOW
            and manifest["inherited_dependency_bodies_included"] is False,
            "Original packet producer identity, scope or provenance changed")
    declared = manifest["files"]
    require(isinstance(declared, dict) and 1 <= len(declared) <= 256,
            "Invalid exact packet inventory")
    for name, row in declared.items():
        safe_path(name)
        require(set(row) == {"bytes", "sha256"} and type(row["bytes"]) is int
                and 0 <= row["bytes"] <= MAX_PACKET and hex_hash(row["sha256"]),
                "Invalid declared packet member")
    contents = OUT / "packet"
    contents.mkdir()
    observed, total = {}, 0
    with tarfile.open(outer / "evidence.tar.gz", mode="r:gz") as archive:
        for member in archive:
            safe_path(member.name)
            require(member.isfile() and not member.linkname and member.sparse is None
                    and member.name not in observed and member.name in declared
                    and member.size == declared[member.name]["bytes"],
                    "Nonregular, linked, duplicate, hidden or differently sized tar member")
            total += member.size
            require(total <= MAX_PACKET and len(observed) < 256,
                    "Expanded packet exceeds its fixed bound")
            path = contents / member.name
            path.parent.mkdir(parents=True, exist_ok=True)
            stream = archive.extractfile(member)
            require(stream is not None, "Missing regular tar data")
            digest, size = hashlib.sha256(), 0
            with stream, path.open("xb") as output:
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    size += len(block)
                    require(size <= member.size, "Tar member exceeds declared size")
                    digest.update(block)
                    output.write(block)
            require(size == member.size, "Truncated tar data")
            observed[member.name] = {"bytes": size, "sha256": digest.hexdigest()}
        tail = archive.fileobj.read(10241)
        require(len(tail) <= 10240 and not any(tail) and archive.fileobj.read(1) == b"",
                "Trailing hidden tar archive or payload")
    require(observed == declared, "Exact complete packet inventory or hashes differ")
    return manifest, contents, archive_sha


def source_inventory(commit):
    entries = []
    for row in git("ls-tree", "-r", "-z", commit, "--", "JainFirst", "JainFirst.lean").split(b"\0"):
        if not row:
            continue
        meta, name = row.split(b"\t", 1)
        mode, kind, oid = meta.split()
        if not name.endswith(b".lean"):
            continue
        require(kind == b"blob" and mode in (b"100644", b"100755"),
                "Project Lean source is not an ordinary committed blob")
        path = name.decode()
        safe_path(path)
        entries.append((path, oid.decode()))
    require(0 < len(entries) <= 20000, "Invalid project source inventory size")
    raw = subprocess.check_output(["git", "cat-file", "--batch"],
                                  input="".join(oid + "\n" for _, oid in entries).encode())
    require(len(raw) <= 256 * 1024**2, "Project source inventory exceeds its byte bound")
    cursor, result = 0, {}
    for path, oid in entries:
        end = raw.index(b"\n", cursor)
        parsed_oid, kind, size = raw[cursor:end].decode().split()
        require(parsed_oid == oid and kind == "blob" and size.isdecimal(), "Invalid batch blob header")
        size = int(size)
        begin = end + 1
        value = raw[begin:begin + size]
        require(len(value) == size and raw[begin + size:begin + size + 1] == b"\n"
                and blob_sha(value) == oid, "Truncated or mismatched committed source blob")
        result[path] = sha(value)
        cursor = begin + size + 1
    require(cursor == len(raw), "Extra Git blob batch output")
    return result


def bind_sources(request, manifest, directory):
    head = request["producer_head"]
    paths = [SPEC, PRODUCER_HELPER, PRODUCER_WORKFLOW, *COMMON_BLOBS,
             *CONFIGURATION, *(module_path(m) for m in ROOTS)]
    for path in paths:
        raw = (directory / "source" / path).read_bytes()
        require(raw == frozen(head, path), "Packet source differs from actual producer commit: " + path)
        if path in COMMON_BLOBS:
            require(blob_sha(raw) == COMMON_BLOBS[path], "Pinned common controller differs: " + path)
        if path in CONTROL_SHA256:
            require(sha(raw) == CONTROL_SHA256[path], "Reviewed producer controller changed: " + path)
        if path in CONFIGURATION:
            require(sha(raw) == CONFIGURATION[path], "Pinned package configuration changed: " + path)
    for module, digest in SOURCE_SHA256.items():
        path = module_path(module)
        raw = (directory / "source" / path).read_bytes()
        require(sha(raw) == digest and raw == frozen(PROOF_REFERENCE, path),
                "Reviewed original proof bytes changed: " + module)
    require(read_json(directory / "source" / SPEC) == EXPECTED, "Original contribution changed")
    scope = read_json(directory / "scope.json")
    plan = read_json(directory / "original-plan.json")
    require(scope["source_commit"] == head and scope["proof_reference_commit"] == PROOF_REFERENCE
            and scope["plan"] == plan, "Original producer scope binding changed")
    controls = [SPEC, PRODUCER_HELPER, PRODUCER_WORKFLOW, *COMMON_BLOBS]
    require(scope["controlled_files"] ==
            {p: {"git_blob": blob_sha(frozen(head, p)), "sha256": sha(frozen(head, p))}
             for p in controls}, "Original controlled-file receipt differs")
    inventory = read_json(directory / "project-source-inventory.json")
    actual_inventory = source_inventory(head)
    require(inventory == actual_inventory, "Complete project source inventory differs from producer commit")
    identity = scope["identity"]
    require(identity["schema"] == "jain-lean-checkpoint-v1"
            and identity["platform"] == "Linux" and identity["architecture"] == "x86_64"
            and identity["compiler_sha256"] == COMPILER_SHA
            and "version 4.36.0" in identity["compiler_version"]
            and identity["configuration"] == CONFIGURATION
            and sha(json.dumps(identity, sort_keys=True).encode())[:32] == ABI,
            "Original compiler, configuration or ABI identity differs")
    require(plan["schema"] == "jain-lean-checkpoint-v1" and plan["source_commit"] == head
            and plan["roots"] == ROOTS and plan["audits"] == [AUDIT] and plan["action"] == ACTION
            and plan["base"] == plan["comparison_base"] == BASE and plan["whole_project"] is False
            and plan["source_sha256"] == SOURCE_SHA256
            and plan["changed_paths"] ==
                git("diff", "--no-renames", "--name-only", BASE, head, "--").decode().splitlines(),
            "Exact original plan or comparison diff changed")
    return scope, plan, {"project_lean_sources": len(inventory),
                        "project_source_inventory_sha256":
                            file_sha(directory / "project-source-inventory.json")}


def verify_runs(request, manifest, directory, scope, original_plan):
    ids = manifest["run_directories"]
    require(isinstance(ids, list) and len(ids) == len(set(ids)) == 2
            and all(isinstance(x, str) and re.fullmatch(r"[0-9]+", x) for x in ids),
            "The reviewed producer must supply exactly its two original run directories")
    source_files = {"source/" + p for p in
                    [SPEC, PRODUCER_HELPER, PRODUCER_WORKFLOW, *COMMON_BLOBS,
                     *CONFIGURATION, *(module_path(m) for m in ROOTS)]}
    bootstrap_names = {"run.json", "artifacts.json", "artifact.json", "checkpoint.json",
                       "download.log", "restore-command.json", "restore.log", "receipt.json"}
    fixed = source_files | {"scope.json", "original-plan.json", "project-source-inventory.json",
                            "runner-resources.json", "pre-restore-resources.json"}
    fixed |= {"bootstrap/" + name for name in bootstrap_names}
    run_allowed = {"plan.json", "summary.json", "strict-results.json", "strict-inherited.json"}
    run_allowed |= {"logs/" + name for name in
                    ["incremental.log", "fresh-driver.log", *(m + ".log" for m in ROOTS)]}
    run_allowed |= {"strict/" + m.replace(".", "/") + part for m in ROOTS for part in PARTS}
    allowed = fixed | {f"runs/{run_id}/{name}" for run_id in ids for name in run_allowed}
    files = set(manifest["files"])
    require(fixed <= files <= allowed, "Unexpected or missing exact source/run/provenance members")
    candidates, diagnostic = [], []
    for run_id in ids:
        path = directory / "runs" / run_id
        plan, summary = read_json(path / "plan.json"), read_json(path / "summary.json")
        require(summary["schema"] == "jain-lean-checkpoint-v1" and summary["plan"] == plan
                and summary["identity"] == scope["identity"] and summary["exit_code"] == 0
                and plan["source_commit"] == request["producer_head"],
                "Unsuccessful or differently bound original producer run")
        require(all(numeric(summary[k]) for k in ("started_unix", "finished_unix", "elapsed_seconds"))
                and summary["finished_unix"] >= summary["started_unix"]
                and summary["elapsed_seconds"] >= 0, "Invalid original build timestamps")
        if plan == original_plan:
            require(summary["status"] == "strict-roots-passed-review-required",
                    "Original three-root contribution was not freshly checked")
            candidates.append((run_id, path, summary))
        else:
            generic = PREFIX + "Generic"
            require(plan == {"schema": "jain-lean-checkpoint-v1", "action": None, "base": None,
                             "comparison_base": None, "source_commit": request["producer_head"],
                             "roots": [generic], "audits": [], "whole_project": False,
                             "source_sha256": {generic: SOURCE_SHA256[generic]}, "changed_paths": []}
                    and summary["status"] == "incremental-build-passed",
                    "Unrecognized additional diagnostic run")
            require({p.relative_to(path).as_posix() for p in path.rglob("*") if p.is_file()}
                    == {"plan.json", "summary.json", "logs/incremental.log"},
                    "The initial diagnostic run has unexpected evidence")
            diagnostic.append(summary)
    require(len(candidates) == len(diagnostic) == 1, "Missing or ambiguous original fresh run")
    run_id, run, summary = candidates[0]
    required = {"plan.json", "summary.json", "strict-results.json", "strict-inherited.json"}
    required |= {"logs/" + name for name in
                 ["incremental.log", "fresh-driver.log", *(m + ".log" for m in ROOTS)]}
    required |= {"strict/" + m.replace(".", "/") + part for m in ROOTS for part in PARTS}
    require({p.relative_to(run).as_posix() for p in run.rglob("*") if p.is_file()} == required,
            "Incomplete or additional fresh logs/receipts/owned output facets")
    require(diagnostic[0]["finished_unix"] <= summary["started_unix"] + 0.01,
            "Original Generic diagnostic did not precede the contribution build")
    inherited = read_json(run / "strict-inherited.json")
    strict = read_json(run / "strict-results.json")
    require(inherited["owned_roots"] == ROOTS and inherited["inputs_stable"] is True
            and inherited["acceptance"] == "dependency-progress-only"
            and strict["audits"] == [AUDIT]
            and strict["acceptance"] == "compiler-results-only-independent-audit-review-required",
            "Missing, unstable or weakened original strict/inherited evidence")
    records = strict["records"]
    require(len(records) == 3 and {r["module"] for r in records} == set(ROOTS),
            "Exactly three unique successful fresh owned-root receipts are required")
    driver = (run / "logs/fresh-driver.log").read_text()
    (run / "logs/incremental.log").read_text()
    by_module, remote_repo, remote_run, compiler, owned_reuse = {}, None, None, None, []
    compact = []
    for record in records:
        module = record["module"]
        require(record["status"] == "passed" and record["exit_code"] == 0
                and record["inputs_stable"] is True
                and record["source_sha256"] == SOURCE_SHA256[module]
                and record["compiler_sha256"] == COMPILER_SHA,
                "Unsuccessful or unstable fresh owned root: " + module)
        command, invoked = record["compiler_command"], record["command"]
        require(len(command) == len(invoked) == 9
                and all(isinstance(x, str) for x in command + invoked)
                and command[1:4] == ["-DwarningAsError=true", "-j1", "-M10000"]
                and command[4] == "-o" and command[6] == "-i" and invoked[1:] == command[1:],
                "Fresh compiler command changed its source, Werror, memory, jobs or output flags")
        relative, stem = module_path(module), "strict/" + module.replace(".", "/")
        require(command[8].endswith("/" + relative) and command[5].endswith("/" + stem + ".olean"),
                "Fresh compiler source/output paths do not identify their exact owned module")
        rr = command[8][:-len(relative)].rstrip("/")
        rn = command[5][:-len(stem + ".olean")].rstrip("/")
        safe_path(rr, absolute=True)
        safe_path(rn, absolute=True)
        if remote_repo is None:
            remote_repo, remote_run, compiler = rr, rn, command[0]
        require((rr, rn, command[0]) == (remote_repo, remote_run, compiler)
                and rn == rr + "/.lean-ci/runs/" + run_id
                and command[7] == rn + "/" + stem + ".ilean"
                and invoked[0] == rr + "/.lean-ci/toolchains/" + ABI + "/bin/lean"
                and compiler.endswith("/lean-homotopy-158e49/bin/lean"),
                "Fresh roots do not share the reviewed compiler/gate/private namespace")
        require(driver.count("+ " + " ".join(invoked) + "\n") == 1,
                "Fresh driver omits or duplicates the actual owned compiler invocation")
        log_path = run / "logs" / (module + ".log")
        text = log_path.read_text()
        require(file_sha(log_path) == record["log_sha256"] and text in driver,
                "Fresh compiler log differs from its original receipt and driver")
        require(not re.search(r"(?m)(?:^|\s)(?:error|warning):", text),
                "Actual fresh compiler log contains a diagnostic: " + module)
        outputs = {stem + part: file_sha(run / (stem + part)) for part in PARTS}
        require(record["outputs_sha256"] == outputs
                and all((run / path).stat().st_size > 0 for path in outputs),
                "Original fresh six-facet output receipt differs")
        imported = record["imports_sha256"]
        require(isinstance(imported, dict) and imported
                and all(hex_hash(value) for value in imported.values()),
                "Missing or malformed actual imported-file hashes")
        for path in imported:
            safe_path(path, absolute=True)
        direct = set(re.findall(
            r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
            (directory / "source" / relative).read_text())) & set(ROOTS)
        seen_owned = set()
        for prior_module in ROOTS:
            fresh_stem = rn + "/strict/" + prior_module.replace(".", "/")
            used = {p: d for p, d in imported.items() if p.startswith(fresh_stem + ".")}
            if used:
                require(prior_module in by_module, "Owned root used before its successful fresh receipt")
                wanted = {rn + "/" + p: d for p, d in by_module[prior_module]["outputs_sha256"].items()}
                require(used == wanted, "Owned import is not the exact preceding fresh six-facet tuple")
                seen_owned.add(prior_module)
                owned_reuse.append({"consumer": module, "import": prior_module, "facets": 6})
            require(not any(p.endswith("/" + prior_module.replace(".", "/") + part)
                            and p != fresh_stem + part for p in imported for part in PARTS),
                    "Cached or alternate-namespace owned import was substituted")
        require(direct <= seen_owned, "A direct owned import is absent from actual compiler inputs")
        require(all(numeric(record[k]) for k in ("started_unix", "elapsed_seconds"))
                and summary["started_unix"] <= record["started_unix"] <= summary["finished_unix"]
                and record["elapsed_seconds"] >= 0
                and record["started_unix"] + record["elapsed_seconds"] <= summary["finished_unix"] + 0.01,
                "Fresh compiler timestamps fall outside the original build")
        for prior_module in seen_owned:
            prior = by_module[prior_module]
            require(prior["started_unix"] + prior["elapsed_seconds"] <= record["started_unix"] + 0.01,
                    "Owned import predates its claimed fresh completion")
        by_module[module] = record
        compact.append({k: record[k] for k in
                        ("module", "status", "exit_code", "inputs_stable", "source_sha256",
                         "compiler_sha256", "compiler_command", "log_sha256", "outputs_sha256",
                         "started_unix", "elapsed_seconds")}
                       | {"actual_import_hash_entries": len(imported)})
    borrowed = inherited["borrowed"]
    require(isinstance(borrowed, dict) and borrowed, "Missing original inherited-byte inventory")
    for path, entry in borrowed.items():
        safe_path(path, absolute=True)
        require(path.startswith(remote_run + "/strict/") and hex_hash(entry["sha256"]),
                "Malformed inherited destination/hash")
        relative = path.removeprefix(remote_run + "/strict/")
        require(entry["source"] == remote_repo + "/.lake/build/lib/lean/" + relative
                and not any(relative.startswith(m.replace(".", "/") + ".") for m in ROOTS),
                "Inherited record has a wrong source or borrows an owned root")
    fresh_outputs = {remote_run + "/" + path: digest
                     for record in records for path, digest in record["outputs_sha256"].items()}
    project_inputs, external_inputs = 0, 0
    for record in records:
        for path, digest in record["imports_sha256"].items():
            if path.startswith(remote_run + "/strict/"):
                project_inputs += 1
                if path in fresh_outputs:
                    require(fresh_outputs[path] == digest, "Fresh owned import hash changed")
                else:
                    require(path in borrowed and borrowed[path]["sha256"] == digest,
                            "Project import is absent or different in the inherited inventory")
            else:
                require("/JainFirst/" not in path
                        and not any(path.endswith("/JainFirst" + part) for part in PARTS),
                        "A project import escaped the checked private namespace")
                external_inputs += 1
    return run, {
        "fresh_roots": 3, "fresh_output_facets": 18, "abi_key": ABI,
        "owned_import_reuses": owned_reuse, "borrowed_inventory_entries": len(borrowed),
        "actual_project_import_hash_bindings": project_inputs,
        "actual_external_import_hash_bindings": external_inputs,
        "strict_run_directory": run_id, "receipts": compact,
        "dependency_check_scope":
            "Pinned Lake/current recipe admission and stable original import-byte receipts; "
            "the packet omits dependency binaries, so this receiver does not independently replay them.",
    }


def verify_bootstrap(request, directory, scope):
    # Only these already reviewed checkout modules are imported. Artifact source
    # files are compared as bytes above and are never imported or executed.
    for path, oid in COMMON_BLOBS.items():
        require(blob_sha(Path(path).read_bytes()) == oid, "Pinned trusted reader changed")
    spec = importlib.util.spec_from_file_location("homotopy_readonly_bootstrap", BOOTSTRAP)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    provenance = directory / "bootstrap"
    for path in provenance.glob("*.json"):
        read_json(path)  # Reject duplicate keys and nonfinite numbers independently.
    receipt = helper.read_saved_provenance(provenance, scope["identity"], request["producer_head"])
    run_path, artifact_path = OUT / "provider/donor-run.json", OUT / "provider/donor-artifact.json"
    capture_api(f"repos/{REPO}/actions/runs/{helper.RUN_ID}/attempts/{helper.ATTEMPT}", run_path, MAX_JSON)
    capture_api(f"repos/{REPO}/actions/artifacts/{helper.ARTIFACT_ID}", artifact_path, MAX_JSON)
    helper.validate_run(read_json(run_path))
    helper.validate_artifact({"total_count": 1, "artifacts": [read_json(artifact_path)]})
    before = read_json(directory / "pre-restore-resources.json")
    after = read_json(directory / "runner-resources.json")
    require(type(before["available_bytes"]) is int
            and before["minimum_free_bytes"] == 20 * 1024**3
            and before["available_bytes"] >= before["minimum_free_bytes"],
            "Producer lacked its required pre-restore reserve")
    require(type(after["available_bytes"]) is int and after["available_bytes"] >= 0
            and type(after["swap_gib"]) is int
            and after["swap_gib"] == min(4, max(0, after["available_bytes"] // 1024**3 - 8))
            and after["reserved_for_build_gib"] == 8,
            "Producer resource receipt differs from the reviewed bounded swap policy")
    return {"run_id": helper.RUN_ID, "attempt": helper.ATTEMPT,
            "source_commit": helper.SOURCE, "artifact_id": helper.ARTIFACT_ID,
            "artifact_sha256": helper.ARTIFACT_DIGEST.removeprefix("sha256:"),
            "archive_sha256": helper.ARCHIVE_SHA256,
            "restored_files": receipt["checkpoint_files"],
            "current_provider_metadata_rechecked": True}


def nat_string(value):
    require(isinstance(value, str) and re.fullmatch(r"0|[1-9][0-9]*", value) is not None,
            "Malformed lossless natural-number field")
    return int(value)


def lean_name(value):
    parts = []
    while True:
        require(isinstance(value, list) and value, "Malformed raw Lean name")
        if value[0] == "anonymous":
            require(value == ["anonymous"], "Malformed anonymous name")
            return ".".join(reversed(parts))
        require(len(value) == 3 and value[0] in ("str", "num"), "Malformed raw Lean name constructor")
        if value[0] == "str":
            require(isinstance(value[2], str), "Malformed string name component")
            parts.append(value[2])
        else:
            nat_string(value[2])
            parts.append(value[2])
        value = value[1]


def lean_level(value):
    require(isinstance(value, list) and value, "Malformed raw universe level")
    tag = value[0]
    if tag == "zero":
        require(len(value) == 1, "Malformed zero level")
    elif tag == "succ":
        require(len(value) == 2, "Malformed successor level")
        lean_level(value[1])
    elif tag in ("max", "imax"):
        require(len(value) == 3, "Malformed binary universe level")
        lean_level(value[1])
        lean_level(value[2])
    elif tag == "param":
        require(len(value) == 2 and lean_name(value[1]), "Malformed universe parameter")
    else:
        raise ValueError("Unknown or unresolved universe-level constructor: " + str(tag))


def substring(value):
    require(isinstance(value, list) and len(value) == 3 and isinstance(value[0], str),
            "Malformed raw substring")
    # Substring.Raw intentionally has no ordering or string-bound invariant.
    # Preserve its raw byte positions instead of imposing an absent Lean premise.
    nat_string(value[1])
    nat_string(value[2])


def source_info(value):
    require(isinstance(value, list) and value, "Malformed source metadata")
    if value[0] == "none":
        require(len(value) == 1, "Malformed empty source metadata")
    elif value[0] == "synthetic":
        require(len(value) == 4 and type(value[3]) is bool, "Malformed synthetic source metadata")
        nat_string(value[1])
        nat_string(value[2])
    else:
        require(value[0] == "original" and len(value) == 5, "Unknown source metadata constructor")
        substring(value[1])
        nat_string(value[2])
        substring(value[3])
        nat_string(value[4])


def lean_syntax(value):
    require(isinstance(value, list) and value, "Malformed raw syntax")
    tag = value[0]
    if tag == "missing":
        require(len(value) == 1, "Malformed missing syntax")
        return
    require(len(value) >= 3, "Incomplete syntax metadata")
    source_info(value[1])
    if tag == "node":
        require(len(value) == 4 and isinstance(value[3], list), "Malformed syntax node")
        lean_name(value[2])
        for child in value[3]:
            lean_syntax(child)
    elif tag == "atom":
        require(len(value) == 3 and isinstance(value[2], str), "Malformed syntax atom")
    elif tag == "ident":
        require(len(value) == 5 and isinstance(value[4], list), "Malformed syntax identifier")
        substring(value[2])
        lean_name(value[3])
        for entry in value[4]:
            require(isinstance(entry, list) and entry, "Malformed preresolved identifier")
            if entry[0] == "namespace":
                require(len(entry) == 2, "Malformed preresolved namespace")
                lean_name(entry[1])
            else:
                require(entry[0] == "decl" and len(entry) == 3
                        and isinstance(entry[2], list)
                        and all(isinstance(x, str) for x in entry[2]),
                        "Malformed preresolved declaration")
                lean_name(entry[1])
    else:
        raise ValueError("Unknown raw syntax constructor")


def metadata(value):
    require(isinstance(value, list), "Malformed expression metadata")
    for entry in value:
        require(isinstance(entry, list) and len(entry) == 2, "Malformed metadata entry")
        lean_name(entry[0])
        field = entry[1]
        require(isinstance(field, list) and len(field) == 2, "Malformed metadata value")
        tag, body = field
        if tag == "ofString":
            require(isinstance(body, str), "Malformed string metadata")
        elif tag == "ofBool":
            require(type(body) is bool, "Malformed boolean metadata")
        elif tag == "ofName":
            lean_name(body)
        elif tag == "ofNat":
            nat_string(body)
        elif tag == "ofInt":
            require(isinstance(body, str) and re.fullmatch(r"-?(0|[1-9][0-9]*)", body),
                    "Malformed integer metadata")
        elif tag == "ofSyntax":
            lean_syntax(body)
        else:
            raise ValueError("Unknown metadata value constructor")


class ExpressionDAG:
    """Check all postorder nodes and closure without expanding shared trees."""
    def __init__(self):
        self.nodes = []
        self.children = []
        self.loose = []
        self.digests = []

    def add(self, row):
        ident, tag = row["id"], row["ctor"]
        require(type(ident) is int and ident == len(self.nodes) < MAX_NODES,
                "Noncontiguous, repeated or excessive expression node ID")
        fields = {
            "bvar": {"index"}, "sort": {"level"}, "const": {"name", "levels"},
            "app": {"fn", "arg"}, "lam": {"name", "type", "body", "binder_info"},
            "forallE": {"name", "type", "body", "binder_info"},
            "letE": {"name", "type", "value", "body", "nondep"},
            "lit": {"literal"}, "mdata": {"metadata", "body"},
            "proj": {"type_name", "index", "struct"},
        }
        require(tag in fields and set(row) == {"id", "ctor"} | fields[tag],
                "Unknown, open, incomplete or additional raw expression fields")
        child_fields = {
            "app": ["fn", "arg"], "lam": ["type", "body"], "forallE": ["type", "body"],
            "letE": ["type", "value", "body"], "mdata": ["body"], "proj": ["struct"],
        }.get(tag, [])
        child_ids = [row[key] for key in child_fields]
        require(all(type(child) is int and 0 <= child < ident for child in child_ids),
                "Forward, cyclic or missing expression child reference")
        if "name" in row:
            name = lean_name(row["name"])
            require(tag != "const" or name != "sorryAx", "Raw expression references sorryAx")
        if tag == "const":
            require(isinstance(row["levels"], list), "Malformed constant universe arguments")
            for level in row["levels"]:
                lean_level(level)
        if tag == "sort":
            lean_level(row["level"])
        if tag == "bvar":
            need = nat_string(row["index"]) + 1
        elif tag in ("lam", "forallE"):
            require(row["binder_info"] in ("default", "implicit", "strictImplicit", "instImplicit"),
                    "Unknown binder information")
            need = max(self.loose[row["type"]], max(0, self.loose[row["body"]] - 1))
        elif tag == "letE":
            require(type(row["nondep"]) is bool, "Malformed let dependency flag")
            need = max(self.loose[row["type"]], self.loose[row["value"]],
                       max(0, self.loose[row["body"]] - 1))
        else:
            need = max((self.loose[child] for child in child_ids), default=0)
        if tag == "proj":
            lean_name(row["type_name"])
            nat_string(row["index"])
        if tag == "lit":
            literal = row["literal"]
            require(isinstance(literal, list) and len(literal) == 2, "Malformed raw literal")
            if literal[0] == "natVal":
                nat_string(literal[1])
            else:
                require(literal[0] == "strVal" and isinstance(literal[1], str), "Unknown literal")
        if tag == "mdata":
            metadata(row["metadata"])
        normalized = {key: value for key, value in row.items() if key != "id"}
        for key in child_fields:
            normalized[key] = {"child_sha256": self.digests[row[key]]}
        digest = sha(json.dumps(normalized, ensure_ascii=False, sort_keys=True,
                                separators=(",", ":")).encode())
        self.nodes.append(row)
        self.children.append(child_ids)
        self.loose.append(need)
        self.digests.append(digest)

    def root(self, row):
        require(isinstance(row, dict) and set(row) == {"format", "root"}
                and row["format"] == "lean-expr-dag-v1" and type(row["root"]) is int
                and 0 <= row["root"] < len(self.nodes), "Missing or malformed raw expression root")
        root = row["root"]
        require(self.loose[root] == 0, "Raw expression root contains loose bound variables")
        return root

    def reachable(self, roots):
        seen, pending = set(), list(roots)
        while pending:
            node = pending.pop()
            if node not in seen:
                seen.add(node)
                pending.extend(self.children[node])
        return seen

    def constants(self, root):
        return {lean_name(self.nodes[node]["name"]) for node in self.reachable([root])
                if self.nodes[node]["ctor"] == "const"}

    def telescope(self, root, tag):
        domains = []
        while True:
            row = self.nodes[root]
            if row["ctor"] == "mdata":
                root = row["body"]
            elif row["ctor"] == tag:
                domains.append(row["type"])
                root = row["body"]
            else:
                return domains, root

    def head(self, root):
        while self.nodes[root]["ctor"] in ("app", "mdata"):
            row = self.nodes[root]
            root = row["fn"] if row["ctor"] == "app" else row["body"]
        row = self.nodes[root]
        return lean_name(row["name"]) if row["ctor"] == "const" else None


def keyed(rows, name):
    require(all(isinstance(row, dict) and isinstance(row.get(name), str) for row in rows),
            "Malformed audit record key")
    result = {row[name]: row for row in rows}
    require(len(result) == len(rows), "Repeated audit record: " + name)
    return result


def checked_axioms(row):
    values = row["axioms"]
    require(isinstance(values, list) and len(values) == len(set(values)) and set(values) <= AXIOMS,
            "Unexpected or duplicate recursive axiom")
    return set(values)


def verify_audit(run):
    marker = "HOMOTOPY_END_PREGLUE_"
    categories = ("AXIOMS", "PUBLIC", "DEFINITION", "ORIGIN", "INHERITED", "TOTAL")
    rows = {kind: [] for kind in categories}
    dag, last, roots = ExpressionDAG(), None, []
    log = run / "logs" / (AUDIT + ".log")
    with log.open() as stream:
        for line in stream:
            if marker not in line:
                continue
            require(line.startswith(marker), "Malformed or hidden audit marker")
            kind, raw = line[len(marker):].split(" ", 1)
            require(kind in categories or kind == "EXPR_NODE", "Unknown audit marker")
            require(last != "TOTAL", "Audit records appear after the completion marker")
            row = decode(raw)
            require(isinstance(row, dict), "Nonobject audit row")
            if kind == "EXPR_NODE":
                dag.add(row)
            else:
                rows[kind].append(row)
                for key in ("type_expr", "body_expr"):
                    if key in row:
                        roots.append(dag.root(row[key]))
                if kind == "INHERITED" and row.get("definition") is not None:
                    roots.append(dag.root(row["definition"]["body_expr"]))
            last = kind
    require(last == "TOTAL" and len(rows["TOTAL"]) == 1, "Missing or repeated audit completion")
    declarations = keyed(rows["AXIOMS"], "name")
    public = keyed(rows["PUBLIC"], "name")
    definitions = keyed(rows["DEFINITION"], "name")
    origins = keyed(rows["ORIGIN"], "module")
    inherited = keyed(rows["INHERITED"], "name")
    require(set(origins) == set(ORIGINS) and set(inherited) == set(INHERITED)
            and len(PUBLIC) == 21 and len(INHERITED) == 9,
            "Actual-origin or original inherited contract inventory differs")
    kinds = {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
    for name, row in declarations.items():
        require(row["module"] in ORIGINS and row["kind"] in kinds
                and all(type(row[k]) is bool for k in ("private", "exported", "required_public"))
                and row["required_public"] == (name in PUBLIC)
                and type(row["type_fingerprint"]) is int and row["type_fingerprint"] >= 0,
                "Invalid actual-origin declaration row")
        checked_axioms(row)
    require(set(public) == {n for n, r in declarations.items() if r["exported"]}
            and set(definitions) == {n for n, r in declarations.items() if r["kind"] == "definition"},
            "Exported types or actual-origin definition bodies are incompletely covered")
    for name, (owner, kind) in PUBLIC.items():
        require(name in public and declarations[name]["exported"]
                and declarations[name]["private"] is False
                and (declarations[name]["module"], declarations[name]["kind"]) == (owner, kind),
                "Required public declaration is missing, private, or has wrong owner/kind: " + name)
    for name, row in public.items():
        declaration = declarations[name]
        require(all(row[k] == declaration[k] for k in
                    ("module", "kind", "required_public", "type_fingerprint"))
                and isinstance(row["type"], str) and row["type"] and "⋯" not in row["type"]
                and isinstance(row["level_parameters"], list)
                and all(isinstance(x, str) for x in row["level_parameters"])
                and len(row["level_parameters"]) == len(set(row["level_parameters"])),
                "Incomplete or inconsistent elaborated exported type")
    for name, row in definitions.items():
        require(row["module"] == declarations[name]["module"]
                and row["private"] == declarations[name]["private"]
                and isinstance(row["body"], str) and row["body"] and "⋯" not in row["body"]
                and type(row["body_fingerprint"]) is int and row["body_fingerprint"] >= 0,
                "Incomplete or inconsistent actual-origin definition body")
    observed_axioms = set()
    for owner, row in origins.items():
        selected = [r for r in declarations.values() if r["module"] == owner]
        used = set().union(*(checked_axioms(r) for r in selected))
        require(selected and row["declarations"] == len(selected)
                and row["private"] == sum(r["private"] for r in selected)
                and row["exported"] == sum(r["exported"] for r in selected)
                and row["required_public"] == sum(r["required_public"] for r in selected)
                and row["required_public"] == sum(o == owner for o, _ in PUBLIC.values())
                and len(row["distinct_axioms"]) == len(set(row["distinct_axioms"]))
                and set(row["distinct_axioms"]) == used,
                "Actual-origin exhaustive counts or recursive axiom union differ")
        observed_axioms |= used
    for name, row in inherited.items():
        require((row["module"], row["kind"]) == INHERITED[name]
                and isinstance(row["type"], str) and row["type"] and "⋯" not in row["type"],
                "Original inherited contract has wrong owner, kind or incomplete type")
        checked_axioms(row)
        if row["kind"] == "definition":
            body = row["definition"]
            require(isinstance(body, dict) and set(body) == {"body", "body_expr"}
                    and isinstance(body["body"], str) and body["body"] and "⋯" not in body["body"],
                    "Original inherited definition body is incomplete")
        else:
            require(row["definition"] is None, "A constructor unexpectedly has a definition body")
    total = rows["TOTAL"][0]
    expected_total = {
        "raw_expression_format": "lean-expr-dag-v1", "expr_dag_nodes": len(dag.nodes),
        "expr_dag_roots": len(roots), "origins": 2, "declarations": len(declarations),
        "private": sum(r["private"] for r in declarations.values()), "exported": len(public),
        "required_public": 21, "printed_definition_bodies": len(definitions),
        "inherited_contract_heads": 9, "inherited_definition_bodies": 5,
    }
    require(all(total.get(k) == v for k, v in expected_total.items())
            and set(total["allowed_axioms"]) == AXIOMS and len(total["allowed_axioms"]) == 3
            and set(total["distinct_axioms"]) == observed_axioms
            and len(total["distinct_axioms"]) == len(observed_axioms)
            and len(roots) == len(public) + len(definitions) + 9 + 5
            and len(dag.reachable(roots)) == len(dag.nodes),
            "Audit completion counts, axiom unions, root coverage or DAG reachability differ")
    # These are structural checks on the actual emitted kernel expressions.
    # The complete rendered expressions are preserved for independent semantic review.
    terminal = public[PREFIX + "paperHomotopyEndBreakingPreglues"]
    domains, conclusion = dag.telescope(dag.root(terminal["type_expr"]), "forallE")
    target_names = {PREFIX + "PaperHomotopyEndBreakingPreglues", OLD_PREFIX + "BreakingPreglues",
                    OLD_PREFIX + "NegativeBreakingPreglueAt", OLD_PREFIX + "PositiveBreakingPreglueAt"}
    require(dag.head(conclusion) == PREFIX + "PaperHomotopyEndBreakingPreglues"
            and not any(dag.constants(domain) & target_names for domain in domains),
            "Actual terminal type assumes its preglue target or concludes a different predicate")
    paper_body = definitions[PREFIX + "PaperHomotopyEndBreakingPreglues"]
    _, paper_conclusion = dag.telescope(dag.root(paper_body["body_expr"]), "lam")
    require(dag.head(paper_conclusion) == OLD_PREFIX + "BreakingPreglues",
            "Actual paper predicate no longer returns the original two-ended contract")
    breaking = inherited[OLD_PREFIX + "BreakingPreglues"]["definition"]
    _, breaking_conclusion = dag.telescope(dag.root(breaking["body_expr"]), "lam")
    breaking_constants = dag.constants(dag.root(breaking["body_expr"]))
    require(dag.head(breaking_conclusion) == "And"
            and {"Exists", OLD_PREFIX + "NegativeBreakingPreglueAt",
                 OLD_PREFIX + "PositiveBreakingPreglueAt"} <= breaking_constants,
            "Original inherited body lacks a conjunct or either full preglue certificate")
    for sign in ("negative", "positive"):
        name = PREFIX + "exists_" + sign + "BreakingPreglueAt_of_tail"
        root = dag.root(public[name]["type_expr"])
        _, conclusion = dag.telescope(root, "forallE")
        require(dag.head(conclusion) == "Exists"
                and OLD_PREFIX + sign.title() + "BreakingPreglueAt" in dag.constants(root),
                "Generic tail theorem does not retain its existential full certificate")
    summaries = {
        "actual_origins": rows["ORIGIN"], "completion": total,
        "public_expression_sha256": {n: dag.digests[dag.root(r["type_expr"])] for n, r in public.items()},
        "definition_expression_sha256": {n: dag.digests[dag.root(r["body_expr"])]
                                          for n, r in definitions.items()},
        "raw_audit_log_sha256": file_sha(log),
        "contract_check": "Exact complete types and bodies preserved; terminal target is not a premise; "
                          "paper predicate unfolds to original two-ended full certificates.",
    }
    return summaries, rows, public, definitions, inherited


def outputs(receiver_head, request, manifest, archive_sha, source_info, receipt_info,
            donor, audit_info, rows, public, definitions, inherited):
    readable = OUT / "readable"
    readable.mkdir()
    for category, name in (("AXIOMS", "all-origin-declarations.json"),
                           ("PUBLIC", "all-exported-types.json"),
                           ("DEFINITION", "all-definition-bodies.json"),
                           ("INHERITED", "all-inherited-contracts.json"),
                           ("ORIGIN", "origin-counts.json"), ("TOTAL", "audit-completion.json")):
        write_json(readable / name, rows[category])
    selected = [
        PREFIX + "exists_negativeBreakingPreglueAt_of_tail",
        PREFIX + "exists_positiveBreakingPreglueAt_of_tail",
        PREFIX + "paperHomotopyEndBreakingPreglues",
        PREFIX + "PaperHomotopyEndBreakingPreglues",
        OLD_PREFIX + "BreakingPreglues",
        OLD_PREFIX + "NegativeBreakingPreglueAtLength.mk",
        OLD_PREFIX + "NegativeBreakingPreglueAt.mk",
        OLD_PREFIX + "PositiveBreakingPreglueAtLength.mk",
        OLD_PREFIX + "PositiveBreakingPreglueAt.mk",
    ]
    text = ["# Complete actual elaborated contract views",
            "",
            "These expressions are copied without truncation from the authenticated successful fresh audit.",
            "Their mathematical meaning still requires independent review against the original action.",
            ""]
    fence = chr(96) * 3
    for name in selected:
        row = public[name] if name in public else inherited[name]
        text += ["## " + name, "", fence + "lean", row["type"], fence, ""]
        body = definitions.get(name)
        if body is None and name in inherited:
            body = inherited[name]["definition"]
        if body is not None:
            text += ["Complete definition body:", "", fence + "lean", body["body"], fence, ""]
    selected_text = "\n".join(text)
    (readable / "selected-contracts.md").write_text(selected_text + "\n")
    require(len(selected_text.encode()) <= 256 * 1024,
            "Selected complete contract views exceed their console review bound")
    headings = {
        "exported_type_heads": list(public), "definition_body_heads": list(definitions),
        "inherited_contract_heads": list(inherited),
        "all_origin_declaration_heads": [r["name"] for r in rows["AXIOMS"]],
    }
    write_json(readable / "complete-inventory.json", headings)
    report = {
        "schema": "homotopy-end-preglue-independent-receiver-158e49/v1",
        "status": "evidence-verified-contract-review-required",
        "action": ACTION, "receiver_commit": receiver_head,
        "receiver_run_id": os.environ.get("GITHUB_RUN_ID"),
        "receiver_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "receiver_source_sha256": file_sha(HELPER),
        "receiver_workflow_sha256": file_sha(WORKFLOW),
        "request": request, "proof_reference_commit": PROOF_REFERENCE,
        "owned_source_sha256": SOURCE_SHA256, "original_inner_archive_sha256": archive_sha,
        "original_manifest_sha256": file_sha(OUT / "original/manifest.json"),
        "project_source_binding": source_info, "fresh_checks": receipt_info,
        "pinned_donor": donor, "exhaustive_audit": audit_info,
        "complete_contract_views_sha256": file_sha(readable / "selected-contracts.md"),
        "original_packet_files": len(manifest["files"]),
        "acceptance_boundary":
            "Provider/source/receipt/audit integrity and exact expression coverage verified. "
            "No mathematical status change. Independent interpretation of complete actual types "
            "and original action remains required. Dependency binaries were not replayed.",
    }
    write_json(OUT / "report.json", report)
    summary = {
        "status": report["status"], "producer_head": request["producer_head"],
        "producer_run_id": request["producer_run_id"], "producer_attempt": request["producer_attempt"],
        "artifact_id": request["artifact_id"], "artifact_sha256": request["artifact_sha256"],
        "fresh_roots": receipt_info["fresh_roots"], "fresh_output_facets": receipt_info["fresh_output_facets"],
        "owned_source_sha256": SOURCE_SHA256, "origin_counts": rows["ORIGIN"],
        "audit_completion": rows["TOTAL"][0], "report_sha256": file_sha(OUT / "report.json"),
        "selected_contracts_sha256": file_sha(readable / "selected-contracts.md"),
    }
    compact = json.dumps(summary, ensure_ascii=False, sort_keys=True, indent=2)
    require(len(compact.encode()) <= 64 * 1024, "Human-readable report exceeds its fixed bound")
    human = "# Independent raw-evidence receipt\n\n" + fence + "json\n" + compact + "\n" + fence + "\n\n"
    human += ("Complete original ZIP, exact provider metadata, full public types, all definition bodies, "
              "inherited contract views, and the original audit log within the ZIP are preserved. "
              "The receiver does not update the action or claim semantic acceptance.\n")
    (OUT / "report.md").write_text(human)
    print("HOMOTOPY_END_PREGLUE_RECEIVER_REPORT\n" + compact, flush=True)
    print("HOMOTOPY_END_PREGLUE_SELECTED_TYPES_BEGIN\n" + selected_text
          + "\nHOMOTOPY_END_PREGLUE_SELECTED_TYPES_END", flush=True)


def main():
    require(not OUT.exists(), "Refusing to overwrite an existing independent review")
    OUT.mkdir()
    try:
        receiver_head, request = hosted_guard()
        provider(request)
        manifest, directory, archive_sha = packet(request)
        scope, plan, source_info = bind_sources(request, manifest, directory)
        run, receipt_info = verify_runs(request, manifest, directory, scope, plan)
        donor = verify_bootstrap(request, directory, scope)
        audit_info, rows, public, definitions, inherited = verify_audit(run)
        outputs(receiver_head, request, manifest, archive_sha, source_info, receipt_info,
                donor, audit_info, rows, public, definitions, inherited)
    except Exception as error:
        write_json(OUT / "failure.json",
                   {"status": "rejected", "error_type": type(error).__name__,
                    "reason": str(error)[:8192], "mathematical_acceptance": False})
        raise


if __name__ == "__main__":
    main()
