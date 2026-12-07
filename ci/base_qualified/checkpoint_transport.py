#!/usr/bin/env python3
"""Transport a pinned checkpoint subset; never compile or adopt a cache.

Original receipt/log bytes and checkpoint paths are retained. The complete
producer inventory accompanies the subset. An output's imported identities are
review data, not a claim that a later consumer namespace is compatible.
"""
from __future__ import annotations

import base64
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import zipfile


REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/recover-base-checkpoint-20261207-f409"
WORKFLOW = ".github/workflows/jain-f409-checkpoint-recovery.yml"
PRODUCER_RUN = 47872824380
PRODUCER_ATTEMPT = 1
PRODUCER_JOB = 146816576885
PRODUCER_HEAD = "740d065b5ac7ff05c9ae60d60820421196e7a9a1"
PRODUCER_BRANCH = "codex/base-conservation-verification-20261206-33b22"
PRODUCER_WORKFLOW = ".github/workflows/base-conservation-validation.yml"
PROOF_SOURCE = "5a721bdc92ba8aeb715795b2772c69b81882ac71"
COMPILER_SHA256 = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
LOGICAL_BASE = "/workspace/scratch/33b22a72589c"
LOGICAL_REPO = LOGICAL_BASE + "/unit-vector-flows-lean"
LOGICAL_LEAN = "/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean"
LIBRARY = "unit-vector-flows-lean/.lake/build/lib/lean/"
ARTIFACT_ID = 16088095840
ARTIFACT_NAME = "base-conservation-project-checkpoint-47872824380-1"
ZIP_BYTES = 1266494339
ZIP_SHA256 = "47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544"
GZIP_BYTES = 1226325319
GZIP_SHA256 = "727a78b9bbb3f3e57a906aa2ffc3508fa22d478c7a80480e765c830946dfcef8"
INVENTORY_SHA256 = "2d1f1dff00973d665d4596296c91774c8f407378a8e2ee52589469b52a3a7649"
EXPORTER_SHA256 = "570baa2f92bebf81ea55ccbe9a45d72d7b1bc58ebc9f89ca4910ebf42b0ea55e"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
OWNED_PREFIXES = (
    "JainFirst.Unconditional.NativeBaseIndexTwoBreaking.",
    "JainFirst.Unconditional.NativeRetainedUnaryGeometry.",
)
MARKER = {
    "schema": "base-conservation-exact-source-cache/v1",
    "source_commit": PROOF_SOURCE,
    "original_baseline_source": "4f7368f19dd0fb0f637d6dfeeb7795edbfab1a3f",
    "compiler_sha256": COMPILER_SHA256,
    "run_id": str(PRODUCER_RUN),
    "run_attempt": str(PRODUCER_ATTEMPT),
    "scope": "Per-module receipt and full changed-source replay guards remain mandatory on restoration.",
}
ARCHIVE = {
    "archive_bytes": GZIP_BYTES,
    "archive_sha256": GZIP_SHA256,
    "export_run_id": str(PRODUCER_RUN),
    "files": 33157,
    "inventory_sha256": INVENTORY_SHA256,
    "modules": 4012,
    "producer_marker": MARKER,
    "restored_cache_key": "base-conservation-artifact-run-47872824380",
    "schema": "jain-project-checkpoint-archive/v1",
    "uncompressed_bytes": 3802860333,
}
CHUNK_BYTES = 192 * 1024 * 1024
MAX_CHUNKS = 12
MAX_SELECTED_BYTES = 2 * 1024 * 1024 * 1024
MAX_METADATA_BYTES = 128 * 1024 * 1024
MAX_MEMBER_BYTES = 512 * 1024 * 1024
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z0-9_]+)*\Z")
HASH = re.compile(r"[0-9a-f]{64}\Z")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def unique_object(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON key: " + key)
        value[key] = item
    return value


def read_json(data):
    return json.loads(data, object_pairs_hook=unique_object,
                      parse_constant=lambda value: (_ for _ in ()).throw(
                          RuntimeError("Nonfinite JSON value: " + value)))


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x", encoding="utf-8") as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write("\n")


def canonical(name):
    require(isinstance(name, str) and name and len(name) <= 1024,
            "Invalid archive name")
    require(name.isascii() and all(32 <= ord(c) < 127 for c in name),
            "Non-ASCII/control character in archive name")
    require("\\" not in name and ":" not in name and not name.startswith("/"),
            "Absolute or non-POSIX archive name")
    require(all(p not in ("", ".", "..") for p in name.split("/")),
            "Noncanonical archive name")
    require(str(PurePosixPath(name)) == name, "Archive name normalization differs")
    return name


def safe_new_file(root, name):
    name = canonical(name)
    path = root.joinpath(*name.split("/"))
    for parent in reversed(path.parents):
        if parent == root or root in parent.parents:
            require(not parent.is_symlink(), "Linked quarantine directory")
            parent.mkdir(exist_ok=True)
    require(root.resolve() in path.parent.resolve().parents or path.parent.resolve() == root.resolve(),
            "Quarantine path escapes root")
    require(not path.exists() and not path.is_symlink(), "Refusing to overwrite quarantine member")
    return path


def gh_json(endpoint):
    data = subprocess.check_output(["gh", "api", endpoint], timeout=120)
    require(len(data) <= MAX_METADATA_BYTES, "Provider metadata exceeds bound")
    return data, read_json(data)


def download(endpoint, path, expected_bytes, expected_sha):
    process = subprocess.Popen(["gh", "api", endpoint], stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE)
    h = hashlib.sha256()
    total = 0
    try:
        with path.open("xb") as output:
            while True:
                block = process.stdout.read(1024 * 1024)
                if not block:
                    break
                total += len(block)
                require(total <= expected_bytes, "Downloaded artifact exceeds exact byte count")
                output.write(block)
                h.update(block)
        _, error = process.communicate(timeout=120)
        require(process.returncode == 0, "Provider download failed: " + error.decode(errors="replace")[:2000])
        require(total == expected_bytes and h.hexdigest() == expected_sha,
                "Downloaded artifact identity differs")
    finally:
        if process.poll() is None:
            process.kill()
            process.communicate()


def guard_and_request():
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux", "Use the isolated hosted Linux runner")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "pull_request",
            "Unexpected recovery repository/event")
    event = read_json(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    pr = event["pull_request"]
    require(pr["head"]["ref"] == BRANCH
            and pr["head"]["repo"]["full_name"] == REPOSITORY
            and pr["base"]["repo"]["full_name"] == REPOSITORY,
            "Unexpected recovery branch or fork")
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
            == pr["head"]["sha"], "Helper checkout is not the exact PR head")
    script = Path(__file__).resolve()
    request_path = script.with_name("jain_f409_request.json")
    require(digest(script) == os.environ.get("F409_RECOVERY_SCRIPT_SHA256"),
            "Recovery script differs from reviewed bytes")
    require(digest(request_path) == os.environ.get("F409_RECOVERY_REQUEST_SHA256"),
            "Recovery request differs from reviewed bytes")
    request = read_json(request_path.read_bytes())
    require(request["schema"] == "jain-f409-pinned-recovery-request/v1", "Wrong request schema")
    groups = request["requested"]
    require(set(groups) == {"base", "geometry"}, "Unexpected recovery group")
    require(len(groups["base"]) == len(set(groups["base"])) == 694
            and len(groups["geometry"]) == len(set(groups["geometry"])) == 49,
            "Original missing-module lists changed")
    requested = set(groups["base"]) | set(groups["geometry"])
    require(len(requested) == 739 and all(MODULE.fullmatch(m) for m in requested),
            "Invalid requested module union")
    require(all(not m.startswith(OWNED_PREFIXES) for m in requested)
            and not requested.intersection(request["excluded_owned_roots"]),
            "Owned proof root requested as a cache dependency")
    require(requested <= set(request["sources"]), "Requested source missing from frozen map")
    for module, row in request["sources"].items():
        require(MODULE.fullmatch(module) and HASH.fullmatch(row["sha256"]), "Invalid source map row")
        require(row["path"] == module.replace(".", "/") + ".lean", "Source path differs")
        require(set(row["project_imports"]) <= set(request["sources"]), "Source map is not closed")
    return event, request_path, request


def provider_checks(qualification, request, event):
    endpoint = "repos/" + REPOSITORY
    raw, run = gh_json(f"{endpoint}/actions/runs/{PRODUCER_RUN}/attempts/{PRODUCER_ATTEMPT}")
    require(run["id"] == PRODUCER_RUN and run["run_attempt"] == PRODUCER_ATTEMPT
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["event"] == "push" and run["head_sha"] == PRODUCER_HEAD
            and run["head_branch"] == PRODUCER_BRANCH and run["path"] == PRODUCER_WORKFLOW,
            "Producer run identity/status differs")
    require(run["repository"]["full_name"] == REPOSITORY
            and run["head_repository"]["full_name"] == REPOSITORY, "Producer repository differs")
    (qualification / "producer-run.json").write_bytes(raw)
    raw, job = gh_json(f"{endpoint}/actions/jobs/{PRODUCER_JOB}")
    require(job["id"] == PRODUCER_JOB and job["run_id"] == PRODUCER_RUN
            and job["status"] == "completed" and job["conclusion"] == "success",
            "Producer job identity/status differs")
    (qualification / "producer-job.json").write_bytes(raw)
    raw, artifact = gh_json(f"{endpoint}/actions/artifacts/{ARTIFACT_ID}")
    require(artifact["id"] == ARTIFACT_ID and artifact["name"] == ARTIFACT_NAME
            and artifact["expired"] is False and artifact["size_in_bytes"] == ZIP_BYTES
            and artifact["digest"] == "sha256:" + ZIP_SHA256,
            "Producer artifact metadata differs")
    arun = artifact["workflow_run"]
    require(arun["id"] == PRODUCER_RUN and arun["head_sha"] == PRODUCER_HEAD
            and arun["head_branch"] == PRODUCER_BRANCH
            and arun["repository_id"] == run["repository"]["id"]
            and arun["head_repository_id"] == run["repository"]["id"],
            "Artifact run/repository binding differs")
    (qualification / "producer-artifact.json").write_bytes(raw)
    raw, tree = gh_json(f"{endpoint}/git/trees/{request['source_tree']}?recursive=1")
    require(tree["sha"] == request["source_tree"] and tree["truncated"] is False,
            "Frozen source tree response differs or is truncated")
    entries = {item["path"]: item for item in tree["tree"]}
    for row in list(request["sources"].values()) + list(request["configuration"].values()):
        item = entries.get(row["path"], {})
        require(item.get("type") == "blob" and item.get("mode") == "100644"
                and item.get("sha") == row["git_blob"], "Frozen source/config Git blob differs")
    (qualification / "current-source-tree.json").write_bytes(raw)
    raw, commit = gh_json(f"{endpoint}/git/commits/{request['source_commit']}")
    require(commit["sha"] == request["source_commit"]
            and commit["tree"]["sha"] == request["source_tree"], "Frozen source commit/tree differs")
    (qualification / "current-source-commit.json").write_bytes(raw)
    workflow_sha = os.environ["GITHUB_WORKFLOW_SHA"]
    require(re.fullmatch(r"[0-9a-f]{40}", workflow_sha), "Missing executed workflow commit")
    raw, response = gh_json(f"{endpoint}/contents/{WORKFLOW}?ref={workflow_sha}")
    require(response["path"] == WORKFLOW and response["encoding"] == "base64", "Workflow response differs")
    workflow = base64.b64decode(response["content"].replace("\n", ""), validate=True)
    blob = hashlib.sha1(b"blob " + str(len(workflow)).encode() + b"\0" + workflow).hexdigest()
    require(blob == response["sha"], "Executed workflow blob identity differs")
    (qualification / "executed-workflow.yml").write_bytes(workflow)
    (qualification / "executed-workflow-response.json").write_bytes(raw)
    write_json(qualification / "recovery-execution.json", {
        "repository": REPOSITORY, "event": "pull_request", "head_branch": BRANCH,
        "head_commit": event["pull_request"]["head"]["sha"],
        "event_commit": os.environ["GITHUB_SHA"], "workflow_commit": workflow_sha,
        "workflow_blob": blob, "workflow_sha256": sha(workflow),
        "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "script_sha256": digest(__file__), "request_sha256": os.environ["F409_RECOVERY_REQUEST_SHA256"],
        "acceptance": "none; transport and per-module dependency progress only",
    })


def unwrap_checkpoint(zip_path, work, qualification):
    with zipfile.ZipFile(zip_path) as archive:
        entries = archive.infolist()
        expected = {"archive.json", "inventory.json", "project-checkpoint.tar.gz"}
        require(len(entries) == 3 and {e.filename for e in entries} == expected,
                "Unexpected checkpoint ZIP members")
        for item in entries:
            canonical(item.filename)
            mode = (item.external_attr >> 16) & 0xFFFF
            require(not item.is_dir() and stat.S_IFMT(mode) in (0, stat.S_IFREG)
                    and not item.flag_bits & 1, "ZIP contains a link, special or encrypted member")
            require(item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "Unexpected ZIP compression")
        require(archive.getinfo("project-checkpoint.tar.gz").file_size == GZIP_BYTES,
                "Inner gzip length differs")
        for name in ("archive.json", "inventory.json"):
            require(archive.getinfo(name).file_size <= MAX_METADATA_BYTES, "ZIP metadata exceeds bound")
        archive_bytes = archive.read("archive.json")
        inventory_bytes = archive.read("inventory.json")
        require(read_json(archive_bytes) == ARCHIVE, "Authenticated export record differs")
        require(sha(inventory_bytes) == INVENTORY_SHA256, "Checkpoint inventory hash differs")
        (qualification / "original-archive.json").write_bytes(archive_bytes)
        (qualification / "original-inventory.json").write_bytes(inventory_bytes)
        target = work / "project-checkpoint.tar.gz"
        h = hashlib.sha256()
        total = 0
        with archive.open("project-checkpoint.tar.gz") as source, target.open("xb") as output:
            for block in iter(lambda: source.read(1024 * 1024), b""):
                total += len(block)
                require(total <= GZIP_BYTES, "Inner gzip exceeds exact bound")
                h.update(block)
                output.write(block)
        require(total == GZIP_BYTES and h.hexdigest() == GZIP_SHA256, "Inner gzip identity differs")
    return target, inventory_bytes, read_json(inventory_bytes)


def validate_inventory(inventory):
    require(inventory["schema"] == "jain-transferable-project-checkpoint/v1"
            and inventory["repository"] == REPOSITORY and inventory["logical_base"] == LOGICAL_BASE
            and inventory["producer_marker"] == MARKER
            and inventory["restored_cache_key"] == ARCHIVE["restored_cache_key"],
            "Checkpoint inventory identity differs")
    export = inventory["export"]
    require(export["run_id"] == str(PRODUCER_RUN) and export["run_attempt"] == str(PRODUCER_ATTEMPT)
            and export["workflow_commit"] == export["workflow_sha"] == export["head_sha"] == PRODUCER_HEAD
            and export["ref"] == "refs/heads/" + PRODUCER_BRANCH
            and export["exporter_sha256"] == EXPORTER_SHA256, "Checkpoint export provenance differs")
    files = inventory["files"]
    require(len(files) == ARCHIVE["files"] and len(inventory["accepted_modules"]) == ARCHIVE["modules"],
            "Checkpoint inventory cardinality differs")
    total = 0
    for name, row in files.items():
        canonical(name)
        require(set(row) == {"bytes", "sha256"} and type(row["bytes"]) is int
                and 0 <= row["bytes"] <= MAX_MEMBER_BYTES and HASH.fullmatch(row["sha256"]),
                "Invalid checkpoint file row")
        require(name.startswith(("build/", LIBRARY)), "Unexpected checkpoint path namespace")
        total += row["bytes"]
    require(total == inventory["uncompressed_bytes"] == ARCHIVE["uncompressed_bytes"],
            "Checkpoint inventory byte total differs")
    for module, row in inventory["accepted_modules"].items():
        require(MODULE.fullmatch(module) and row["receipt"] == f"build/receipts/{module}.json"
                and row["receipt"] in files, "Malformed accepted-module row")
        require(isinstance(row["source_and_imports"], dict)
                and all(isinstance(p, str) and HASH.fullmatch(h) for p, h in row["source_and_imports"].items()),
                "Malformed inventory input hashes")


def module_files(module):
    stem = LIBRARY + module.replace(".", "/")
    return [f"build/receipts/{module}.json", f"build/logs/{module}.log",
            *(stem + part for part in PARTS)]


def select_modules(inventory, request):
    accepted = inventory["accepted_modules"]
    requested = set(request["requested"]["base"]) | set(request["requested"]["geometry"])
    chosen, absent, incompatible = [], [], {}
    source_prefix = LOGICAL_REPO + "/"
    sources = request["sources"]
    for module in sorted(requested):
        if module not in accepted:
            absent.append(module)
            continue
        row = accepted[module]
        inputs = row["source_and_imports"]
        problems = []
        expected_project = {module, *sources[module]["project_imports"]}
        for dependency in sorted(expected_project):
            source = sources[dependency]
            if inputs.get(source_prefix + source["path"]) != source["sha256"]:
                problems.append("Current source input mismatch: " + dependency)
        for path, value in inputs.items():
            if path.startswith(source_prefix + "JainFirst/") and path.endswith(".lean"):
                dep = path[len(source_prefix):-5].replace("/", ".")
                if dep not in sources or value != sources[dep]["sha256"]:
                    problems.append("Additional project source mismatch: " + dep)
        if problems:
            require(module not in request["requested"]["base"],
                    "Base dependency source mismatch: " + module + "; " + "; ".join(problems))
            incompatible[module] = problems
            continue
        require(set(module_files(module)) <= set(inventory["files"]),
                "Present requested module has incomplete physical inventory: " + module)
        chosen.append(module)
    require(chosen, "No matching dependency outputs in checkpoint")
    # Check all reachable project source identities, including unchanged modules
    # above a changed source. Missing producer receipts remain explicit inputs
    # to the later consumer review; they never become an acceptance claim.
    closure_report = {}
    for root in chosen:
        queue, seen, problems, unavailable = [root], set(), [], []
        while queue:
            module = queue.pop()
            if module in seen:
                continue
            seen.add(module)
            source = sources[module]
            if module in accepted:
                value = accepted[module]["source_and_imports"].get(source_prefix + source["path"])
                if value != source["sha256"]:
                    problems.append(module)
            else:
                unavailable.append(module)
            queue.extend(source["project_imports"])
        if problems:
            require(root not in request["requested"]["base"],
                    "Base dependency has changed producer source closure: " + root)
            incompatible[root] = ["Changed recursive project source: " + m for m in sorted(problems)]
        closure_report[root] = {"project_sources": len(seen), "changed_sources": sorted(problems),
                                "producer_receipts_unavailable": sorted(unavailable)}
    chosen = [module for module in chosen if module not in incompatible]
    require(chosen, "All available dependency outputs have incompatible sources")
    return chosen, absent, incompatible, closure_report


def check_receipt(module, raw, inventory, request):
    q = read_json(raw)
    require(q["module"] == module and q["exit_code"] == 0 and q["stable"] is True
            and q["all_six_artifacts"] is True, "Unsuccessful or incomplete receipt: " + module)
    require(q["source_and_imports_before"] == q["source_and_imports_after"]
            == inventory["accepted_modules"][module]["source_and_imports"],
            "Receipt/inventory input snapshots differ: " + module)
    require(q["compilerDistribution"] == {"release": "v4.36.0", "lean_binary_sha256": COMPILER_SHA256},
            "Receipt compiler identity differs: " + module)
    require(q.get("verificationKind") != "exact-input-shared-project-reuse",
            "Unqualified copied producer receipt: " + module)
    require(q["cwd"] == LOGICAL_REPO and isinstance(q["command"], list)
            and q["command"][0] == LOGICAL_LEAN
            and q["command"][-1] == LOGICAL_REPO + "/" + request["sources"][module]["path"],
            "Receipt compiler/source command differs: " + module)
    for flag, extension in (("-o", ".olean"), ("-i", ".ilean")):
        require(q["command"].count(flag) == 1, "Receipt output flag differs")
        position = q["command"].index(flag)
        require(position + 1 < len(q["command"])
                and q["command"][position + 1] == LOGICAL_BASE + "/" + LIBRARY
                + module.replace(".", "/") + extension, "Receipt output command differs")
    inputs = q["source_and_imports_after"]
    for config in request["configuration"].values():
        require(inputs.get(LOGICAL_REPO + "/" + config["path"]) == config["sha256"],
                "Receipt configuration differs: " + module)
    paths = module_files(module)
    expected_artifacts = {LOGICAL_BASE + "/" + p: inventory["files"][p]["sha256"] for p in paths[2:]}
    require(q["artifacts"] == expected_artifacts, "Receipt six-part output identities differ: " + module)
    require(q["log_sha256"] == inventory["files"][paths[1]]["sha256"], "Receipt log hash differs")
    history = []
    if "memoryRetry" in q:
        items = q["memoryRetry"].get("history", {})
        require(set(items) == {"receipt", "log"}, "Retry history pair differs")
        for row in items.values():
            require(row["path"].startswith(LOGICAL_BASE + "/build/receipts/history/"),
                    "Retry history escapes original namespace")
            path = canonical(row["path"][len(LOGICAL_BASE) + 1:])
            require(path in inventory["files"] and inventory["files"][path]["sha256"] == row["sha256"],
                    "Retry history hash differs")
            history.append(path)
        require(len(set(history)) == 2, "Duplicate retry history member")
    imported = {}
    prefix = LOGICAL_BASE + "/"
    for path, value in inputs.items():
        if not any(path.endswith(part) for part in PARTS):
            continue
        relative = path[len(prefix):] if path.startswith(prefix) else None
        if relative is not None and relative.startswith(LIBRARY):
            if relative in inventory["files"]:
                require(inventory["files"][relative]["sha256"] == value,
                        "Present project import identity differs: " + module + " -> " + relative)
                status = "matches-authenticated-full-checkpoint-inventory"
            else:
                status = "unresolved-project-output-absent-from-checkpoint"
        else:
            status = "external-output-identity-preserved-consumer-comparison-required"
        imported[path] = {"sha256": value, "checkpoint_member": relative, "status": status}
    return q, history, imported


def stream_selected(gzip_path, inventory_bytes, inventory, request, chosen, selected_root):
    files = inventory["files"]
    wanted = {"build/ci-cache-pin.json"}
    wanted.update(p for module in chosen for p in module_files(module))
    require(sum(files[p]["bytes"] for p in wanted) <= MAX_SELECTED_BYTES, "Selected bytes exceed bound")
    receipts = {f"build/receipts/{module}.json": module for module in chosen}
    seen, materialized, imported, receipt_reports = set(), {}, {}, {}
    total = 0
    with tarfile.open(gzip_path, mode="r|gz") as archive:
        for item in archive:
            name = canonical(item.name)
            require(name not in seen, "Duplicate inner tar member")
            seen.add(name)
            require(item.isfile() and not item.issym() and not item.islnk()
                    and not item.sparse and not any("sparse" in key.lower() for key in item.pax_headers),
                    "Linked or special inner tar member")
            require(0 <= item.size <= MAX_MEMBER_BYTES, "Inner member exceeds bound")
            if name == "inventory.json":
                require(item.size == len(inventory_bytes), "Inner inventory byte count differs")
                expected = {"bytes": len(inventory_bytes), "sha256": INVENTORY_SHA256}
            else:
                require(name in files, "Uninventoried inner tar member")
                expected = files[name]
                total += item.size
                require(total <= ARCHIVE["uncompressed_bytes"], "Inner tar exceeds byte bound")
            require(item.size == expected["bytes"], "Inner member size differs")
            capture = name in wanted
            target = safe_new_file(selected_root, name) if capture else None
            handle = target.open("xb") if target is not None else None
            metadata = bytearray() if name in receipts or name in ("build/ci-cache-pin.json", "inventory.json") else None
            h, count = hashlib.sha256(), 0
            source = archive.extractfile(item)
            require(source is not None, "Missing regular member stream")
            try:
                for block in iter(lambda: source.read(1024 * 1024), b""):
                    count += len(block)
                    require(count <= item.size, "Member exceeds declared length")
                    h.update(block)
                    if handle is not None:
                        handle.write(block)
                    if metadata is not None:
                        require(count <= MAX_METADATA_BYTES, "Selected metadata exceeds bound")
                        metadata.extend(block)
            finally:
                source.close()
                if handle is not None:
                    handle.close()
            require(count == expected["bytes"] and h.hexdigest() == expected["sha256"],
                    "Actual inner member bytes differ: " + name)
            if capture:
                materialized[name] = expected
            if name == "inventory.json":
                require(bytes(metadata) == inventory_bytes, "Inner/outer inventories differ")
            if name == "build/ci-cache-pin.json":
                require(read_json(metadata) == MARKER, "Actual current checkpoint marker differs")
            if name in receipts:
                module = receipts[name]
                q, history, imported[module] = check_receipt(module, metadata, inventory, request)
                # The pinned exporter writes each selected receipt before its history.
                require(not set(history).intersection(seen), "Retry history precedes its selecting receipt")
                wanted.update(history)
                require(sum(files[p]["bytes"] for p in wanted) <= MAX_SELECTED_BYTES,
                        "Selected retry history exceeds total bound")
                receipt_reports[module] = {"receipt": name, "receipt_sha256": sha(metadata),
                    "source_sha256": request["sources"][module]["sha256"],
                    "compiler_sha256": COMPILER_SHA256, "outputs": q["artifacts"],
                    "log": f"build/logs/{module}.log", "log_sha256": q["log_sha256"],
                    "warningAsError": q.get("warningAsError"), "retry_history": history,
                    "status": "exact-receipt-and-output-transport-only"}
    require(seen == set(files) | {"inventory.json"}
            and total == ARCHIVE["uncompressed_bytes"], "Inner tar inventory is incomplete")
    require(set(materialized) == wanted and set(receipt_reports) == set(chosen),
            "Selected output/receipt/log/history extraction is incomplete")
    return materialized, imported, receipt_reports


class ChunkWriter:
    def __init__(self, directory):
        self.directory, self.handle = directory, None
        self.parts, self.total, self.current_bytes = [], 0, 0
        self.overall, self.current = hashlib.sha256(), hashlib.sha256()

    def _finish(self):
        if self.handle is not None:
            self.handle.close()
            self.parts.append({"path": f"part-{len(self.parts):04d}.bin",
                               "bytes": self.current_bytes, "sha256": self.current.hexdigest()})
            self.handle = None

    def write(self, data):
        length = len(data)
        while data:
            if self.handle is None:
                require(len(self.parts) < MAX_CHUNKS, "Compressed recovery exceeds chunk bound")
                self.handle = (self.directory / f"part-{len(self.parts):04d}.bin").open("xb")
                self.current_bytes, self.current = 0, hashlib.sha256()
            take = min(len(data), CHUNK_BYTES - self.current_bytes)
            block, data = data[:take], data[take:]
            self.handle.write(block)
            self.current.update(block)
            self.overall.update(block)
            self.current_bytes += take
            self.total += take
            if self.current_bytes == CHUNK_BYTES:
                self._finish()
        return length

    def flush(self):
        if self.handle is not None:
            self.handle.flush()

    def tell(self):
        return self.total

    def close(self):
        self._finish()


def pack(payload, upload):
    members = {}
    for path in sorted(payload.rglob("*")):
        require(not path.is_symlink(), "Linked payload member")
        if path.is_file():
            name = canonical(str(path.relative_to(payload)))
            members[name] = {"bytes": path.stat().st_size, "sha256": digest(path)}
    require(sum(row["bytes"] for row in members.values()) <= MAX_SELECTED_BYTES + MAX_METADATA_BYTES,
            "Final payload exceeds bound")
    writer = ChunkWriter(upload)
    try:
        with gzip.GzipFile(filename="", mode="wb", fileobj=writer, compresslevel=6, mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as archive:
                for name, row in sorted(members.items()):
                    path = payload / name
                    require(path.stat().st_size == row["bytes"] and digest(path) == row["sha256"],
                            "Qualified payload changed before packing")
                    info = tarfile.TarInfo(name)
                    info.size, info.mode, info.mtime = row["bytes"], 0o644, 0
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    with path.open("rb") as handle:
                        archive.addfile(info, handle)
        writer.close()
    finally:
        writer.close()
    require(writer.parts and all(0 < part["bytes"] <= CHUNK_BYTES for part in writer.parts),
            "Invalid recovery chunks")
    return {"bytes": writer.total, "sha256": writer.overall.hexdigest(), "parts": writer.parts,
            "files": members, "format": "deterministic PAX tar; gzip level 6, mtime 0; raw contiguous chunks"}


def main():
    event, request_path, request = guard_and_request()
    root = Path(os.environ["RUNNER_TEMP"]) / (
        "jain-f409-checkpoint-recovery-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"])
    require(not root.exists(), "Refusing to reuse a recovery workspace")
    root.mkdir(mode=0o700)
    try:
        require(shutil.disk_usage(root).free >= 10 * 1024**3, "Insufficient private recovery disk reserve")
        work, payload, upload = root / "input", root / "payload", root / "upload"
        for directory in (work, payload, upload):
            directory.mkdir()
        qualification, selected = payload / "qualification", payload / "selected"
        qualification.mkdir()
        selected.mkdir()
        (qualification / "request.json").write_bytes(request_path.read_bytes())
        provider_checks(qualification, request, event)
        zip_path = work / "checkpoint.zip"
        download(f"repos/{REPOSITORY}/actions/artifacts/{ARTIFACT_ID}/zip", zip_path, ZIP_BYTES, ZIP_SHA256)
        gzip_path, inventory_bytes, inventory = unwrap_checkpoint(zip_path, work, qualification)
        validate_inventory(inventory)
        chosen, absent, incompatible, source_closure = select_modules(inventory, request)
        materialized, imported, receipt_reports = stream_selected(
            gzip_path, inventory_bytes, inventory, request, chosen, selected)
        write_json(qualification / "imported-output-identities.json", {
            "scope": "Exact original consumed identities; checkpoint matches are verified. Absent project and external outputs require explicit comparison with the later consumer namespace.",
            "mathematical_acceptance": False, "consumer_namespace_adoption": False, "modules": imported})
        write_json(qualification / "module-receipt-review.json", receipt_reports)
        write_json(qualification / "project-source-closure-review.json", source_closure)
        selection = {"status": "qualified-transport-only", "requested_modules": request["requested"],
            "selected_modules": chosen, "unavailable_modules": absent, "incompatible_geometry_modules": incompatible,
            "selected_files": materialized, "selected_bytes": sum(v["bytes"] for v in materialized.values()),
            "entire_inner_inventory_rehashed": True, "inner_regular_files": len(inventory["files"]) + 1,
            "compiler_invocations": 0, "cache_adoption": False, "mathematical_acceptance": False,
            "owned_outputs_included": False,
            "consumer_requirement": "Verify every consumed import against the actual intended namespace, supply unresolved dependencies or rebuild affected consumers, and keep fresh owned-root/audit checks."}
        write_json(qualification / "selection.json", selection)
        packed = pack(payload, upload)
        manifest = {"schema": "jain-f409-checkpoint-subset-transport/v1", "status": "qualified-transport-only",
            "original_zip": {"artifact": ARTIFACT_ID, "bytes": ZIP_BYTES, "sha256": ZIP_SHA256},
            "original_inner_gzip": {"bytes": GZIP_BYTES, "sha256": GZIP_SHA256},
            "original_inventory_sha256": INVENTORY_SHA256, "original_producer_marker": MARKER,
            "current_source_commit": request["source_commit"], "request_sha256": digest(request_path),
            "selected_module_count": len(chosen), "unavailable_module_count": len(absent),
            "incompatible_geometry_module_count": len(incompatible), "transfer": packed,
            "cache_adoption": False, "mathematical_acceptance": False,
            "reassembly": "Authenticate each separate artifact; concatenate raw part-*.bin in manifest order; verify complete gzip bytes/SHA256; extract only into an empty private quarantine with the listed regular-file inventory. This is not a common Lake checkpoint."}
        write_json(upload / "transport-manifest.json", manifest)
        (upload / "transport-manifest.sha256").write_text(digest(upload / "transport-manifest.json") + "  transport-manifest.json\n")
        shutil.copyfile(qualification / "selection.json", upload / "selection.json")
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
            output.write("upload_dir=" + str(upload) + "\n")
            output.write("selected_modules=" + str(len(chosen)) + "\n")
            for index in range(len(packed["parts"])):
                output.write(f"chunk_{index:04d}=true\n")
        print(json.dumps({"status": "qualified-transport-only", "modules": len(chosen),
                          "unavailable": len(absent), "chunks": len(packed["parts"]),
                          "manifest_sha256": digest(upload / "transport-manifest.json")}, sort_keys=True))
    except BaseException as error:
        write_json(root / "failure.json", {"status": "failed", "error": str(error),
            "mathematical_acceptance": False, "cache_adoption": False})
        raise


if __name__ == "__main__":
    main()
