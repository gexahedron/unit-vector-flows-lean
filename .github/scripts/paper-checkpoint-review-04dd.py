#!/usr/bin/env python3
"""Authenticate one failed-run checkpoint for later exact-source reuse.

This transfer-only inspection downloads a pinned checkpoint on this disposable
runner. It never extracts archive members, executes archive code, compiles Lean,
or accepts mathematical claims. The next consumer must repeat its full guards.
"""
import base64
import functools
import hashlib
import io
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import tarfile
import tempfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
OWN_BRANCH = "codex/paper-checkpoint-review-20261207-04dd-paper"
PRODUCER_BRANCH = "codex/native-disc-face-preglue-paper-validation-20261206-04dd-disc-paper"
PRODUCER = "a2ad8defdc0c2a886121f972edcf232a8890a0d4"
PROOF = "a1605d5dd391ea0340fd0f830a7bee8591174c8c"
EXPORTER_WORKFLOW_COMMIT = "95a40f8d3c66c66261ce9ec357a39dfd252e8b23"
EXPORTER_MERGE_BASE = "65bd7c5d26217427f29923b83d240a89d9b38039"
EXPORTER_EVENT_BASE = "f8f8ee6b8c3e0a8532ddc835149a2b9dfc7136b8"
RUN, ATTEMPT, ARTIFACT = 47722802733, 1, 16020835389
ZIP_BYTES = 924158285
TAR_BYTES = 891213355
PAYLOAD_BYTES = 2768628118
MODULE_COUNT = 3234
ZIP_SHA = "db4a8aaa72bf0a599c49b606194d596158d6ed7db3075bee975ae42175a4d2a5"
STEM = "native-disc-face-preglue-04dd-disc-paper"
PRODUCER_SCRIPTS = ".github/scripts/" + STEM
PRODUCER_WORKFLOW = ".github/workflows/" + STEM + "-validation.yml"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
BASE = "/workspace/scratch/33b22a72589c"
LOGICAL_REPO = BASE + "/unit-vector-flows-lean"
LEAN = "/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
STD3 = {"propext", "Classical.choice", "Quot.sound"}
HASH = re.compile(r"[0-9a-f]{64}")
API = "https://api.github.com/repos/" + REPOSITORY + "/"
MAX_MEMBERS, MAX_MEMBER, MAX_TOTAL = 50000, 256 * 1024**2, 1024**3


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result

    def invalid(value):
        raise ValueError("Non-finite JSON value: " + value)

    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)


def emit(kind, value):
    line = kind + " " + json.dumps(value, sort_keys=True, separators=(",", ":"))
    require(len(line) <= 100000, "Bounded report line exceeded")
    print(line, flush=True)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def api_request(path):
    require(not path.startswith(("/", "http"))
            and (".." not in path or path == "compare/" + EXPORTER_EVENT_BASE + "..." + EXPORTER_MERGE_BASE),
            "Unsafe API path")
    return urllib.request.Request(API + path, headers={
        "Accept": "application/vnd.github+json",
        "Authorization": "Bearer " + os.environ["GH_TOKEN"],
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "jain-paper-checkpoint-review-04dd-v2",
    })


def api(path):
    # Authenticated API requests never forward credentials through a redirect.
    opener = urllib.request.build_opener(NoRedirect())
    with opener.open(api_request(path), timeout=60) as response:
        data = response.read(4 * 1024**2 + 1)
    require(len(data) <= 4 * 1024**2, "API response exceeded bound")
    return unique_json(data)


def github_bytes(path, ref):
    record = api("contents/" + urllib.parse.quote(path, safe="/") + "?ref=" + ref)
    require(record["type"] == "file" and record["encoding"] == "base64",
            "Expected an exact GitHub file: " + path)
    raw = base64.b64decode("".join(record["content"].split()), validate=True)
    require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            == record["sha"], "Git blob identity differs: " + path)
    return raw


def guard():
    expected = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted",
                "RUNNER_OS": "Linux", "GITHUB_REPOSITORY": REPOSITORY,
                "GITHUB_EVENT_NAME": "pull_request", "GITHUB_HEAD_REF": OWN_BRANCH,
                "GITHUB_BASE_REF": "main"}
    require(all(os.environ.get(key) == value for key, value in expected.items()),
            "Only the owned, isolated read-only inspection PR may run")
    event = unique_json(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    require(event["pull_request"]["head"]["repo"]["full_name"] == REPOSITORY,
            "Unexpected inspection source repository")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    require(head == event["pull_request"]["head"]["sha"], "Inspection checkout is not exact")



def safe_name(name):
    path = PurePosixPath(name)
    require(isinstance(name, str) and name and "\0" not in name and "\\" not in name
            and not path.is_absolute() and all(part not in ("", ".", "..") for part in path.parts)
            and str(path) == name, "Unsafe or noncanonical archive path")
    return path


def digest_stream(reader, limit, capture=False):
    digest = hashlib.sha256()
    total = 0
    content = bytearray() if capture else None
    while True:
        block = reader.read(1024 * 1024)
        if not block:
            break
        total += len(block)
        require(total <= limit, "Stream exceeded its authenticated bound")
        digest.update(block)
        if content is not None:
            content.extend(block)
    return total, digest.hexdigest(), bytes(content) if content is not None else None


def download(path):
    opener = urllib.request.build_opener(NoRedirect())
    try:
        opener.open(api_request("actions/artifacts/" + str(ARTIFACT) + "/zip"), timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code == 302, "Artifact endpoint did not return its expected redirect")
        location = error.headers.get("Location", "")
    else:
        raise ValueError("Expected the GitHub artifact redirect")
    target = urllib.parse.urlsplit(location)
    require(target.scheme == "https" and target.hostname and not target.username and not target.password,
            "Unsafe artifact transport URL")
    digest = hashlib.sha256()
    total = 0
    # The signed storage request never receives the GitHub Authorization header.
    with urllib.request.urlopen(location, timeout=120) as reader, path.open("xb") as output:
        while True:
            block = reader.read(1024 * 1024)
            if not block:
                break
            total += len(block)
            require(total <= ZIP_BYTES, "Checkpoint exceeded the exact provider byte bound")
            digest.update(block)
            output.write(block)
    require(total == ZIP_BYTES and digest.hexdigest() == ZIP_SHA, "Checkpoint ZIP digest/size differs")


def main():
    guard()
    run = api("actions/runs/" + str(RUN))
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT
            and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["head_sha"] == PRODUCER and run["head_branch"] == PRODUCER_BRANCH
            and run["event"] == "pull_request" and run["path"] == PRODUCER_WORKFLOW
            and run["repository"]["id"] == run["head_repository"]["id"] == REPOSITORY_ID,
            "Exact failed producer identity differs")
    provider = api("actions/artifacts/" + str(ARTIFACT))
    require(provider["id"] == ARTIFACT and provider["expired"] is False
            and provider["size_in_bytes"] == ZIP_BYTES and provider["digest"] == "sha256:" + ZIP_SHA
            and provider["name"] == STEM + "-project-checkpoint-" + str(RUN) + "-" + str(ATTEMPT),
            "Exact checkpoint provider identity differs")
    origin = provider["workflow_run"]
    require(origin["id"] == RUN and origin["head_sha"] == PRODUCER
            and origin["head_branch"] == PRODUCER_BRANCH
            and origin["repository_id"] == origin["head_repository_id"] == REPOSITORY_ID,
            "Checkpoint producer differs")
    spec = unique_json(github_bytes(PRODUCER_SCRIPTS + "/expected-sources.json", PRODUCER))
    require(spec["source_commit"] == PROOF and len(spec["targets"]) == len(set(spec["targets"])) == 5,
            "Paper source/target pin differs")
    exporter = github_bytes(PRODUCER_SCRIPTS + "/export_checkpoint.py", PRODUCER)
    producer_workflow = github_bytes(PRODUCER_WORKFLOW, PRODUCER)
    marker = {"schema": STEM + "-exact-source-cache/v1", "source_commit": PROOF,
              "original_baseline_source": "1cabafaff1e8a0c9833e419511dd08a774218a27",
              "compiler_sha256": COMPILER, "run_id": str(RUN), "run_attempt": str(ATTEMPT),
              "scope": "Per-module receipt and full changed-source replay guards remain mandatory on restoration."}
    cache_key = STEM + "-artifact-run-" + str(RUN)
    with tempfile.TemporaryDirectory(prefix="jain-paper-checkpoint-review-04dd-v2-",
                                     dir=os.environ["RUNNER_TEMP"]) as temporary:
        checkpoint = Path(temporary) / "checkpoint.zip"
        download(checkpoint)
        with zipfile.ZipFile(checkpoint) as archive:
            members = archive.infolist()
            require(len(members) == 3 and {m.filename for m in members} ==
                    {"archive.json", "inventory.json", "project-checkpoint.tar.gz"},
                    "Checkpoint must contain exactly its three expected ZIP members")
            for member in members:
                safe_name(member.filename)
                require(not member.is_dir() and not member.flag_bits & 1
                        and stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFREG),
                        "Unsafe ZIP member type")
            require(archive.getinfo("archive.json").file_size <= 1024**2
                    and archive.getinfo("inventory.json").file_size <= 128 * 1024**2
                    and archive.getinfo("project-checkpoint.tar.gz").file_size == TAR_BYTES,
                    "Checkpoint ZIP member size bound differs")
            archive_raw = archive.read("archive.json")
            inventory_raw = archive.read("inventory.json")
            recorded, inventory = unique_json(archive_raw), unique_json(inventory_raw)
            inventory_sha = sha(inventory_raw)
            with archive.open("project-checkpoint.tar.gz") as reader:
                tar_size, tar_sha, _ = digest_stream(reader, TAR_BYTES)
            require(tar_size == TAR_BYTES and recorded["schema"] == "jain-project-checkpoint-archive/v1"
                    and recorded["archive_bytes"] == TAR_BYTES and recorded["archive_sha256"] == tar_sha
                    and recorded["inventory_sha256"] == inventory_sha
                    and recorded["modules"] == MODULE_COUNT and recorded["uncompressed_bytes"] == PAYLOAD_BYTES
                    and recorded["restored_cache_key"] == cache_key and recorded["producer_marker"] == marker
                    and recorded["export_run_id"] == str(RUN), "Outer checkpoint metadata differs")
            require(inventory["schema"] == "jain-transferable-project-checkpoint/v1"
                    and inventory["repository"] == REPOSITORY and inventory["logical_base"] == BASE
                    and inventory["restored_cache_key"] == cache_key and inventory["producer_marker"] == marker
                    and inventory["uncompressed_bytes"] == PAYLOAD_BYTES,
                    "Checkpoint inventory identity differs")
            files, accepted = inventory["files"], inventory["accepted_modules"]
            require(isinstance(files, dict) and len(files) == recorded["files"] and len(files) <= MAX_MEMBERS
                    and isinstance(accepted, dict) and len(accepted) == MODULE_COUNT,
                    "Checkpoint file/module counts differ")
            excluded = inventory["excluded_modules"]
            require(isinstance(excluded, dict) and set(excluded) ==
                    {"JainFirst.Floer.V4.PairExistence.RoundGraphRelativeRealizedStripChart"}
                    and all(isinstance(reason, str) and reason for reason in excluded.values()),
                    "Unexpected excluded module inventory")
            for name, entry in files.items():
                safe_name(name)
                require(isinstance(entry, dict) and set(entry) == {"bytes", "sha256"}
                        and type(entry["bytes"]) is int and 0 <= entry["bytes"] <= PAYLOAD_BYTES
                        and isinstance(entry["sha256"], str) and HASH.fullmatch(entry["sha256"]),
                        "Invalid checkpoint file inventory row")
            require(sum(entry["bytes"] for entry in files.values()) == PAYLOAD_BYTES,
                    "Checkpoint inventory byte sum differs")
            execution = inventory["export"]
            require(execution["run_id"] == str(RUN) and execution["run_attempt"] == str(ATTEMPT)
                    and execution["head_sha"] == PRODUCER and execution["exporter_sha256"] == sha(exporter)
                    and execution["workflow_commit"] == execution["workflow_sha"]
                    and re.fullmatch(r"[0-9a-f]{40}", execution["workflow_commit"])
                    and execution["ref"] == "refs/pull/49/merge",
                    "Immutable exporter execution identity differs")
            # The event retained an earlier main tip; bind both historical tips exactly.
            require(execution["workflow_commit"] == EXPORTER_WORKFLOW_COMMIT
                    and execution["base_sha"] == EXPORTER_EVENT_BASE,
                    "Pinned exporter workflow/event-base identity differs: " +
                    json.dumps({"workflow_commit": execution["workflow_commit"],
                                "recorded_event_base_sha": execution["base_sha"]}, sort_keys=True))
            commit = api("git/commits/" + EXPORTER_WORKFLOW_COMMIT)
            require(commit["sha"] == EXPORTER_WORKFLOW_COMMIT
                    and [p["sha"] for p in commit["parents"]] == [EXPORTER_MERGE_BASE, PRODUCER]
                    and github_bytes(PRODUCER_WORKFLOW, execution["workflow_sha"]) == producer_workflow,
                    "Executed exporter workflow does not bind its two exact parents and helper bytes: " +
                    json.dumps({"workflow_commit": execution["workflow_commit"],
                                "recorded_event_base_sha": execution["base_sha"],
                                "actual_parent_shas": [p["sha"] for p in commit["parents"]]}, sort_keys=True))
            ancestry = api("compare/" + EXPORTER_EVENT_BASE + "..." + EXPORTER_MERGE_BASE)
            require(ancestry["status"] == "ahead" and ancestry["ahead_by"] == 12
                    and ancestry["behind_by"] == 0 and ancestry["total_commits"] == 12
                    and ancestry["base_commit"]["sha"] == EXPORTER_EVENT_BASE
                    and ancestry["merge_base_commit"]["sha"] == EXPORTER_EVENT_BASE,
                    "Recorded event base is not the pinned twelve-commit ancestor of the actual merge base")
            selected = {"build/ci-cache-pin.json"}
            receipt_modules = set()
            current_modules = []
            retry_modules = []
            strict_owned = []

            def check_receipt(name, raw):
                q = unique_json(raw)
                module = q.get("module")
                require(isinstance(module, str) and re.fullmatch(r"JainFirst(?:\.[A-Za-z0-9_]+)*", module)
                        and module in accepted and module not in receipt_modules
                        and name == "build/receipts/" + module + ".json", "Unexpected receipt identity")
                require(type(q.get("exit_code")) is int and q["exit_code"] == 0 and q.get("stable") is True
                        and isinstance(q.get("source_and_imports_after"), dict)
                        and q.get("source_and_imports_before") == q["source_and_imports_after"]
                        and q.get("all_six_artifacts") is True
                        and q.get("verificationKind") != "exact-input-shared-project-reuse",
                        "Exported module is not a stable successful receipt: " + module)
                row = accepted[module]
                require(set(row) == {"receipt", "source_and_imports", "warningAsError"}
                        and row["receipt"] == name and row["source_and_imports"] == q["source_and_imports_after"]
                        and row["warningAsError"] == q.get("warningAsError"),
                        "Accepted-module row differs from receipt: " + module)
                stem = LOGICAL_REPO + "/.lake/build/lib/lean/" + module.replace(".", "/")
                paths = [stem + suffix for suffix in PARTS]
                require(set(q.get("artifacts", {})) == set(paths), "Recorded six output paths differ")
                selected.add(name)
                for path in paths:
                    relative = path.removeprefix(BASE + "/")
                    require(relative in files and files[relative]["sha256"] == q["artifacts"][path],
                            "Output hash differs from successful receipt: " + module)
                    selected.add(relative)
                log = "build/logs/" + module + ".log"
                require(log in files and files[log]["sha256"] == q.get("log_sha256"),
                        "Compiler log hash differs from successful receipt: " + module)
                selected.add(log)
                if "memoryRetry" in q:
                    history = q["memoryRetry"]["history"]
                    require(set(history) == {"receipt", "log"}, "Retry history keys differ")
                    pair = []
                    for item in history.values():
                        path = item["path"]
                        require(isinstance(path, str) and path.startswith(BASE + "/build/receipts/history/"),
                                "Retry history path escapes the producer receipt directory")
                        relative = path.removeprefix(BASE + "/")
                        safe_name(relative)
                        require(relative in files and files[relative]["sha256"] == item["sha256"],
                                "Retry history hash differs")
                        pair.append(relative)
                        selected.add(relative)
                    require(len(set(pair)) == 2, "Retry history pair is duplicated")
                    retry_modules.append(module)
                ci = q.get("ciExecution", {})
                if ci.get("GITHUB_RUN_ID") == str(RUN):
                    require(ci.get("GITHUB_RUN_ATTEMPT") == str(ATTEMPT)
                            and ci.get("GITHUB_SHA") == ci.get("CONSERVATION_CI_WORKFLOW_SHA") ==
                                execution["workflow_commit"], "Current module execution identity differs")
                    current_modules.append(module)
                    if module in spec["targets"] and q.get("warningAsError") is True:
                        strict_owned.append(module)
                receipt_modules.add(module)

            seen, total, appended, marker_seen = set(), 0, False, False
            receipt_pattern = re.compile(r"build/receipts/JainFirst(?:\.[A-Za-z0-9_]+)*\.json")
            with archive.open("project-checkpoint.tar.gz") as compressed:
                with tarfile.open(fileobj=compressed, mode="r|gz") as contents:
                    for member in contents:
                        safe_name(member.name)
                        require(member.isfile() and not member.issparse() and not member.linkname,
                                "Checkpoint tar contains a non-regular member")
                        if member.name == "inventory.json":
                            require(not appended and seen == set(files) and member.size == len(inventory_raw),
                                    "Appended inventory is duplicate, premature, or changed")
                            with contents.extractfile(member) as reader:
                                size, digest, _ = digest_stream(reader, member.size)
                            require(size == len(inventory_raw) and digest == inventory_sha,
                                    "Appended inventory hash differs")
                            appended = True
                            continue
                        require(not appended and member.name in files and member.name not in seen
                                and member.size == files[member.name]["bytes"],
                                "Unsafe, duplicate, unlisted, or late checkpoint member")
                        capture = member.name == "build/ci-cache-pin.json" or bool(receipt_pattern.fullmatch(member.name))
                        if capture:
                            require(member.size <= 64 * 1024**2, "Receipt/marker exceeds review bound")
                        with contents.extractfile(member) as reader:
                            size, digest, raw = digest_stream(reader, member.size, capture)
                        require(size == member.size and digest == files[member.name]["sha256"],
                                "Checkpoint member hash differs: " + member.name)
                        seen.add(member.name)
                        total += member.size
                        require(total <= PAYLOAD_BYTES, "Checkpoint payload exceeded bound")
                        if member.name == "build/ci-cache-pin.json":
                            require(not marker_seen and unique_json(raw) == marker, "Producer marker bytes differ")
                            marker_seen = True
                        elif receipt_pattern.fullmatch(member.name):
                            check_receipt(member.name, raw)
                # Drain the ZIP member so its CRC/end-of-member checks also run.
                while compressed.read(1024 * 1024):
                    pass
            require(appended and marker_seen and seen == set(files) == selected
                    and total == PAYLOAD_BYTES and receipt_modules == set(accepted),
                    "Checkpoint member/receipt closure is incomplete")
    guard()
    pin = {"archive_bytes": ZIP_BYTES, "archive_sha256": ZIP_SHA, "artifact_id": ARTIFACT,
           "file_count": len(files), "head_sha": PRODUCER, "inventory_sha256": inventory_sha,
           "module_count": MODULE_COUNT, "run_id": RUN, "tar_bytes": TAR_BYTES,
           "tar_sha256": tar_sha, "uncompressed_bytes": PAYLOAD_BYTES, "run_conclusion": "failure"}
    emit("CHECKPOINT_PIN", pin)
    emit("CHECKPOINT_RESTORE_MARKER", marker)
    emit("CHECKPOINT_RESULT", {"status": "TRANSFER_VERIFIED", "mathematical_acceptance": False,
         "producer_run": RUN, "producer_helper": PRODUCER, "producer_proof": PROOF,
         "archive_metadata_sha256": sha(archive_raw), "exporter_sha256": sha(exporter),
         "files_verified": len(files), "total_regular_members": len(files) + 1,
         "successful_receipts": len(receipt_modules), "bound_output_parts": 6 * len(receipt_modules),
         "current_producer_receipt_modules": sorted(current_modules),
         "retry_history_modules": sorted(retry_modules), "excluded_modules": excluded,
         "strict_owned_targets_present": sorted(strict_owned),
         "scope": "Authenticated failed-run checkpoint transport and successful receipt/output/log/history byte bindings only. The next consumer must repeat every current source, import, compiler recipe, six-output and changed-source descendant replay guard. No mathematical acceptance is granted."})


if __name__ == "__main__":
    main()
