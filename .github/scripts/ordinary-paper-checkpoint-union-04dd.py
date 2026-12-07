#!/usr/bin/env python3
"""Produce one fixed-input transfer checkpoint; never compile or accept proofs.

Both original archives are independently authenticated before selection. Copy
whole original module groups with Ordinary priority, preserve every receipt and
retry history byte, and reread the output against the input-member hash map.
The existing consumer must repeat all current-source and proof guards.
"""
import base64
import functools
import gzip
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
OWN_BRANCH = "codex/ordinary-paper-checkpoint-union-20261207-04dd"
WORKFLOW_PATH = ".github/workflows/ordinary-paper-checkpoint-union-04dd.yml"
OUTPUT_NAME = "ordinary-paper-checkpoint-union-04dd"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
BASE = "/workspace/scratch/33b22a72589c"
LOGICAL_REPO = BASE + "/unit-vector-flows-lean"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
HASH = re.compile(r"[0-9a-f]{64}")
API = "https://api.github.com/repos/" + REPOSITORY + "/"
MAX_MEMBERS = 50000
MAX_UNION_BYTES = 4_000_000_000
INPUTS = [
    {
        "label": "ordinary",
        "checkpoint": {
            "archive_bytes": 929508284,
            "archive_sha256": "2b5b06b2210ff695e8836128fde04e5d179eaf8ee174fd5e03ca6db60547fbec",
            "artifact_id": 16020285464,
            "file_count": 24763,
            "head_sha": "e198a644730efd0b3a67686c6d2a6861b3183d51",
            "inventory_sha256": "3d1f3cffc569f2f1d8e72cc8cd3d9f2e8b3ad13e6e4d77c17262f55d754ba768",
            "module_count": 2983,
            "run_conclusion": "failure",
            "run_id": 47711483761,
            "tar_bytes": 900850179,
            "tar_sha256": "33bccfec670fe5c63875a7d58493047eafbacae510e6587559ed03bdbb15b35c",
            "uncompressed_bytes": 2790656038
        },
        "restore_marker": {
            "compiler_sha256": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
            "original_baseline_source": "1cabafaff1e8a0c9833e419511dd08a774218a27",
            "run_attempt": "1",
            "run_id": "47711483761",
            "schema": "ordinary-coherent-applications-04dd-exact-source-cache/v1",
            "scope": "Per-module receipt and full changed-source replay guards remain mandatory on restoration.",
            "source_commit": "2c92468f8d495f3c9d3c7d73e2ec4715d07bcd1c"
        },
        "run_attempt": 1,
        "producer_branch": "codex/native-ordinary-coherent-applications-validation-20261206-04dd",
        "source_commit": "2c92468f8d495f3c9d3c7d73e2ec4715d07bcd1c",
        "stem": "ordinary-coherent-applications-04dd",
        "target_count": 4,
        "producer_pr": 45,
        "excluded_module": "JainFirst.Floer.V4.PairExistence.RoundGraphRelativeGenericQuotientCharts",
        "workflow_commit": "346adc658827779565f0b0fb9ad8fb8752d77a30",
        "merge_base": "381e14475b463ee02e645c7fdba773b275808149",
        "event_base": "fda2e2836ca11bc08b3ba3e8fbfb747f57df47b3",
        "ancestry_commits": 2
    },
    {
        "label": "paper",
        "checkpoint": {
            "archive_bytes": 924158285,
            "archive_sha256": "db4a8aaa72bf0a599c49b606194d596158d6ed7db3075bee975ae42175a4d2a5",
            "artifact_id": 16020835389,
            "file_count": 26497,
            "head_sha": "a2ad8defdc0c2a886121f972edcf232a8890a0d4",
            "inventory_sha256": "0b50aa0f45c8f9ac450caaafcba4fbef31bc1cea4f2410adf14649ed578bdf10",
            "module_count": 3234,
            "run_conclusion": "failure",
            "run_id": 47722802733,
            "tar_bytes": 891213355,
            "tar_sha256": "2510a0354cc3479e8459115356635ae772216fe2421268171bc169959ae208a1",
            "uncompressed_bytes": 2768628118
        },
        "restore_marker": {
            "compiler_sha256": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
            "original_baseline_source": "1cabafaff1e8a0c9833e419511dd08a774218a27",
            "run_attempt": "1",
            "run_id": "47722802733",
            "schema": "native-disc-face-preglue-04dd-disc-paper-exact-source-cache/v1",
            "scope": "Per-module receipt and full changed-source replay guards remain mandatory on restoration.",
            "source_commit": "a1605d5dd391ea0340fd0f830a7bee8591174c8c"
        },
        "run_attempt": 1,
        "producer_branch": "codex/native-disc-face-preglue-paper-validation-20261206-04dd-disc-paper",
        "source_commit": "a1605d5dd391ea0340fd0f830a7bee8591174c8c",
        "stem": "native-disc-face-preglue-04dd-disc-paper",
        "target_count": 5,
        "producer_pr": 49,
        "excluded_module": "JainFirst.Floer.V4.PairExistence.RoundGraphRelativeRealizedStripChart",
        "workflow_commit": "95a40f8d3c66c66261ce9ec357a39dfd252e8b23",
        "merge_base": "65bd7c5d26217427f29923b83d240a89d9b38039",
        "event_base": "f8f8ee6b8c3e0a8532ddc835149a2b9dfc7136b8",
        "ancestry_commits": 12
    }
]
ALLOWED_COMPARE_PATHS = frozenset("compare/" + p["event_base"] + "..." + p["merge_base"]
                                for p in INPUTS)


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
            and (".." not in path or path in ALLOWED_COMPARE_PATHS),
            "Unsafe API path")
    return urllib.request.Request(API + path, headers={
        "Accept": "application/vnd.github+json",
        "Authorization": "Bearer " + os.environ["GH_TOKEN"],
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "jain-ordinary-paper-checkpoint-union-04dd",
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


def download(path, pin):
    ARTIFACT = pin["artifact_id"]
    ZIP_BYTES = pin["archive_bytes"]
    ZIP_SHA = pin["archive_sha256"]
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


def inspect_input(config, temporary):
    guard()
    frozen = config["checkpoint"]
    RUN, ATTEMPT, ARTIFACT = frozen["run_id"], config["run_attempt"], frozen["artifact_id"]
    PRODUCER = frozen["head_sha"]
    PRODUCER_BRANCH, PROOF = config["producer_branch"], config["source_commit"]
    STEM = config["stem"]
    PRODUCER_SCRIPTS = ".github/scripts/" + STEM
    PRODUCER_WORKFLOW = ".github/workflows/" + STEM + "-validation.yml"
    ZIP_BYTES, ZIP_SHA = frozen["archive_bytes"], frozen["archive_sha256"]
    TAR_BYTES, PAYLOAD_BYTES, MODULE_COUNT = frozen["tar_bytes"], frozen["uncompressed_bytes"], frozen["module_count"]
    EXPORTER_WORKFLOW_COMMIT = config["workflow_commit"]
    EXPORTER_MERGE_BASE, EXPORTER_EVENT_BASE = config["merge_base"], config["event_base"]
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
    require(spec["source_commit"] == PROOF and len(spec["targets"]) == len(set(spec["targets"])) == config["target_count"],
            "Fixed input source/target pin differs")
    exporter = github_bytes(PRODUCER_SCRIPTS + "/export_checkpoint.py", PRODUCER)
    producer_workflow = github_bytes(PRODUCER_WORKFLOW, PRODUCER)
    marker = {"schema": STEM + "-exact-source-cache/v1", "source_commit": PROOF,
              "original_baseline_source": "1cabafaff1e8a0c9833e419511dd08a774218a27",
              "compiler_sha256": COMPILER, "run_id": str(RUN), "run_attempt": str(ATTEMPT),
              "scope": "Per-module receipt and full changed-source replay guards remain mandatory on restoration."}
    cache_key = STEM + "-artifact-run-" + str(RUN)
    checkpoint = Path(temporary) / (config["label"] + ".zip")
    download(checkpoint, frozen)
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
        require(inventory_sha == frozen["inventory_sha256"], "Reviewed input inventory digest differs")
        with archive.open("project-checkpoint.tar.gz") as reader:
            tar_size, tar_sha, _ = digest_stream(reader, TAR_BYTES)
        require(tar_sha == frozen["tar_sha256"], "Reviewed input tar digest differs")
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
        require(isinstance(files, dict) and len(files) == recorded["files"] == frozen["file_count"] and len(files) <= MAX_MEMBERS
                and isinstance(accepted, dict) and len(accepted) == MODULE_COUNT,
                "Checkpoint file/module counts differ")
        excluded = inventory["excluded_modules"]
        require(isinstance(excluded, dict) and set(excluded) ==
                {config["excluded_module"]}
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
                and execution["ref"] == "refs/pull/" + str(config["producer_pr"]) + "/merge",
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
        require(ancestry["status"] == "ahead" and ancestry["ahead_by"] == config["ancestry_commits"]
                and ancestry["behind_by"] == 0 and ancestry["total_commits"] == config["ancestry_commits"]
                and ancestry["base_commit"]["sha"] == EXPORTER_EVENT_BASE
                and ancestry["merge_base_commit"]["sha"] == EXPORTER_EVENT_BASE,
                "Recorded event base is not the pinned ancestor of the actual merge base")
        selected = {"build/ci-cache-pin.json"}
        receipt_modules = set()
        current_modules = []
        retry_modules = []
        strict_owned = []
        groups = {}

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
            group_paths = [name, log] + [path.removeprefix(BASE + "/") for path in paths]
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
                group_paths.extend(pair)
            ci = q.get("ciExecution", {})
            if ci.get("GITHUB_RUN_ID") == str(RUN):
                require(ci.get("GITHUB_RUN_ATTEMPT") == str(ATTEMPT)
                        and ci.get("GITHUB_SHA") == ci.get("CONSERVATION_CI_WORKFLOW_SHA") ==
                            execution["workflow_commit"], "Current module execution identity differs")
                current_modules.append(module)
                if module in spec["targets"] and q.get("warningAsError") is True:
                    strict_owned.append(module)
            require(len(group_paths) == len(set(group_paths)), "Duplicate group member")
            groups[module] = {"paths": sorted(group_paths), "receipt_sha256": files[name]["sha256"]}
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
    require(pin == frozen and marker == config["restore_marker"], "Accepted input pin or marker differs")
    emit("INPUT_VERIFIED", {"label": config["label"], "pin": pin,
         "successful_receipts": len(receipt_modules), "bound_output_parts": 6 * len(receipt_modules),
         "mathematical_acceptance": False})
    return {"label": config["label"], "config": config, "zip": checkpoint,
            "inventory": inventory, "groups": groups, "pin": pin}


def file_sha(path):
    with Path(path).open("rb") as reader:
        return digest_stream(reader, Path(path).stat().st_size)[1]


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def select_groups(inputs):
    """One fixed priority rule; never select or rewrite individual receipt fields."""
    require([item["label"] for item in inputs] == ["ordinary", "paper"],
            "Only the two fixed inputs in Ordinary-first order are allowed")
    owners, accepted, files, sources, groups = {}, {}, {}, {}, {}
    for item in inputs:
        original = item["inventory"]
        require(set(item["groups"]) == set(original["accepted_modules"]),
                "Verified input group coverage differs")
        for module in sorted(item["groups"]):
            if module in owners:
                continue
            owners[module] = item["label"]
            accepted[module] = original["accepted_modules"][module]
            group = item["groups"][module]
            paths = group["paths"]
            require("build/ci-cache-pin.json" not in paths and len(paths) == len(set(paths)),
                    "A module group overlaps the transfer marker or duplicates a member")
            members = {}
            for name in paths:
                safe_name(name)
                row = original["files"][name]
                require(name not in files or files[name] == row,
                        "Selected groups contain conflicting member bytes: " + name)
                require(name not in sources or sources[name] == item["label"],
                        "Distinct input groups share a selected member path: " + name)
                if name not in files:
                    files[name] = dict(row)
                    sources[name] = item["label"]
                members[name] = dict(row)
            groups[module] = {"input": item["label"],
                              "receipt_sha256": group["receipt_sha256"],
                              "members": members}
    require(set(owners) == set(inputs[0]["groups"]) | set(inputs[1]["groups"])
            and all(owners[m] == "ordinary" for m in inputs[0]["groups"]),
            "Whole-group priority or complete union differs")
    return owners, accepted, files, sources, groups


class CheckedReader:
    """Hash exactly the original selected bytes while tarfile copies them."""
    def __init__(self, reader, expected):
        self.reader, self.expected = reader, expected
        self.count, self.digest = 0, hashlib.sha256()

    def read(self, size=-1):
        block = self.reader.read(size)
        self.count += len(block)
        require(self.count <= self.expected["bytes"], "Selected member exceeded its byte bound")
        self.digest.update(block)
        return block

    def finish(self):
        require(not self.read(1) and self.count == self.expected["bytes"]
                and self.digest.hexdigest() == self.expected["sha256"],
                "Selected bytes differ from their authenticated input member")


def tar_member(name, size):
    safe_name(name)
    member = tarfile.TarInfo(name)
    member.size, member.mode, member.mtime = size, 0o644, 0
    member.uid = member.gid = 0
    member.uname = member.gname = ""
    return member


def verify_output_tar(path, files, inventory_raw):
    """Reread every output member against the selected original hashes."""
    seen, total, appended = set(), 0, False
    with tarfile.open(path, mode="r|gz") as contents:
        for member in contents:
            safe_name(member.name)
            require(member.isfile() and not member.issparse() and not member.linkname,
                    "Output tar has a non-regular member")
            if member.name == "inventory.json":
                require(not appended and seen == set(files) and member.size == len(inventory_raw),
                        "Output appended inventory is early, duplicated, or changed")
                with contents.extractfile(member) as reader:
                    size, digest, _ = digest_stream(reader, member.size)
                require(size == len(inventory_raw) and digest == sha(inventory_raw),
                        "Output appended inventory differs")
                appended = True
                continue
            require(not appended and member.name in files and member.name not in seen
                    and member.size == files[member.name]["bytes"],
                    "Output member is extra, duplicate, late, or has the wrong size")
            with contents.extractfile(member) as reader:
                size, digest, _ = digest_stream(reader, member.size)
            require(size == member.size and digest == files[member.name]["sha256"],
                    "Output member differs from its selected original bytes")
            seen.add(member.name)
            total += size
    require(appended and seen == set(files)
            and total == sum(row["bytes"] for row in files.values()),
            "Output roundtrip is incomplete")
    return total


def added_project_input_matches(owners, accepted, files):
    """Informational hashes only; this does not accept source or replay certificates."""
    result = {}
    prefix = LOGICAL_REPO + "/.lake/build/lib/lean/"
    for module in sorted(m for m in owners if owners[m] == "paper"):
        entries = {path: digest for path, digest in accepted[module]["source_and_imports"].items()
                   if path.startswith(prefix) and path.endswith(PARTS)}
        missing, different = [], []
        for path, digest in entries.items():
            relative = path.removeprefix(BASE + "/")
            if relative not in files:
                missing.append(path)
            elif files[relative]["sha256"] != digest:
                different.append(path)
        result[module] = {"project_output_inputs": len(entries),
                          "missing": sorted(missing), "different": sorted(different),
                          "all_match": not missing and not different}
    return result


def export_union(inputs, output, marker, execution):
    """Copy the immutable selected groups; generate only transfer metadata."""
    checkpoint_dir, provenance_dir = output / "checkpoint", output / "provenance"
    require(not output.exists(), "Refusing an existing union output directory")
    checkpoint_dir.mkdir(parents=True)
    provenance_dir.mkdir()
    owners, accepted, files, sources, groups = select_groups(inputs)
    marker_raw = json_bytes(marker)
    marker_name = "build/ci-cache-pin.json"
    require(marker_name not in files, "Original module data collides with the new transfer marker")
    files[marker_name] = {"bytes": len(marker_raw), "sha256": sha(marker_raw)}
    sources[marker_name] = "generated-transfer-marker"
    total = sum(row["bytes"] for row in files.values())
    require(len(files) <= MAX_MEMBERS and 1000 <= len(accepted)
            and total < MAX_UNION_BYTES, "Union exceeds the existing checkpoint bounds")
    excluded = {}
    for item in inputs:
        for module, reason in item["inventory"]["excluded_modules"].items():
            if module not in accepted and module not in excluded:
                excluded[module] = reason
    key = OUTPUT_NAME + "-artifact-run-" + execution["run_id"]
    inventory = {
        "schema": "jain-transferable-project-checkpoint/v1",
        "repository": REPOSITORY, "restored_cache_key": key,
        "producer_marker": marker, "logical_base": BASE, "export": execution,
        "files": files, "accepted_modules": accepted, "excluded_modules": excluded,
        "uncompressed_bytes": total,
        "scope": "Transfer only. Complete original successful module groups with Ordinary priority; no receipt rewriting, compilation or mathematical acceptance. Every consumer must repeat current source/import/configuration/compiler/recipe/output and recursive-replay checks, and freshly compile its owned roots.",
    }
    inventory_raw = json_bytes(inventory)
    (checkpoint_dir / "inventory.json").write_bytes(inventory_raw)
    archive = checkpoint_dir / "project-checkpoint.tar.gz"
    written = {marker_name}
    with archive.open("xb") as raw, gzip.GzipFile(filename="", mode="wb", compresslevel=3,
                                                 fileobj=raw, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as target:
            target.addfile(tar_member(marker_name, len(marker_raw)), io.BytesIO(marker_raw))
            for item in inputs:
                source_zip = item["zip"]
                require(source_zip.stat().st_size == item["pin"]["archive_bytes"]
                        and file_sha(source_zip) == item["pin"]["archive_sha256"],
                        "An authenticated source ZIP changed before copying")
                with zipfile.ZipFile(source_zip) as source:
                    with source.open("project-checkpoint.tar.gz") as member_stream:
                        with tarfile.open(fileobj=member_stream, mode="r|gz") as contents:
                            for member in contents:
                                if sources.get(member.name) != item["label"]:
                                    continue
                                safe_name(member.name)
                                require(member.isfile() and not member.issparse() and not member.linkname
                                        and member.name not in written
                                        and member.size == files[member.name]["bytes"],
                                        "Selected input member changed or was duplicated")
                                with contents.extractfile(member) as reader:
                                    checked = CheckedReader(reader, files[member.name])
                                    target.addfile(tar_member(member.name, member.size), checked)
                                    checked.finish()
                                written.add(member.name)
                        while member_stream.read(1024 * 1024):
                            pass
            require(written == set(files), "A selected original member was not copied")
            target.addfile(tar_member("inventory.json", len(inventory_raw)), io.BytesIO(inventory_raw))
    archive_sha = file_sha(archive)
    require(verify_output_tar(archive, files, inventory_raw) == total
            and file_sha(archive) == archive_sha, "Union output changed during roundtrip verification")
    recorded = {
        "schema": "jain-project-checkpoint-archive/v1",
        "archive_bytes": archive.stat().st_size, "archive_sha256": archive_sha,
        "inventory_sha256": sha(inventory_raw), "modules": len(accepted),
        "files": len(files), "uncompressed_bytes": total,
        "restored_cache_key": key, "producer_marker": marker,
        "export_run_id": execution["run_id"],
    }
    (checkpoint_dir / "archive.json").write_bytes(json_bytes(recorded))
    matches = added_project_input_matches(owners, accepted, files)
    overlapping = len(set(inputs[0]["groups"]) & set(inputs[1]["groups"]))
    counts = {
        "ordinary_modules": len(inputs[0]["groups"]), "paper_modules": len(inputs[1]["groups"]),
        "overlapping_modules": overlapping, "union_modules": len(accepted),
        "added_paper_modules": len(matches),
        "added_all_project_output_inputs_match": sum(row["all_match"] for row in matches.values()),
        "added_with_project_output_inputs": sum(row["project_output_inputs"] > 0 for row in matches.values()),
        "copied_original_members": len(files) - 1, "total_regular_members": len(files) + 1,
        "uncompressed_bytes": total,
    }
    provenance = {
        "selection_rule": "Whole original module groups; Ordinary priority on duplicate modules.",
        "inputs": [{"label": item["label"], "pin": item["pin"],
                    "restore_marker": item["config"]["restore_marker"]} for item in inputs],
        "modules": groups,
        "output_members": {name: {"input": sources[name], **files[name]} for name in sorted(files)},
        "generated_marker": marker, "export": execution, "counts": counts,
        "archive": recorded, "added_project_output_input_comparison": matches,
        "mathematical_acceptance": False,
        "scope": "Input-to-output member provenance and byte-copy verification only. Project-output comparisons are informational and do not replace any consumer validation.",
    }
    provenance_raw = json_bytes(provenance)
    (provenance_dir / "provenance.json").write_bytes(provenance_raw)
    require({p.name for p in checkpoint_dir.iterdir()} ==
            {"archive.json", "inventory.json", "project-checkpoint.tar.gz"},
            "Checkpoint artifact must contain exactly the existing three files")
    return recorded, counts, matches, sha(provenance_raw)


def main():
    guard()
    require(os.environ["UNION_CI_WORKFLOW_SHA"] == os.environ["GITHUB_SHA"],
            "The executed workflow identity differs")
    event = unique_json(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    marker = {
        "schema": "ordinary-coherent-applications-04dd-exact-source-cache/v1",
        "source_commit": INPUTS[0]["source_commit"],
        "original_baseline_source": "1cabafaff1e8a0c9833e419511dd08a774218a27",
        "compiler_sha256": COMPILER,
        "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "scope": "Per-module receipt and full changed-source replay guards remain mandatory on restoration.",
    }
    execution = {
        "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "workflow_commit": os.environ["GITHUB_SHA"], "workflow_sha": os.environ["UNION_CI_WORKFLOW_SHA"],
        "ref": os.environ["GITHUB_REF"], "head_sha": event["pull_request"]["head"]["sha"],
        "base_sha": event["pull_request"]["base"]["sha"],
        "exporter_sha256": sha(Path(__file__).read_bytes()),
    }
    output = Path(os.environ["RUNNER_TEMP"]) / OUTPUT_NAME
    with tempfile.TemporaryDirectory(prefix=OUTPUT_NAME + "-inputs-", dir=os.environ["RUNNER_TEMP"]) as temporary:
        inputs = [inspect_input(config, Path(temporary)) for config in INPUTS]
        recorded, counts, matches, provenance_sha = export_union(inputs, output, marker, execution)
    guard()
    emit("UNION_ARCHIVE", recorded)
    emit("UNION_RESULT", {"status": "TRANSFER_VERIFIED", "mathematical_acceptance": False,
         "counts": counts, "provenance_sha256": provenance_sha,
         "scope": "No compilation. Current-source/import/recipe/output/replay and owned-fresh guards remain mandatory; no consumer is launched."})
    added = sorted(matches)
    for offset in range(0, len(added), 100):
        emit("UNION_ADDED_PROJECT_INPUTS", {"offset": offset, "modules": [
            {"module": module, "all_project_output_inputs_match": matches[module]["all_match"],
             "project_output_inputs": matches[module]["project_output_inputs"]}
            for module in added[offset:offset + 100]]})


if __name__ == "__main__":
    main()
