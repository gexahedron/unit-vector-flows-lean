#!/usr/bin/env python3
"""Build one immutable metadata checkout, then publish only its four rendered files.

This helper is kept off main. The build job has read-only repository access and
passes no GitHub credential to the normal blueprint builder. A separate job can
publish only to the exact owned metadata branch, with an immutable parent guard.
The initial configuration is deliberately disabled and cannot execute a build.
"""
import argparse
import base64
import collections
import datetime
import hashlib
import io
import json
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

REPO = "gexahedron/unit-vector-flows-lean"
HELPER_BRANCH = "codex/blueprint-build-helper-20261206-04dd"
TARGET_BRANCH = "codex/accepted-formalization-metadata-20261206-04dd"
SCRIPT = ".github/scripts/blueprint-build-publish-04dd.py"
CONFIG = ".github/scripts/blueprint-build-publish-04dd.json"
WORKFLOW = ".github/workflows/blueprint-build-publish-04dd.yml"
GENERATED = (
    "blueprint/index.html",
    "blueprint/dependency_graph.svg",
    "blueprint/archived.html",
    "blueprint/bundled.html",
)
RECEIPT = "blueprint/evidence/accepted-metadata-build-04dd.json"
FROZEN = ("blueprint/frozen.json", "blueprint/frozen_layout.json", "blueprint/frozen.lock.json",
          "blueprint/layout_areas.json")
SHA1 = re.compile(r"[0-9a-f]{40}")
SHA256 = re.compile(r"[0-9a-f]{64}")
MAX_FILE = 32 * 1024 * 1024
MAX_RECEIPT = 128 * 1024
SCHEMA = "jain-blueprint-build-publish-04dd/v1"
HELPER = Path(__file__).resolve().parents[2]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_digest(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def unique_json(data):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result

    def invalid_constant(value):
        raise RuntimeError("Nonfinite JSON constant: " + value)

    return json.loads(data, object_pairs_hook=pairs, parse_constant=invalid_constant)


def regular_bytes(path, limit=MAX_FILE):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode) and not path.is_symlink(), "Expected a regular file: " + str(path))
    require(info.st_size <= limit, "File exceeds its bound: " + str(path))
    data = path.read_bytes()
    require(len(data) == info.st_size, "File changed while reading: " + str(path))
    return data


def git(root, *args):
    result = subprocess.run(["git", "-C", str(root), *args], check=False,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
    require(result.returncode == 0, "Git inspection failed: " + " ".join(args[:2]))
    return result.stdout


def context():
    require(os.environ.get("GITHUB_ACTIONS") == "true", "Only the owned hosted workflow is allowed")
    require(os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux", "A fresh GitHub-hosted Linux runner is required")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong repository")
    require(os.environ.get("GITHUB_EVENT_NAME") == "pull_request", "Only pull-request execution is allowed")
    event = unique_json(regular_bytes(Path(os.environ["GITHUB_EVENT_PATH"]), 4 * 1024 * 1024))
    pull = event["pull_request"]
    head = pull["head"]
    require(pull["base"]["ref"] == "main"
            and pull["base"]["repo"]["full_name"] == REPO
            and head["repo"]["full_name"] == REPO
            and head["ref"] == HELPER_BRANCH, "Wrong helper pull-request identity")
    helper_commit = head["sha"]
    require(isinstance(helper_commit, str) and SHA1.fullmatch(helper_commit), "Invalid helper commit")
    require(git(HELPER, "rev-parse", "HEAD").decode().strip() == helper_commit,
            "The helper checkout is not the exact pull-request head")
    for path in (SCRIPT, CONFIG, WORKFLOW):
        require(regular_bytes(HELPER / path) == git(HELPER, "show", helper_commit + ":" + path),
                "Helper file changed after checkout: " + path)
    run = os.environ.get("GITHUB_RUN_ID", "")
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "")
    require(run.isdigit() and attempt.isdigit(), "Missing current run identity")
    return {"helper_commit": helper_commit, "run_id": run, "run_attempt": attempt}


def configuration():
    raw = regular_bytes(HELPER / CONFIG, MAX_RECEIPT)
    spec = unique_json(raw)
    require(set(spec) == {"schema", "enabled", "repository", "helper_branch", "target_branch",
                          "target_commit", "build_script_sha256", "accepted_evidence"},
            "Configuration schema differs")
    require(spec["schema"] == SCHEMA and spec["enabled"] is True,
            "This helper is disabled until accepted metadata is independently pinned")
    require(spec["repository"] == REPO and spec["helper_branch"] == HELPER_BRANCH
            and spec["target_branch"] == TARGET_BRANCH, "Configuration branch/repository scope differs")
    require(isinstance(spec["target_commit"], str) and SHA1.fullmatch(spec["target_commit"]),
            "An immutable reviewed metadata target is required")
    require(isinstance(spec["build_script_sha256"], str)
            and SHA256.fullmatch(spec["build_script_sha256"]), "The reviewed builder hash is required")
    evidence = spec["accepted_evidence"]
    require(isinstance(evidence, list) and 1 <= len(evidence) <= 12, "Accepted evidence pins are required")
    paths = set()
    for row in evidence:
        require(isinstance(row, dict) and set(row) == {"path", "sha256"}, "Malformed evidence pin")
        path = row["path"]
        require(isinstance(path, str) and path.startswith("blueprint/evidence/")
                and path.endswith(".json") and str(PurePosixPath(path)) == path
                and ".." not in PurePosixPath(path).parts and path != RECEIPT,
                "Evidence must be a canonical repository JSON path")
        require(path not in paths and isinstance(row["sha256"], str)
                and SHA256.fullmatch(row["sha256"]), "Duplicate or invalid evidence pin")
        paths.add(path)
    return spec, digest(raw)


def validate():
    identity = context()
    spec, _ = configuration()
    require(spec["target_commit"] != identity["helper_commit"], "Helper cannot be the metadata target")
    # Only a validated hexadecimal value reaches the structured checkout input.
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
        output.write("target_commit=" + spec["target_commit"] + "\n")
    print("Validated immutable metadata target " + spec["target_commit"])


def tree_inventory(directory):
    require(directory.is_dir() and not directory.is_symlink(), "Expected an artifact directory")
    files = {}
    allowed_dirs = {str(parent) for name in (*GENERATED, RECEIPT)
                    for parent in PurePosixPath(name).parents if str(parent) != "."}
    for path in directory.rglob("*"):
        relative = path.relative_to(directory).as_posix()
        require(not path.is_symlink(), "Artifact contains a symlink")
        if path.is_dir():
            require(relative in allowed_dirs, "Unexpected artifact directory: " + relative)
        else:
            limit = MAX_RECEIPT if relative == RECEIPT else MAX_FILE
            files[relative] = regular_bytes(path, limit)
    require(set(files) == set(GENERATED) | {RECEIPT}, "Artifact must contain exactly four outputs and one receipt")
    return files


def build(source, destination):
    require(not os.environ.get("GH_TOKEN") and not os.environ.get("GITHUB_TOKEN"),
            "The normal builder must receive no GitHub credential")
    identity = context()
    spec, config_hash = configuration()
    source = source.resolve(strict=True)
    destination = destination.resolve()
    require(source != HELPER and not source.is_relative_to(HELPER)
            and not HELPER.is_relative_to(source), "Metadata and helper checkouts must be disjoint")
    require(not destination.is_relative_to(source) and destination != HELPER
            and not destination.is_relative_to(HELPER), "Build artifacts must be outside both checkouts")
    require(not destination.exists(), "Refuse an existing output directory")
    require(git(source, "rev-parse", "HEAD").decode().strip() == spec["target_commit"],
            "Metadata checkout differs from its immutable pin")
    require(not git(source, "status", "--porcelain=v1", "--untracked-files=all"),
            "Metadata checkout must start clean")
    require(not any((source / name).exists() for name in (SCRIPT, CONFIG, WORKFLOW)),
            "The isolated helper must not be present in the metadata target")
    build_script = regular_bytes(source / "blueprint/build.py")
    require(digest(build_script) == spec["build_script_sha256"], "Normal builder differs from reviewed source")
    for row in spec["accepted_evidence"]:
        content = regular_bytes(source / row["path"], 8 * 1024 * 1024)
        require(digest(content) == row["sha256"], "Accepted evidence differs: " + row["path"])
        require(isinstance(unique_json(content), dict), "Accepted evidence must be a JSON object")
    frozen_before = {name: digest(regular_bytes(source / name)) for name in FROZEN}
    graph = unique_json(regular_bytes(source / "blueprint/milestones.json"))
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    command = ["python3", "blueprint/build.py"]
    environment = dict(os.environ)
    for key in ("GH_TOKEN", "GITHUB_TOKEN", "PYTHONPATH", "PYTHONHOME"):
        environment.pop(key, None)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    result = subprocess.run(command, cwd=source, env=environment, check=False,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600)
    require(len(result.stdout) + len(result.stderr) <= 65536, "Normal builder log is unexpectedly large")
    print(result.stdout.decode("utf-8"), end="")
    print(result.stderr.decode("utf-8"), end="", file=sys.stderr)
    require(result.returncode == 0, "The normal blueprint builder rejected the metadata")
    require(git(source, "rev-parse", "HEAD").decode().strip() == spec["target_commit"],
            "The metadata commit changed while building")
    changed = {p.decode("utf-8") for p in
               git(source, "diff", "--name-only", "--no-renames", "-z", "HEAD").split(b"\0") if p}
    untracked = git(source, "ls-files", "--others", "--exclude-standard", "-z")
    require(not untracked and changed <= set(GENERATED), "The builder changed something outside its four outputs")
    frozen_after = {name: digest(regular_bytes(source / name)) for name in FROZEN}
    require(frozen_before == frozen_after, "Frozen graph inputs changed")
    files = {name: regular_bytes(source / name) for name in GENERATED}
    for name in GENERATED:
        tracked = git(source, "ls-tree", "HEAD", "--", name).decode("utf-8")
        require(tracked.startswith("100644 blob "), "A generated output is not a regular tracked input: " + name)
    receipt = {
        "schema": SCHEMA, "status": "normal-blueprint-build-passed",
        "scope": "Normal blueprint metadata/reference/source/layout validation and rendering only; no Lean compilation.",
        "repository": REPO, "target_branch": TARGET_BRANCH, "target_commit": spec["target_commit"],
        **identity, "helper_config_sha256": config_hash,
        "build_script_sha256": spec["build_script_sha256"],
        "accepted_evidence": spec["accepted_evidence"], "command": command, "exit_code": result.returncode,
        "started_utc": started, "finished_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "stdout": result.stdout.decode("utf-8"), "stderr": result.stderr.decode("utf-8"),
        "frozen_inputs_sha256": frozen_after, "changed_outputs": sorted(changed),
        "nodes": len(graph["nodes"]), "edges": sum(len(n["needs"]) for n in graph["nodes"]),
        "statuses": dict(collections.Counter(n["status"] for n in graph["nodes"])),
        "outputs": {name: {"bytes": len(data), "sha256": digest(data), "git_blob_sha1": blob_digest(data)}
                    for name, data in files.items()},
    }
    receipt_bytes = (json.dumps(receipt, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")
    require(len(receipt_bytes) <= MAX_RECEIPT, "Build receipt exceeds its bound")
    files[RECEIPT] = receipt_bytes
    for name, data in files.items():
        path = destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    tree_inventory(destination)
    print("BLUEPRINT_BUILD " + json.dumps({"target_commit": spec["target_commit"],
          "outputs": len(GENERATED), "receipt_sha256": digest(receipt_bytes)}, sort_keys=True))


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def api(method, path, payload=None):
    require(path.startswith("/") and ".." not in path and not path.startswith("//"), "Invalid API path")
    token = os.environ.get("GH_TOKEN", "")
    require(token, "Publishing requires the scoped GitHub token")
    body = None if payload is None else json.dumps(payload, separators=(",", ":")).encode("utf-8")
    request = urllib.request.Request("https://api.github.com/repos/" + REPO + path, data=body,
        method=method, headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "Content-Type": "application/json",
        "User-Agent": "jain-blueprint-build-publish-04dd"})
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=60) as response:
            raw = response.read(8 * 1024 * 1024 + 1)
            require(len(raw) <= 8 * 1024 * 1024, "API response is unexpectedly large")
            return unique_json(raw)
    except urllib.error.HTTPError as error:
        raise RuntimeError("GitHub API request failed: " + method + " " + path
                           + " HTTP " + str(error.code)) from None


def verify_artifact_transport(artifact_id, provider, files):
    """Authenticate the actual ZIP bytes independently of the download action."""
    expected_size = provider["size_in_bytes"]
    require(type(expected_size) is int and 0 < expected_size <= 160 * 1024 * 1024,
            "Artifact transport size exceeds the four-output bound")
    token = os.environ.get("GH_TOKEN", "")
    require(token, "Artifact authentication requires the scoped GitHub token")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPO + "/actions/artifacts/" + artifact_id + "/zip",
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "jain-blueprint-build-publish-04dd"})
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=60):
            raise RuntimeError("Expected the authenticated GitHub artifact redirect")
    except urllib.error.HTTPError as error:
        require(error.code == 302, "Artifact endpoint returned an unexpected status")
        location = error.headers.get("Location", "")
    target = urllib.parse.urlsplit(location)
    require(target.scheme == "https" and target.hostname and not target.username and not target.password,
            "Unsafe signed artifact transport URL")
    # This fresh storage request has no GitHub Authorization header.
    content = bytearray()
    checksum = hashlib.sha256()
    with urllib.request.urlopen(location, timeout=60) as response:
        while True:
            block = response.read(1024 * 1024)
            if not block:
                break
            require(len(content) + len(block) <= expected_size, "Artifact exceeded its exact provider size")
            content.extend(block)
            checksum.update(block)
    require(len(content) == expected_size and "sha256:" + checksum.hexdigest() == provider["digest"],
            "Actual downloaded ZIP differs from the provider digest/size")
    with zipfile.ZipFile(io.BytesIO(content)) as archive:
        members = archive.infolist()
        require(len(members) == 5 and {item.filename for item in members} == set(files),
                "ZIP must contain exactly the five expected regular files")
        for member in members:
            name = member.filename
            path = PurePosixPath(name)
            require(not path.is_absolute() and str(path) == name and ".." not in path.parts
                    and "\0" not in name and "\\" not in name
                    and not member.is_dir() and not member.flag_bits & 1
                    and stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFREG),
                    "Unsafe artifact ZIP member")
            require(member.file_size == len(files[name]), "ZIP member size differs from the output")
            with archive.open(member) as reader:
                actual = reader.read(len(files[name]) + 1)
            require(actual == files[name], "ZIP member differs from the downloaded output or receipt: " + name)


def target_head():
    row = api("GET", "/git/ref/heads/" + urllib.parse.quote(TARGET_BRANCH, safe="/"))
    require(row["ref"] == "refs/heads/" + TARGET_BRANCH
            and row["object"]["type"] == "commit", "Unexpected target reference")
    return row["object"]["sha"]


def publish(directory):
    identity = context()
    spec, config_hash = configuration()
    files = tree_inventory(directory.resolve(strict=True))
    receipt = unique_json(files[RECEIPT])
    require(receipt["schema"] == SCHEMA and receipt["status"] == "normal-blueprint-build-passed"
            and receipt["repository"] == REPO and receipt["target_branch"] == TARGET_BRANCH
            and receipt["target_commit"] == spec["target_commit"]
            and receipt["helper_config_sha256"] == config_hash
            and receipt["build_script_sha256"] == spec["build_script_sha256"]
            and receipt["accepted_evidence"] == spec["accepted_evidence"]
            and receipt["command"] == ["python3", "blueprint/build.py"] and receipt["exit_code"] == 0,
            "Build receipt configuration differs")
    require(all(receipt[key] == value for key, value in identity.items()), "Artifact belongs to another run/helper")
    require(set(receipt["outputs"]) == set(GENERATED)
            and set(receipt["changed_outputs"]) <= set(GENERATED)
            and set(receipt["frozen_inputs_sha256"]) == set(FROZEN), "Build receipt file inventory differs")
    for name in GENERATED:
        data = files[name]
        require(receipt["outputs"][name] == {"bytes": len(data), "sha256": digest(data),
                                             "git_blob_sha1": blob_digest(data)}, "Artifact output differs: " + name)
    artifact_id = os.environ.get("BUILD_ARTIFACT_ID", "")
    artifact_digest = os.environ.get("BUILD_ARTIFACT_DIGEST", "")
    require(artifact_id.isdigit() and SHA256.fullmatch(artifact_digest), "Missing same-run artifact identity")
    artifact = api("GET", "/actions/artifacts/" + artifact_id)
    require(artifact["id"] == int(artifact_id) and artifact["expired"] is False
            and artifact["name"] == "blueprint-build-04dd-" + identity["run_id"] + "-" + identity["run_attempt"]
            and artifact["digest"] == "sha256:" + artifact_digest
            and artifact["workflow_run"]["id"] == int(identity["run_id"])
            and artifact["workflow_run"]["head_sha"] == identity["helper_commit"]
            and artifact["workflow_run"]["head_branch"] == HELPER_BRANCH,
            "Downloaded artifact has another provider identity")
    verify_artifact_transport(artifact_id, artifact, files)
    require(TARGET_BRANCH != "main" and TARGET_BRANCH != HELPER_BRANCH, "Refusing a protected publication target")
    require(target_head() == spec["target_commit"], "Target branch moved before publication")
    parent = api("GET", "/git/commits/" + spec["target_commit"])
    require(parent["sha"] == spec["target_commit"] and SHA1.fullmatch(parent["tree"]["sha"]),
            "Invalid immutable parent tree")
    entries = []
    for name in (*GENERATED, RECEIPT):
        data = files[name]
        blob = api("POST", "/git/blobs", {"content": base64.b64encode(data).decode("ascii"), "encoding": "base64"})
        require(blob["sha"] == blob_digest(data), "GitHub returned a different blob")
        entries.append({"path": name, "mode": "100644", "type": "blob", "sha": blob["sha"]})
    require({entry["path"] for entry in entries} == set(GENERATED) | {RECEIPT},
            "Publication exceeds the exact five-file allowlist")
    tree = api("POST", "/git/trees", {"base_tree": parent["tree"]["sha"], "tree": entries})
    require(SHA1.fullmatch(tree["sha"]), "Invalid created tree")
    commit = api("POST", "/git/commits", {
        "message": "Rebuild accepted blueprint at " + spec["target_commit"][:12] + " (04dd)",
        "tree": tree["sha"], "parents": [spec["target_commit"]]})
    require(SHA1.fullmatch(commit["sha"]) and commit["tree"]["sha"] == tree["sha"]
            and [p["sha"] for p in commit["parents"]] == [spec["target_commit"]],
            "Created commit has another tree or parent")
    # This second check and non-forced update reject concurrent branch advancement.
    require(target_head() == spec["target_commit"], "Target branch moved; prepared commit remains unreferenced")
    updated = api("PATCH", "/git/refs/heads/" + urllib.parse.quote(TARGET_BRANCH, safe="/"),
                  {"sha": commit["sha"], "force": False})
    require(updated["ref"] == "refs/heads/" + TARGET_BRANCH
            and updated["object"]["sha"] == commit["sha"], "Unexpected published reference")
    print("BLUEPRINT_PUBLISHED " + json.dumps({"branch": TARGET_BRANCH, "parent": spec["target_commit"],
          "commit": commit["sha"], "tree": tree["sha"], "paths": sorted(files)}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("validate", "build", "publish"))
    parser.add_argument("--source", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.mode == "validate":
        require(args.source is None and args.output is None, "Validate accepts no paths")
        validate()
    elif args.mode == "build":
        require(args.source is not None and args.output is not None, "Build needs separate source/output paths")
        build(args.source, args.output)
    else:
        require(args.source is None and args.output is not None, "Publish needs only the artifact directory")
        publish(args.output)


if __name__ == "__main__":
    main()
