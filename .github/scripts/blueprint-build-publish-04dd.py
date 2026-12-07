#!/usr/bin/env python3
"""Reproduce exact reviewed metadata and publish it only to a new isolated ref.

The read-only build job runs the immutable reviewed JS transform followed by the
actual normal blueprint builder. The separate writer authenticates this run's
artifact and compares every published byte with the reviewed configuration.
Neither job updates main. A disabled configuration cannot build or publish.
"""
import argparse
import base64
import collections
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tempfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
HELPER_BRANCH = "codex/blueprint-build-helper-20261206-04dd"
SCRIPT = ".github/scripts/blueprint-build-publish-04dd.py"
CONFIG = ".github/scripts/blueprint-build-publish-04dd.json"
WORKFLOW = ".github/workflows/blueprint-build-publish-04dd.yml"
DRIVER = ".github/scripts/apply-accepted-metadata-04dd.cjs"
TRANSFORM_COMMIT = "385cd6949aef8d030f757ebb1413643dc077083a"
TRANSFORM = ".github/scripts/prepare-accepted-metadata-04dd.js"
SPECIFICATION = ".github/scripts/prepare-accepted-metadata-04dd.json"
TRANSFORM_SHA256 = "38f78bc8dcaaf2ea9beff9922e660e2eeb7bc3fb88fcaf6026859b109e8bf850"
SPECIFICATION_SHA256 = "376ee51f179f6eab201d0af6cc9c10530502e72e0429184952928f3358d2fb59"
DRIVER_SHA256 = "fcf5aadc77c983a1fa0c139a8ae05f99e9ecca5b2f7f508ed16e663c40163eb0"
COMMON = {
    "blueprint/README.md", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/manifest.json", "blueprint/coordination.md",
    "blueprint/dependency_graph.svg", "blueprint/evidence/complete-source-audit.json",
    "blueprint/index.html", "blueprint/math-references.json", "blueprint/milestones.json",
}
OUTPUTS = {
    "face": COMMON | {
        "blueprint/atomic/decisions.json", "blueprint/atomic/history/disc-preglue-04dd-before.json",
        "blueprint/frozen.json", "blueprint/frozen.lock.json", "blueprint/frozen_layout.json",
    },
    "ordinary": COMMON | {"blueprint/atomic/history/ordinary-coherent-04dd-before.json"},
}
TARGETS = {
    "face": "codex/accepted-disc-pregluing-metadata-hosted-20261207-04dd",
    "ordinary": "codex/accepted-ordinary-coherent-metadata-hosted-20261207-04dd",
}
RECEIPT = "build-receipt.json"  # Kept in Actions only, never committed.
SCHEMA = "jain-accepted-metadata-publish-04dd/v2"
SHA1 = re.compile(r"[0-9a-f]{40}")
SHA256 = re.compile(r"[0-9a-f]{64}")
MAX_FILE = 32 * 1024 * 1024
MAX_RECEIPT = 128 * 1024
HELPER = Path(__file__).resolve().parents[2]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def describe(data):
    return {"bytes": len(data), "sha256": digest(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}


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
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux", "Use a fresh hosted Linux runner")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_EVENT_NAME") == "pull_request", "Wrong workflow context")
    event = unique_json(regular_bytes(Path(os.environ["GITHUB_EVENT_PATH"]), 4 * 1024 * 1024))
    pull = event["pull_request"]
    head = pull["head"]
    require(pull["base"]["ref"] == "main" and pull["base"]["repo"]["full_name"] == REPO
            and head["repo"]["full_name"] == REPO and head["ref"] == HELPER_BRANCH,
            "Wrong owned helper pull request")
    helper_commit = head["sha"]
    require(isinstance(helper_commit, str) and SHA1.fullmatch(helper_commit), "Invalid helper commit")
    require(git(HELPER, "rev-parse", "HEAD").decode().strip() == helper_commit,
            "Helper checkout is not the exact pull-request head")
    for path in (SCRIPT, CONFIG, WORKFLOW, DRIVER):
        require(regular_bytes(HELPER / path) == git(HELPER, "show", helper_commit + ":" + path),
                "Helper file changed after checkout: " + path)
    require(digest(regular_bytes(HELPER / DRIVER)) == DRIVER_SHA256, "Reviewed transform driver changed")
    run = os.environ.get("GITHUB_RUN_ID", "")
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "")
    require(run.isdigit() and attempt.isdigit(), "Missing current run identity")
    return {"helper_commit": helper_commit, "run_id": run, "run_attempt": attempt}


def configuration():
    raw = regular_bytes(HELPER / CONFIG, MAX_RECEIPT)
    spec = unique_json(raw)
    require(set(spec) == {"schema", "enabled", "repository", "helper_branch", "target_branch",
                          "target_commit", "build_script_sha256", "layout_areas_sha256",
                          "acceptance_input", "expected_outputs", "expected_graph", "rendered_generated"}, "Wrong config schema")
    require(spec["schema"] == SCHEMA and spec["enabled"] is True,
            "Disabled until this exact publication configuration is reviewed")
    require(spec["repository"] == REPO and spec["helper_branch"] == HELPER_BRANCH, "Wrong repository/branch")
    acceptance = spec["acceptance_input"]
    require(set(acceptance) == {"groups", "target_commit", "review_date", "gates"}, "Wrong acceptance schema")
    require(acceptance["groups"] in (["face"], ["ordinary"]), "Select one independently accepted group")
    group = acceptance["groups"][0]
    require(spec["target_branch"] == TARGETS[group], "Publication must use the group's owned isolated branch")
    require(isinstance(spec["target_commit"], str) and SHA1.fullmatch(spec["target_commit"])
            and acceptance["target_commit"] == spec["target_commit"], "Exact integration snapshot is required")
    require(set(acceptance["gates"]) == {group}, "Acceptance must name only the selected group")
    gate = acceptance["gates"][group]
    required = {"enabled", "independent_artifact_acceptance", "full_contract_review", "proof_source_commit",
                "fresh_roots", "implementation_origins", "required_public_heads", "run_id", "report_path",
                "report_sha256", "compatibility_reviewed_target"}
    require(set(gate) == required | ({"face_edge_removal_approved"} if group == "face" else set()),
            "Acceptance gate schema differs")
    require(all(gate[name] is True for name in
                ("enabled", "independent_artifact_acceptance", "full_contract_review")), "Acceptance gate is closed")
    require(group != "face" or gate["face_edge_removal_approved"] is True, "Face dependency edit is unreviewed")
    require(gate["compatibility_reviewed_target"] == spec["target_commit"], "Missing base compatibility review")
    require(SHA1.fullmatch(gate["proof_source_commit"]) and SHA256.fullmatch(gate["report_sha256"]),
            "Invalid source/evidence pin")
    require(all(type(gate[name]) is int and gate[name] > 0 for name in
                ("fresh_roots", "implementation_origins", "required_public_heads", "run_id")), "Invalid proof scope")
    require(re.fullmatch(r"blueprint/evidence/[A-Za-z0-9_./-]+\.json", gate["report_path"])
            and ".." not in gate["report_path"], "Invalid accepted report path")
    require(re.fullmatch(r"\d{4}-\d{2}-\d{2}", acceptance["review_date"]), "A concrete review date is required")
    require(SHA256.fullmatch(spec["build_script_sha256"])
            and SHA256.fullmatch(spec["layout_areas_sha256"]), "Invalid builder or panel pin")
    require(re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{6}\+00:00", spec["rendered_generated"]),
            "Pin the reviewed HTML's generated timestamp")
    require(set(spec["expected_outputs"]) == OUTPUTS[group], "The exact reviewed output allowlist is required")
    for row in spec["expected_outputs"].values():
        require(set(row) == {"bytes", "sha256", "git_blob"} and type(row["bytes"]) is int
                and 0 < row["bytes"] <= MAX_FILE and SHA256.fullmatch(row["sha256"])
                and SHA1.fullmatch(row["git_blob"]), "Invalid expected file bytes/hash")
    graph = spec["expected_graph"]
    require(set(graph) == {"nodes", "edges", "statuses"}
            and type(graph["nodes"]) is int and type(graph["edges"]) is int
            and set(graph["statuses"]) == {"proved", "open", "conditional"}
            and all(type(value) is int and value >= 0 for value in graph["statuses"].values())
            and sum(graph["statuses"].values()) == graph["nodes"], "Invalid expected graph counts")
    return spec, digest(raw)


def validate():
    identity = context()
    spec, _ = configuration()
    require(spec["target_commit"] != identity["helper_commit"], "Helper cannot be its metadata target")
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
        output.write("target_commit=" + spec["target_commit"] + "\n")
        output.write("transform_commit=" + TRANSFORM_COMMIT + "\n")
    print("Validated immutable integration snapshot " + spec["target_commit"])


def graph_counts(source):
    graph = unique_json(regular_bytes(source / "blueprint/milestones.json"))
    return {"nodes": len(graph["nodes"]), "edges": sum(len(n["needs"]) for n in graph["nodes"]),
            "statuses": dict(collections.Counter(n["status"] for n in graph["nodes"]))}


def pin_generated_timestamp(source, expected):
    """Change only the builder's volatile display timestamp, then hash all bytes."""
    path = source / "blueprint/index.html"
    text = regular_bytes(path).decode("utf-8")
    matches = list(re.finditer(r"^const data = (.*);$", text, re.MULTILINE))
    require(len(matches) == 1, "Expected exactly one generated blueprint data payload")
    match = matches[0]
    data = unique_json(match.group(1))
    # Match the pinned builder's existing HTML-safe serialization exactly.
    serialize = lambda value: json.dumps(value, ensure_ascii=False).replace("<", "\\u003c")
    require(serialize(data) == match.group(1), "Builder JSON serialization changed")
    actual = data["meta"]["generated"]
    require(isinstance(actual, str)
            and re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{6}\+00:00", actual),
            "Builder generated timestamp has an unexpected format")
    data["meta"]["generated"] = expected
    pinned = text[:match.start(1)] + serialize(data) + text[match.end(1):]
    path.write_bytes(pinned.encode("utf-8"))
    return actual


def build(source, transform, destination):
    require(not os.environ.get("GH_TOKEN") and not os.environ.get("GITHUB_TOKEN"), "Builder must receive no GitHub token")
    identity = context()
    spec, config_hash = configuration()
    source, transform = source.resolve(strict=True), transform.resolve(strict=True)
    destination = destination.resolve()
    roots = (source, transform, HELPER, destination)
    require(all(not a.is_relative_to(b) and not b.is_relative_to(a)
                for i, a in enumerate(roots) for b in roots[i + 1:]), "Use disjoint checkouts/output")
    require(not destination.exists(), "Refuse an existing output directory")
    for root, commit in ((source, spec["target_commit"]), (transform, TRANSFORM_COMMIT)):
        require(git(root, "rev-parse", "HEAD").decode().strip() == commit, "Checkout differs from immutable pin")
        require(not git(root, "status", "--porcelain=v1", "--untracked-files=all"), "Checkout must start clean")
    require(not any((source / name).exists() for name in (SCRIPT, CONFIG, WORKFLOW, DRIVER)),
            "The publication helper must stay off the metadata branch")
    require(digest(regular_bytes(source / "blueprint/build.py")) == spec["build_script_sha256"], "Normal builder changed")
    require(digest(regular_bytes(source / "blueprint/layout_areas.json")) == spec["layout_areas_sha256"], "Panel layout changed")
    program, specification = regular_bytes(transform / TRANSFORM), regular_bytes(transform / SPECIFICATION)
    require(digest(program) == TRANSFORM_SHA256 and digest(specification) == SPECIFICATION_SHA256,
            "Reviewed transformation or specification changed")
    # The unchanged driver verifies the selected exact source hashes and all
    # accepted report hashes before invoking the unchanged transformation.
    environment = dict(os.environ)
    for key in ("GH_TOKEN", "GITHUB_TOKEN", "PYTHONPATH", "PYTHONHOME", "NODE_OPTIONS", "NODE_PATH"):
        environment.pop(key, None)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    logs = []
    with tempfile.TemporaryDirectory(prefix="accepted-metadata-04dd-") as temporary:
        scratch = Path(temporary)
        for name, data in {"prepare.js": program, "spec.json": specification,
                           "apply.cjs": regular_bytes(HELPER / DRIVER),
                           "acceptance.json": json.dumps(spec["acceptance_input"], ensure_ascii=False).encode("utf-8")}.items():
            (scratch / name).write_bytes(data)
        commands = (["node", str(scratch / "apply.cjs"), str(source), str(scratch / "acceptance.json")],
                    ["python3", "blueprint/build.py"])
        for command in commands:
            result = subprocess.run(command, cwd=source, env=environment, check=False,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600)
            require(len(result.stdout) + len(result.stderr) <= 65536, "Unexpectedly large build log")
            log = {"stdout": result.stdout.decode("utf-8"), "stderr": result.stderr.decode("utf-8"),
                   "exit_code": result.returncode}
            print(log["stdout"], end="")
            print(log["stderr"], end="")
            require(result.returncode == 0, "Reviewed transformation or normal blueprint builder failed")
            logs.append(log)
    actual_generated = pin_generated_timestamp(source, spec["rendered_generated"])
    require(git(source, "rev-parse", "HEAD").decode().strip() == spec["target_commit"], "Build changed the source commit")
    changed = {p.decode("utf-8") for p in
               git(source, "diff", "--name-only", "--no-renames", "-z", "HEAD").split(b"\0") if p}
    changed.update(p.decode("utf-8") for p in
                   git(source, "ls-files", "--others", "--exclude-standard", "-z").split(b"\0") if p)
    require(changed == set(spec["expected_outputs"]), "Build changed a different file set")
    files = {name: regular_bytes(source / name) for name in spec["expected_outputs"]}
    require({name: describe(data) for name, data in files.items()} == spec["expected_outputs"],
            "Build output differs from the independently reviewed bytes")
    require(graph_counts(source) == spec["expected_graph"], "Graph counts differ from the reviewed result")
    receipt = {"schema": SCHEMA, "status": "reviewed-transform-and-normal-build-passed", "repository": REPO,
               **identity, "helper_config_sha256": config_hash, "target_commit": spec["target_commit"],
               "target_branch": spec["target_branch"], "transform_commit": TRANSFORM_COMMIT,
               "transform_sha256": TRANSFORM_SHA256, "specification_sha256": SPECIFICATION_SHA256,
               "driver_sha256": DRIVER_SHA256, "build_script_sha256": spec["build_script_sha256"],
               "acceptance_input": spec["acceptance_input"], "graph": spec["expected_graph"],
               "outputs": spec["expected_outputs"], "rendered_generated": spec["rendered_generated"],
               "actual_generated": actual_generated, "logs": logs}
    receipt_bytes = (json.dumps(receipt, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")
    require(len(receipt_bytes) <= MAX_RECEIPT, "Receipt exceeds its bound")
    files[RECEIPT] = receipt_bytes
    for name, data in files.items():
        path = destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    print("BLUEPRINT_BUILD " + json.dumps({"base": spec["target_commit"], "outputs": len(files) - 1,
                                         "receipt_sha256": digest(receipt_bytes)}, sort_keys=True))


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def api(method, path, payload=None, missing_ok=False):
    require(path.startswith("/") and ".." not in path and not path.startswith("//"), "Invalid API path")
    token = os.environ.get("GH_TOKEN", "")
    require(token, "Publisher needs its scoped token")
    body = None if payload is None else json.dumps(payload, separators=(",", ":")).encode("utf-8")
    request = urllib.request.Request("https://api.github.com/repos/" + REPO + path, data=body,
        method=method, headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "Content-Type": "application/json",
        "User-Agent": "jain-blueprint-build-publish-04dd"})
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=60) as response:
            raw = response.read(8 * 1024 * 1024 + 1)
            require(len(raw) <= 8 * 1024 * 1024, "API response exceeds its bound")
            return unique_json(raw)
    except urllib.error.HTTPError as error:
        if missing_ok and method == "GET" and error.code == 404:
            return None
        raise RuntimeError("GitHub API failed: " + method + " " + path + " HTTP " + str(error.code)) from None


def artifact_files(identity, spec):
    artifact_id = os.environ.get("BUILD_ARTIFACT_ID", "")
    artifact_digest = os.environ.get("BUILD_ARTIFACT_DIGEST", "")
    require(artifact_id.isdigit() and SHA256.fullmatch(artifact_digest), "Missing same-run artifact identity")
    run = api("GET", "/actions/runs/" + identity["run_id"])
    require(run["id"] == int(identity["run_id"]) and run["run_attempt"] == int(identity["run_attempt"])
            and run["event"] == "pull_request" and run["head_sha"] == identity["helper_commit"]
            and run["head_branch"] == HELPER_BRANCH and run["path"] == WORKFLOW
            and run["repository"]["full_name"] == REPO, "Wrong provider workflow identity")
    provider = api("GET", "/actions/artifacts/" + artifact_id)
    require(provider["id"] == int(artifact_id) and provider["expired"] is False
            and provider["name"] == "blueprint-build-04dd-" + identity["run_id"] + "-" + identity["run_attempt"]
            and provider["digest"] == "sha256:" + artifact_digest
            and provider["workflow_run"]["id"] == int(identity["run_id"])
            and provider["workflow_run"]["head_sha"] == identity["helper_commit"]
            and provider["workflow_run"]["head_branch"] == HELPER_BRANCH, "Wrong artifact provider identity")
    expected_size = provider["size_in_bytes"]
    require(type(expected_size) is int and 0 < expected_size <= 160 * 1024 * 1024, "Artifact exceeds its bound")
    request = urllib.request.Request("https://api.github.com/repos/" + REPO + "/actions/artifacts/" + artifact_id + "/zip",
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "jain-blueprint-build-publish-04dd"})
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=60):
            raise RuntimeError("Expected GitHub's authenticated artifact redirect")
    except urllib.error.HTTPError as error:
        require(error.code == 302, "Artifact endpoint returned an unexpected status")
        location = error.headers.get("Location", "")
    target = urllib.parse.urlsplit(location)
    require(target.scheme == "https" and target.hostname and not target.username and not target.password
            and target.port in (None, 443), "Unsafe signed transport URL")
    # No GitHub Authorization header is forwarded to signed artifact storage.
    with urllib.request.build_opener(NoRedirect()).open(location, timeout=60) as response:
        content = response.read(expected_size + 1)
    require(len(content) == expected_size and digest(content) == artifact_digest,
            "Downloaded ZIP differs from the provider digest/size")
    expected = set(spec["expected_outputs"]) | {RECEIPT}
    files = {}
    with zipfile.ZipFile(io.BytesIO(content)) as archive:
        members = archive.infolist()
        require(len(members) == len(expected) and {item.filename for item in members} == expected,
                "Artifact has unexpected, missing or duplicate members")
        for member in members:
            name = member.filename
            path = PurePosixPath(name)
            require(not path.is_absolute() and str(path) == name and ".." not in path.parts
                    and "\0" not in name and "\\" not in name and not member.is_dir()
                    and not member.flag_bits & 1 and stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFREG),
                    "Unsafe artifact member")
            bound = MAX_RECEIPT if name == RECEIPT else spec["expected_outputs"][name]["bytes"]
            require(0 < member.file_size <= bound, "Artifact member exceeds its bound")
            with archive.open(member) as reader:
                data = reader.read(bound + 1)
            require(len(data) == member.file_size, "Artifact member size differs")
            if name != RECEIPT:
                require(describe(data) == spec["expected_outputs"][name], "Artifact bytes differ: " + name)
            files[name] = data
    return files


def publish():
    identity = context()
    spec, config_hash = configuration()
    files = artifact_files(identity, spec)
    receipt = unique_json(files.pop(RECEIPT))
    expected_receipt = {"schema": SCHEMA, "status": "reviewed-transform-and-normal-build-passed", "repository": REPO,
                        **identity, "helper_config_sha256": config_hash, "target_commit": spec["target_commit"],
                        "target_branch": spec["target_branch"], "transform_commit": TRANSFORM_COMMIT,
                        "transform_sha256": TRANSFORM_SHA256, "specification_sha256": SPECIFICATION_SHA256,
                        "driver_sha256": DRIVER_SHA256, "build_script_sha256": spec["build_script_sha256"],
                        "acceptance_input": spec["acceptance_input"], "graph": spec["expected_graph"],
                        "outputs": spec["expected_outputs"], "rendered_generated": spec["rendered_generated"]}
    require(set(receipt) == set(expected_receipt) | {"actual_generated", "logs"}
            and all(receipt[key] == value for key, value in expected_receipt.items()), "Receipt differs from configuration/run")
    require(isinstance(receipt["actual_generated"], str)
            and re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{6}\+00:00", receipt["actual_generated"]),
            "Missing actual build timestamp")
    require(len(receipt["logs"]) == 2 and all(log["exit_code"] == 0 for log in receipt["logs"]), "Build did not pass")
    branch = spec["target_branch"]
    require(branch not in ("main", HELPER_BRANCH) and set(files) == OUTPUTS[spec["acceptance_input"]["groups"][0]],
            "Publication scope differs")
    # A new ref is created atomically. Existing branches are never patched or reset.
    ref_path = "/git/ref/heads/" + urllib.parse.quote(branch, safe="/")
    require(api("GET", ref_path, missing_ok=True) is None, "Target branch already exists; inspect it instead of overwriting")
    parent = api("GET", "/git/commits/" + spec["target_commit"])
    require(parent["sha"] == spec["target_commit"] and SHA1.fullmatch(parent["tree"]["sha"]), "Wrong parent tree")
    entries = []
    for name, data in sorted(files.items()):
        blob = api("POST", "/git/blobs", {"content": base64.b64encode(data).decode("ascii"), "encoding": "base64"})
        require(blob["sha"] == spec["expected_outputs"][name]["git_blob"], "Created blob differs")
        entries.append({"path": name, "mode": "100644", "type": "blob", "sha": blob["sha"]})
    tree = api("POST", "/git/trees", {"base_tree": parent["tree"]["sha"], "tree": entries})
    require(SHA1.fullmatch(tree["sha"]), "Invalid created tree")
    commit = api("POST", "/git/commits", {
        "message": "Publish accepted " + spec["acceptance_input"]["groups"][0] + " blueprint metadata (04dd)",
        "tree": tree["sha"], "parents": [spec["target_commit"]]})
    require(SHA1.fullmatch(commit["sha"]) and commit["tree"]["sha"] == tree["sha"]
            and [p["sha"] for p in commit["parents"]] == [spec["target_commit"]], "Wrong created commit tree/parent")
    created = api("POST", "/git/refs", {"ref": "refs/heads/" + branch, "sha": commit["sha"]})
    require(created["ref"] == "refs/heads/" + branch and created["object"]["sha"] == commit["sha"], "Wrong published ref")
    print("BLUEPRINT_PUBLISHED " + json.dumps({"branch": branch, "parent": spec["target_commit"],
          "commit": commit["sha"], "tree": tree["sha"], "paths": sorted(files)}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("validate", "build", "publish"))
    parser.add_argument("--source", type=Path)
    parser.add_argument("--transform", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.mode == "build":
        require(all((args.source, args.transform, args.output)), "Build needs separate source, transform and output paths")
        build(args.source, args.transform, args.output)
    else:
        require(args.source is None and args.transform is None and args.output is None, "This mode accepts no paths")
        validate() if args.mode == "validate" else publish()


if __name__ == "__main__":
    main()
