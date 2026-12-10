#!/usr/bin/env python3
"""Extract one authenticated failed Paper diagnostic; never execute Lean or accept a proof."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
API = "https://api.github.com/repos/" + REPO
RUN, ATTEMPT, ARTIFACT = 48585794580, 1, 16424499606
PROOF = "b4965d405646f04e27fff1b9be6f888a798c36d5"
CONTROLLER = "fc7037f5c0f783f73375831b4fcb261c47966822"
BRANCH = "codex/disc-raw-full-convergence-ea06"
WORKFLOW = ".github/workflows/disc-raw-full-convergence-ea06.yml"
WORKER_BRANCH = "refs/heads/codex/ea06-disc-packet-diagnostics"
WORKER_WORKFLOW = ".github/workflows/disc-raw-packet-diagnostics-ea06.yml"
ZIP_BYTES = 43918711
ZIP_SHA = "236d3f50eb603a4b1e6682f518205b2e571abd4bbb6abf62779b2dddc5acd509"
PAPER_SHA = "b19ba13ecfdac706f12fdfa08268e5f471f488858417f6c69fa37d9ba0e4e13b"
PAPER_GIT = "5aded93cd8837dcce13a77df02ba99236a466f3a"
PRIMITIVE_BLOB = "aeabefff843cfd875ddc77cdf984a1b90e8a038f"
PRIMITIVE_SHA = "6670b17032ef09585df9544265dee5b0713edca1dd70dd2aa9121ffddab6e044"
SNAPSHOTS = {
    "connector-run-snapshot.json": ("51b16d3133f37d02f8f897d14846541bbddec6d0", 14499,
        "d5fae221f0825f3b6e51c61f565a920debd3b505a21e59cc770a7e7182be1bd3"),
    "connector-artifacts-snapshot.json": ("de6d18e2114d978aa0c443bec4486957858e28b8", 9543,
        "d5cb29a630f05c370b11ff6ba8561f43990b0a58e544f534fd58adc309a214fe"),
}
PREFIX = "JainFirst.Unconditional.DiscRawFullConvergence."
OWNED = sorted(PREFIX + n for n in ("PhysicalDiscJets", "Assembly", "NativeRecovery",
    "Configuration", "EnergyClass", "SameMap", "Faces", "Paper", "ContractAudit", "Audit"))
AUDITS = [PREFIX + "ContractAudit", PREFIX + "Audit"]
PUBLIC_PREFIX = "docs/validation/disc-raw-full-convergence-ea06/hosted-48585794580-attempt-1/"
MiB = 1024**2
SELECTED = {
    "Paper.log": ("run/logs/" + PREFIX + "Paper.log", 16 * MiB),
    "Paper.lean": ("source/JainFirst/Unconditional/DiscRawFullConvergence/Paper.lean", MiB),
    "strict-results.json": ("run/strict-results.json", 16 * MiB),
    "plan.json": ("run/plan.json", MiB),
    "summary.json": ("run/summary.json", MiB),
    "runner-provenance.json": ("control/runner-provenance.json", MiB),
    "staged-checkpoint.json": ("control/staged-checkpoint.json", MiB),
    "staged-strict.json": ("control/staged-finishes/strict.json", MiB),
}
STAGE = "initial"

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parsed(data):
    return json.loads(data.decode("utf-8", errors="strict"), object_pairs_hook=unique_pairs)

def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        return None

def bounded_read(stream, maximum):
    data = stream.read(maximum + 1)
    require(len(data) <= maximum, "Bounded response exceeded")
    return data

def api_get(opener, token, suffix, maximum=16 * MiB):
    require(suffix.startswith("/") and not suffix.startswith("//"), "Invalid fixed API suffix")
    request = urllib.request.Request(API + suffix, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "ea06-fixed-paper-diagnostic"})
    with opener.open(request, timeout=120) as response:
        require(response.status == 200, "Fixed GitHub read did not return 200")
        data = bounded_read(response, maximum)
    return data, parsed(data)

def pinned_blob(opener, token, oid, size, expected):
    _, item = api_get(opener, token, "/git/blobs/" + oid, 2 * MiB)
    require(item["sha"] == oid and item["encoding"] == "base64" and item["size"] == size,
            "Pinned blob metadata differs")
    compact = "".join(item["content"].split())
    data = base64.b64decode(compact, validate=True)
    require(len(data) == size and digest(data) == expected and git_blob(data) == oid,
            "Pinned blob bytes differ")
    return data

def validate_run(run):
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT
        and run["head_sha"] == CONTROLLER and run["status"] == "completed"
        and run["conclusion"] == "failure" and run["event"] == "push"
        and run["head_branch"] == BRANCH and run["path"] == WORKFLOW
        and run["repository"]["full_name"] == REPO and run["head_repository"]["full_name"] == REPO,
        "Actual failed producer identity differs")

def validate_artifact(artifact):
    require(artifact["id"] == ARTIFACT
        and artifact["name"] == "disc-raw-full-convergence-ea06-raw-" + str(RUN) + "-1"
        and artifact["size_in_bytes"] == ZIP_BYTES and artifact["digest"] == "sha256:" + ZIP_SHA
        and artifact["expired"] is False
        and artifact["workflow_run"]["id"] == RUN
        and artifact["workflow_run"]["head_sha"] == CONTROLLER
        and artifact["workflow_run"]["repository_id"] == 1477884363
        and artifact["workflow_run"]["head_repository_id"] == 1477884363,
        "Actual failed final artifact identity differs")

def pick_artifact(listing):
    matches = [a for a in listing["artifacts"] if a["id"] == ARTIFACT]
    require(len(matches) == 1, "Exact final artifact is absent or duplicated")
    validate_artifact(matches[0])
    return matches[0]

def download(opener, token, destination):
    request = urllib.request.Request(API + "/actions/artifacts/" + str(ARTIFACT) + "/zip",
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "ea06-fixed-paper-diagnostic"})
    try:
        response = opener.open(request, timeout=120)
    except urllib.error.HTTPError as error:
        require(error.code == 302, "Official artifact endpoint did not return the expected redirect")
        location = error.headers.get("Location", "")
        error.close()
    else:
        response.close()
        raise ValueError("Official artifact endpoint unexpectedly bypassed its signed redirect")
    url = urllib.parse.urlsplit(location)
    require(url.scheme == "https" and url.hostname and url.port in (None, 443)
        and url.username is None and url.password is None and not url.fragment
        and not any(ord(c) < 32 for c in location), "Unsafe artifact redirect")
    # A separate request deliberately has no Authorization or other credential header.
    unsigned = urllib.request.Request(location, headers={"User-Agent": "ea06-fixed-paper-diagnostic"})
    count, h = 0, hashlib.sha256()
    with opener.open(unsigned, timeout=180) as response, destination.open("xb") as out:
        require(response.status == 200, "Unsigned artifact download did not return 200")
        if response.headers.get("Content-Length") is not None:
            require(int(response.headers["Content-Length"]) == ZIP_BYTES, "Artifact declared size differs")
        while block := response.read(MiB):
            count += len(block)
            require(count <= ZIP_BYTES, "Artifact download exceeds exact bound")
            h.update(block)
            out.write(block)
    require(count == ZIP_BYTES and h.hexdigest() == ZIP_SHA, "Actual outer artifact bytes differ")

def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def unpack_outer(root):
    limits = {"evidence.tar.gz": 2 * 1024**3, "manifest.json": 16 * MiB, "evidence.sha256": 1024}
    with zipfile.ZipFile(root / "artifact.zip") as zipped:
        infos = zipped.infolist()
        require(len(infos) == 3 and {i.filename for i in infos} == set(limits), "ZIP member inventory differs")
        require(sum(i.file_size for i in infos) <= 2 * 1024**3 + 16 * MiB + 1024, "ZIP expands beyond bound")
        for info in infos:
            mode = info.external_attr >> 16
            require(not info.is_dir() and not stat.S_ISLNK(mode) and not info.flag_bits & 1
                and 0 <= info.file_size <= limits[info.filename], "Unsafe ZIP member")
            count = 0
            with zipped.open(info) as src, (root / info.filename).open("xb") as out:
                while block := src.read(MiB):
                    count += len(block)
                    require(count <= info.file_size, "ZIP member exceeds declared bytes")
                    out.write(block)
            require(count == info.file_size, "Truncated ZIP member")
    archive = root / "evidence.tar.gz"
    archive_sha = file_hash(archive)
    require((root / "evidence.sha256").read_text(encoding="utf-8").split()
        == [archive_sha, "evidence.tar.gz"], "Archive checksum differs")
    return archive_sha

def reconcile_tar(root, manifest_bytes):
    manifest = parsed(manifest_bytes)
    require(manifest["schema"] == "disc-raw-full-convergence-hosted-raw-evidence-ea06/v1"
        and manifest["proof_commit"] == PROOF and manifest["controller_commit"] == CONTROLLER
        and manifest["action"] == "collar-coverage--disc-raw-full-convergence"
        and manifest["owned_roots"] == OWNED and manifest["audit_roots"] == AUDITS
        and manifest["borrowed_dependency_bodies_included"] is False,
        "Failed packet producer or owned scope differs")
    inventory = manifest["files"]
    require(isinstance(inventory, dict) and len(inventory) <= 8192, "Unbounded manifest inventory")
    wanted = {member: (leaf, limit) for leaf, (member, limit) in SELECTED.items()}
    require(set(wanted) <= set(inventory), "Required fixed diagnostic member absent")
    seen, selected, total = set(), {}, 0
    with tarfile.open(root / "evidence.tar.gz", "r|gz") as tar:
        for member in tar:
            name, path = member.name, PurePosixPath(member.name)
            require(name not in seen and member.isfile() and not path.is_absolute()
                and ".." not in path.parts and path.as_posix() == name and member.size >= 0,
                "Unsafe, duplicate, or nonregular tar member")
            require(name == "manifest.json" or name in inventory, "Unexpected tar member")
            expected = {"bytes": len(manifest_bytes), "sha256": digest(manifest_bytes)} if name == "manifest.json" else inventory[name]
            require(set(expected) == {"bytes", "sha256"}
                and isinstance(expected["bytes"], int) and not isinstance(expected["bytes"], bool)
                and member.size == expected["bytes"] and re.fullmatch(r"[0-9a-f]{64}", expected["sha256"]),
                "Manifest member identity differs")
            total += member.size
            require(total <= 8 * 1024**3 + 16 * MiB, "Raw packet exceeds reviewed finite bound")
            capture = name in wanted or name == "manifest.json"
            if capture:
                limit = wanted[name][1] if name in wanted else 16 * MiB
                require(member.size <= limit, "Fixed diagnostic member exceeds finite bound")
                chunks = []
            h, count = hashlib.sha256(), 0
            with tar.extractfile(member) as src:
                while block := src.read(MiB):
                    count += len(block)
                    require(count <= member.size, "Raw member exceeds declared bytes")
                    h.update(block)
                    if capture:
                        chunks.append(block)
            require(count == member.size and h.hexdigest() == expected["sha256"], "Raw member bytes differ")
            if capture:
                data = b"".join(chunks)
                if name == "manifest.json":
                    require(data == manifest_bytes, "Embedded manifest differs")
                else:
                    selected[wanted[name][0]] = data
            seen.add(name)
    require(seen == set(inventory) | {"manifest.json"}
        and total - len(manifest_bytes) <= 8 * 1024**3, "Complete raw inventory differs")
    require(set(selected) == set(SELECTED) and sum(map(len, selected.values())) <= 32 * MiB,
            "Selected fixed diagnostic inventory differs or exceeds bound")
    return manifest, selected, total

def main():
    global STAGE
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
        and os.environ.get("GITHUB_EVENT_NAME") == "push"
        and os.environ.get("GITHUB_REF") == WORKER_BRANCH, "Diagnostic worker scope differs")
    token = os.environ.get("GH_TOKEN", "")
    require(bool(token), "Read/blob token is absent")
    repository = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    helper = Path(__file__).resolve()
    workflow = repository / WORKER_WORKFLOW
    before = {str(p.relative_to(repository)): file_hash(p) for p in (helper, workflow)}
    root = Path(os.environ["RUNNER_TEMP"]).resolve() / "ea06-disc-diagnostics-48585794580"
    root.mkdir(exist_ok=False)
    opener = urllib.request.build_opener(NoRedirect())
    STAGE = "immutable authority"
    snapshots = {leaf: pinned_blob(opener, token, *pin) for leaf, pin in SNAPSHOTS.items()}
    captured_run = parsed(snapshots["connector-run-snapshot.json"])
    captured_list = parsed(snapshots["connector-artifacts-snapshot.json"])
    validate_run(captured_run)
    captured_artifact = pick_artifact(captured_list)
    run_bytes, observed_run = api_get(opener, token, "/actions/runs/" + str(RUN) + "/attempts/1")
    list_bytes, observed_list = api_get(opener, token, "/actions/runs/" + str(RUN) + "/artifacts?per_page=100")
    validate_run(observed_run)
    observed_artifact = pick_artifact(observed_list)
    for key in ("id", "name", "size_in_bytes", "digest", "expired", "workflow_run"):
        require(observed_artifact[key] == captured_artifact[key], "Captured/current artifact identity differs")
    STAGE = "fixed final artifact"
    download(opener, token, root / "artifact.zip")
    archive_sha = unpack_outer(root)
    manifest_bytes = (root / "manifest.json").read_bytes()
    STAGE = "complete raw member reconciliation"
    manifest, payloads, total = reconcile_tar(root, manifest_bytes)
    require(len(payloads["Paper.lean"]) == 13218 and digest(payloads["Paper.lean"]) == PAPER_SHA
        and git_blob(payloads["Paper.lean"]) == PAPER_GIT, "Actual Paper source differs from independent pinned source")
    results = parsed(payloads["strict-results.json"])
    rows = results["records"]
    require(results["audits"] == AUDITS and len(rows) == 10
        and {row["module"] for row in rows} == set(OWNED), "Actual strict root inventory differs")
    by_module = {row["module"]: row for row in rows}
    passed = set(OWNED) - {PREFIX + n for n in ("Paper", "ContractAudit", "Audit")}
    require(all(by_module[m]["status"] == "passed" for m in passed)
        and by_module[PREFIX + "Paper"]["status"] == "failed"
        and all(by_module[m]["status"] == "blocked-by-failed-owned-import" for m in AUDITS),
        "Actual strict status does not match the independently observed failure")
    paper = by_module[PREFIX + "Paper"]
    require(isinstance(paper["exit_code"], int) and not isinstance(paper["exit_code"], bool)
        and paper["source_sha256"] == PAPER_SHA
        and paper["log_sha256"] == digest(payloads["Paper.log"]), "Paper receipt/source/log binding differs")
    checkpoint = parsed(payloads["staged-checkpoint.json"])
    require(checkpoint["label"] == "final" and checkpoint["proof_commit"] == PROOF
        and checkpoint["controller_commit"] == CONTROLLER and checkpoint["run_id"] == str(RUN)
        and checkpoint["run_attempt"] == str(ATTEMPT), "Final checkpoint identity differs")
    finish = parsed(payloads["staged-strict.json"])
    require(finish["stage"] == "strict" and finish["exit_code"] == 1, "Actual strict failure finish differs")
    STAGE = "immutable export preparation"
    payloads["manifest.json"] = manifest_bytes
    payloads.update(snapshots)
    payloads["rest-observation.json"] = encoded({
        "schema": "ea06-disc-raw-failed-packet-rest-observation/v1",
        "method": "github_actions_rest_artifact_download",
        "run": observed_run, "artifact": observed_artifact,
        "run_response_sha256": digest(run_bytes), "artifacts_response_sha256": digest(list_bytes),
        "run_source_url": API + "/actions/runs/" + str(RUN) + "/attempts/1",
        "artifacts_source_url": API + "/actions/runs/" + str(RUN) + "/artifacts?per_page=100",
        "acceptance": "none; authentic failed-run diagnostic transport only"})
    primitive_bytes = pinned_blob(opener, token, PRIMITIVE_BLOB, 27798, PRIMITIVE_SHA)
    primitive_path = root / "reviewed_blob_primitive.py"
    primitive_path.write_bytes(primitive_bytes)
    spec = importlib.util.spec_from_file_location("ea06_reviewed_blob_primitive", primitive_path)
    primitive = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(primitive)
    after = {str(p.relative_to(repository)): file_hash(p) for p in (helper, workflow)}
    require(before == after and file_hash(primitive_path) == PRIMITIVE_SHA, "Export controls changed")
    payloads["diagnostic-acquisition.json"] = encoded({
        "schema": "ea06-disc-raw-diagnostic-acquisition/v1",
        "proof_commit": PROOF, "controller_commit": CONTROLLER, "run": RUN, "attempt": ATTEMPT,
        "artifact_id": ARTIFACT, "zip_bytes": ZIP_BYTES, "zip_sha256": ZIP_SHA,
        "archive_bytes": (root / "evidence.tar.gz").stat().st_size, "archive_sha256": archive_sha,
        "manifest_bytes": len(manifest_bytes), "manifest_sha256": digest(manifest_bytes),
        "manifest_files": len(manifest["files"]), "safe_regular_members": len(manifest["files"]) + 1,
        "raw_member_bytes": total, "all_manifest_files_verified": True, "exact_embedded_manifest": True,
        "paper_source_sha256": PAPER_SHA, "paper_log_sha256": digest(payloads["Paper.log"]),
        "paper_exit_code": paper["exit_code"], "paper_inputs_stable": paper.get("inputs_stable"),
        "strict_statuses": {m: by_module[m]["status"] for m in OWNED},
        "independent_snapshot_pins": SNAPSHOTS, "worker_commit": os.environ["GITHUB_SHA"],
        "controls_sha256_before": before, "controls_sha256_after": after,
        "publication_primitive_sha256": PRIMITIVE_SHA,
        "acceptance": "none; exact authenticated Paper failure only; no compiler or positive checker executed"})
    require(set(payloads) == set(SELECTED) | set(SNAPSHOTS) | {
        "manifest.json", "rest-observation.json", "diagnostic-acquisition.json"},
        "Unexpected public diagnostic scope")
    require(all(len(data) <= 16 * MiB for data in payloads.values())
        and sum(map(len, payloads.values())) <= 48 * MiB, "Public diagnostic bytes exceed bound")
    export = root / "export"
    export.mkdir()
    for leaf, data in payloads.items():
        (export / leaf).write_bytes(data)
    STAGE = "fixed detached Git blobs"
    publish_opener = urllib.request.build_opener(primitive.NoRedirect())
    entries = []
    for leaf in ["Paper.log", *sorted(set(payloads) - {"Paper.log"})]:
        data = payloads[leaf]
        require((export / leaf).read_bytes() == data, "Prepared export bytes changed")
        oid = primitive.create_blob(publish_opener, token, data)
        entries.append({"path": PUBLIC_PREFIX + leaf, "bytes": len(data), "sha256": digest(data), "git_blob": oid})
        print("diagnostic blob " + leaf + " " + oid, flush=True)
    require(before == {str(p.relative_to(repository)): file_hash(p) for p in (helper, workflow)}
        and file_hash(primitive_path) == PRIMITIVE_SHA, "Export controls changed during publication")
    index = encoded({"schema": "ea06-disc-raw-failed-packet-blob-index/v1",
        "proof_commit": PROOF, "controller_commit": CONTROLLER, "run": RUN, "attempt": ATTEMPT,
        "artifact_id": ARTIFACT, "zip_sha256": ZIP_SHA, "archive_sha256": archive_sha,
        "worker_commit": os.environ["GITHUB_SHA"], "files": entries,
        "acceptance": "none; detached diagnostic blobs only; no tree, commit, ref or proof-status update"})
    require(len(index) <= 32768, "Diagnostic index exceeds finite bound")
    (export / "publication-index.json").write_bytes(index)
    oid = primitive.create_blob(publish_opener, token, index)
    print("DIAGNOSTIC_INDEX_BLOB=" + oid, flush=True)
    print("DIAGNOSTIC_INDEX_SHA256=" + digest(index), flush=True)
    STAGE = "complete"

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        # Do not echo signed redirect URLs, credentials, or arbitrary network bodies.
        directory = Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "ea06-disc-diagnostics-48585794580"
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "failure.json").write_bytes(encoded({"schema": "ea06-fixed-diagnostic-worker-failure/v1",
            "stage": STAGE, "exception_type": type(error).__name__, "acceptance": "none"}))
        print("Fixed diagnostic extraction failed at stage " + STAGE + "; " + type(error).__name__, flush=True)
        raise SystemExit(1)
