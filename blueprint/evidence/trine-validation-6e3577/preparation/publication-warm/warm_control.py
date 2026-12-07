"""Authenticate and restore dependency progress; never grant proof acceptance."""
from __future__ import annotations

import base64
from datetime import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
from urllib.parse import urlencode
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
CONTROL_PATH = ".github/workflows/trine-publication-warm-6e3577.yml"
EXPORT_CONTROL_PATH = ".github/workflows/trine-cache-export-6e3577.yml"
PRODUCER_CONTROL_PATH = ".github/workflows/trine-pins-6e3577.yml"
EXPORT_REF = "refs/pull/96/merge"
SOURCE = "49007d9d917813ecb02bab076f95806765472c1f"
ABI = "46bc52e7df9951794fac271d46a5013a"
EXPORT_PACK_SHA256 = "058834b6314028acea11e6f29a29b2f91796624c0554d73260ab5860d90f5b41"
MAX_SMALL = 4 * 1024**2
MAX_HEADER = 64 * 1024**2
MAX_PORTABLE = 32 * 1024**3
MAX_CACHE = 64 * 1024**3
MAX_FILES = 500000
IDENTITY = {
    "schema": "jain-lean-checkpoint-v1", "platform": "Linux", "architecture": "x86_64",
    "compiler_version": "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)",
    "compiler_sha256": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "lake_version": "Lake version 5.0.0-src+611c117 (Lean version 4.36.0)",
    "configuration": {
        "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
        "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
        "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    },
}
PROVENANCE_FILES = {
    "executed-workflow.yml", "executed-export-control.py", "executed-workflow-identity.json",
    "original-producer-workflow.yml", "original-producer-run.json", "original-producer-job.json",
    "original-producer-artifact.json", "original-producer-identity.json",
    "original-producer-log-summary.json", "cache-before-restore.json", "cache-after-restore.json",
    "compiler-identity.json", "export-summary.json", "portable-artifact.json", "inventory.json",
}
PORTABLE_FILES = {"checkpoint.tar.gz", "checkpoint.tar.gz.sha256", "producer-summary.json"}
ROOT = Path.cwd().resolve()
STATE = ROOT / ".lean-ci"
WORK = STATE / "publication-warm-6e3577"
REVIEW = WORK / "review"
DOWNLOADS = WORK / "downloads"
PINS_PATH = STATE / "publication-warm-pins-6e3577.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def json_bytes(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=unique)


def write(name, value):
    path = REVIEW / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def validate_pins(p):
    require(p.get("schema") == "trine-publication-warm-pins/v1", "Wrong pins schema")
    require(not any("UNRESOLVED" in str(value) for value in p.values()), "Unresolved trust pins")
    require(p.get("repository") == REPOSITORY and p.get("export_source_commit") == SOURCE,
            "Wrong repository or selected source")
    require(isinstance(p.get("own_branch"), str) and
            re.fullmatch(r"codex/publish-trine-[A-Za-z0-9._-]+-6e3577", p["own_branch"]),
            "Not an exact owned publication branch")
    for key in ("main_commit", "export_head_commit", "export_control_commit", "export_control_blob",
                "export_event_commit", "producer_head_commit", "producer_control_commit", "producer_control_blob"):
        require(isinstance(p.get(key), str) and re.fullmatch(r"[0-9a-f]{40}", p[key]), "Invalid pin: " + key)
    for key in ("main_common_sha256", "main_workflow_sha256", "export_control_sha256", "export_script_sha256",
                "portable_zip_sha256", "provenance_zip_sha256", "summary_sha256", "checkpoint_sha256",
                "metadata_sha256", "producer_control_sha256", "producer_artifact_sha256"):
        require(isinstance(p.get(key), str) and re.fullmatch(r"[0-9a-f]{64}", p[key]), "Invalid pin: " + key)
    for key in ("export_run_id", "export_attempt", "export_job_id", "portable_artifact_id",
                "portable_zip_bytes", "provenance_artifact_id", "provenance_zip_bytes", "checkpoint_bytes",
                "cache_files", "cache_bytes", "producer_run_id", "producer_attempt", "producer_job_id", "producer_artifact_id"):
        require(type(p.get(key)) is int and p[key] > 0, "Invalid positive integer pin: " + key)
    require(p.get("export_job_name") == "export" and p.get("producer_job_name") == "compactness-selection",
            "Unexpected producer job names")
    require(p["provenance_zip_bytes"] <= MAX_SMALL and p["portable_zip_bytes"] <= MAX_PORTABLE and
            p["checkpoint_bytes"] <= MAX_PORTABLE and p["cache_bytes"] < MAX_CACHE and
            p["cache_files"] <= MAX_FILES, "Pinned checkpoint exceeds fixed bounds")
    return p


def pins():
    return validate_pins(json_bytes(PINS_PATH.read_bytes()))


def gh_bytes(path, limit=MAX_SMALL):
    command = ["gh", "api", "--method", "GET", "-H", "X-GitHub-Api-Version: 2022-11-28",
               f"repos/{REPOSITORY}/{path}"]
    data = bytearray()
    with subprocess.Popen(command, stdout=subprocess.PIPE) as process:
        try:
            while chunk := process.stdout.read(1024 * 1024):
                require(len(data) + len(chunk) <= limit, "GitHub response exceeds bound")
                data.extend(chunk)
            require(process.wait() == 0, "Authenticated GitHub request failed")
        except BaseException:
            process.kill(); process.wait()
            raise
    return bytes(data)


def api(path):
    return json_bytes(gh_bytes(path))


def workflow(path, commit, expected_sha=None, expected_blob=None):
    response = api(f"contents/{path}?ref={commit}")
    require(response["path"] == path and response["encoding"] == "base64", "Unexpected workflow response")
    data = base64.b64decode(response["content"].replace("\n", ""), validate=True)
    require(blob(data) == response["sha"], "Workflow Git blob mismatch")
    if expected_sha is not None:
        require(sha(data) == expected_sha and blob(data) == expected_blob, "Executed workflow differs from trust pin")
    return data


def verify_checkout(p):
    event = json_bytes(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    pr = event["pull_request"]
    require(os.environ["GITHUB_REPOSITORY"] == REPOSITORY and os.environ["GITHUB_EVENT_NAME"] == "pull_request",
            "Wrong warming repository/event")
    require(pr["head"]["repo"]["full_name"] == REPOSITORY and pr["base"]["repo"]["full_name"] == REPOSITORY and
            pr["head"]["ref"] == p["own_branch"] and pr["base"]["ref"] == "main" and pr["draft"] is True,
            "Warming requires the exact same-repository draft publication branch")
    require(pr["base"]["sha"] == p["main_commit"], "Publication base has advanced; review a new pin")
    ref = f"refs/pull/{event['number']}/merge"
    require(os.environ["GITHUB_REF"] == ref and
            os.environ["GITHUB_WORKFLOW_REF"] == f"{REPOSITORY}/{CONTROL_PATH}@{ref}", "Wrong warming workflow/ref")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    require(head == pr["head"]["sha"], "Checkout must be the exact publication head")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], check=True)
    base = subprocess.check_output(["git", "merge-base", p["main_commit"], "HEAD"], text=True).strip()
    require(base == p["main_commit"], "Publication branch has another base")
    changed = subprocess.check_output(["git", "diff", "--name-status", p["main_commit"], "HEAD", "--"], text=True).splitlines()
    require(changed == ["A\t" + CONTROL_PATH], "Initial warming diff must contain only the new temporary workflow")
    require(digest(ROOT / "tools/lean/ci.py") == p["main_common_sha256"] and
            digest(ROOT / ".github/workflows/lean-ci.yml") == p["main_workflow_sha256"], "Main CI implementation changed")
    for name, expected in IDENTITY["configuration"].items():
        require(digest(ROOT / name) == expected, "Configuration mismatch: " + name)
    require(not os.environ.get("JAIN_LEAN_CACHE"), "Unexpected external cache override")
    require(not (STATE / "runs").exists(), "Warming must not contain proof run outputs")
    return {"head_commit": head, "base_commit": base, "ref": ref, "branch": p["own_branch"],
            "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "control_commit": os.environ["GITHUB_WORKFLOW_SHA"], "event_commit": os.environ["GITHUB_SHA"]}


def check_run_job(run, job, run_id, attempt, job_id, job_name, head, control_path):
    require(run["id"] == run_id and run["run_attempt"] == attempt and
            run["repository"]["full_name"] == REPOSITORY and run["head_repository"]["full_name"] == REPOSITORY and
            run["event"] == "pull_request" and run["path"] == control_path and run["head_sha"] == head and
            run["status"] == "completed", "Wrong or incomplete producer run")
    require(job["id"] == job_id and job["run_id"] == run_id and job["run_attempt"] == attempt and
            job["head_sha"] == head and job["name"] == job_name and job["status"] == "completed" and
            job["conclusion"] == "success", "Wrong or unsuccessful producer job")


def check_artifact(value, artifact_id, name, run, head, expected_sha, expected_bytes=None):
    require(value["id"] == artifact_id and value["name"] == name and not value["expired"] and
            value["workflow_run"]["id"] == run and value["workflow_run"]["head_sha"] == head and
            value["digest"] == "sha256:" + expected_sha, "Artifact metadata differs from trust pin")
    if expected_bytes is not None:
        require(value["size_in_bytes"] == expected_bytes, "Artifact byte count differs from trust pin")


def download(artifact_id, destination, expected_sha, expected_bytes):
    require(not destination.exists(), "Download destination already exists")
    partial = destination.with_suffix(destination.suffix + ".partial")
    destination.parent.mkdir(parents=True, exist_ok=True)
    command = ["gh", "api", "--method", "GET", "-H", "X-GitHub-Api-Version: 2022-11-28",
               f"repos/{REPOSITORY}/actions/artifacts/{artifact_id}/zip"]
    total = 0; hasher = hashlib.sha256()
    # Refuse an existing partial file without deleting another attempt's bytes.
    target = partial.open("xb")
    try:
        with target, subprocess.Popen(command, stdout=subprocess.PIPE) as process:
            try:
                while chunk := process.stdout.read(1024 * 1024):
                    total += len(chunk)
                    require(total <= expected_bytes, "Artifact download exceeds pinned size")
                    hasher.update(chunk); target.write(chunk)
                require(process.wait() == 0, "Artifact download failed")
            except BaseException:
                process.kill(); process.wait()
                raise
        require(total == expected_bytes and hasher.hexdigest() == expected_sha, "Downloaded artifact checksum/size mismatch")
        partial.replace(destination)
    finally:
        if partial.exists():
            partial.unlink()


def zip_inventory(archive, limits, exact=None):
    infos = archive.infolist()
    require(len(infos) == len(limits) and {i.filename for i in infos} == set(limits), "ZIP member inventory mismatch")
    for info in infos:
        require(info.orig_filename == info.filename and not info.is_dir() and not info.flag_bits & 1 and
                stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG) and
                info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "Unsafe ZIP member")
        require(0 <= info.file_size <= limits[info.filename], "ZIP member exceeds bound")
        if exact and info.filename in exact:
            require(info.file_size == exact[info.filename], "ZIP member size differs from pin")
    return {i.filename: i for i in infos}


def small_zip(path):
    with zipfile.ZipFile(path) as archive:
        infos = zip_inventory(archive, {name: MAX_SMALL for name in PROVENANCE_FILES})
        require(sum(i.file_size for i in infos.values()) <= MAX_SMALL, "Provenance ZIP exceeds unpacked bound")
        data = {name: archive.read(info) for name, info in infos.items()}
    inventory = json_bytes(data["inventory.json"])
    require(inventory["acceptance"] == "dependency-progress-only-no-proof-acceptance" and
            set(inventory["files"]) == PROVENANCE_FILES - {"inventory.json"}, "Provenance inventory mismatch")
    for name, record in inventory["files"].items():
        require(record == {"sha256": sha(data[name]), "bytes": len(data[name])}, "Provenance member hash/size mismatch")
    return data


def original_identity(p):
    return {"acceptance": "identity-only-no-proof-acceptance", "repository": REPOSITORY,
            "control_blob_sha": p["producer_control_blob"], "control_commit": p["producer_control_commit"],
            "control_path": PRODUCER_CONTROL_PATH, "control_sha256": p["producer_control_sha256"],
            "event_commit": p["producer_control_commit"], "requested_source_commit": SOURCE, "source_commit": SOURCE,
            "run_attempt": str(p["producer_attempt"]), "run_id": str(p["producer_run_id"]),
            "workflow_ref": f"{REPOSITORY}/{PRODUCER_CONTROL_PATH}@{EXPORT_REF}"}


def exporter_identity(p):
    return {"acceptance": "dependency-progress-only-no-proof-acceptance", "repository": REPOSITORY,
            "source_commit": SOURCE, "control_path": EXPORT_CONTROL_PATH,
            "control_commit": p["export_control_commit"], "control_blob_sha": p["export_control_blob"],
            "control_sha256": p["export_control_sha256"], "event_commit": p["export_event_commit"],
            "workflow_ref": f"{REPOSITORY}/{EXPORT_CONTROL_PATH}@{EXPORT_REF}",
            "run_id": str(p["export_run_id"]), "run_attempt": str(p["export_attempt"]),
            "common_driver_sha256": EXPORT_PACK_SHA256}


def verify_provenance(data, p, export_workflow, producer_workflow):
    require(data["executed-workflow.yml"] == export_workflow and
            sha(data["executed-export-control.py"]) == p["export_script_sha256"] and
            data["original-producer-workflow.yml"] == producer_workflow, "Provenance control mismatch")
    require(json_bytes(data["executed-workflow-identity.json"]) == exporter_identity(p) and
            json_bytes(data["original-producer-identity.json"]) == original_identity(p) and
            json_bytes(data["compiler-identity.json"]) == IDENTITY, "Provenance identity mismatch")
    check_run_job(json_bytes(data["original-producer-run.json"]), json_bytes(data["original-producer-job.json"]),
                  p["producer_run_id"], p["producer_attempt"], p["producer_job_id"], p["producer_job_name"],
                  p["producer_head_commit"], PRODUCER_CONTROL_PATH)
    check_artifact(json_bytes(data["original-producer-artifact.json"]), p["producer_artifact_id"],
                   f"trine-6e3577-evidence-{SOURCE}-{p['producer_attempt']}", p["producer_run_id"],
                   p["producer_head_commit"], p["producer_artifact_sha256"])
    before = json_bytes(data["cache-before-restore.json"]); after = json_bytes(data["cache-after-restore.json"])
    key = f"lean-v1-{ABI}-{SOURCE}-{p['producer_run_id']}-{p['producer_attempt']}"
    stable = ("id", "ref", "key", "version", "created_at", "size_in_bytes")
    require({k: before[k] for k in stable} == {k: after[k] for k in stable} and
            after["key"] == key and after["ref"] == EXPORT_REF, "Original cache identity changed")
    log = json_bytes(data["original-producer-log-summary.json"])
    require(log["identity"] == original_identity(p) and log["cache_saved_key"] == key, "Original cache-save identity mismatch")
    summary_bytes = data["export-summary.json"]
    require(sha(summary_bytes) == p["summary_sha256"], "Export summary differs from independently reviewed bytes")
    summary = json_bytes(summary_bytes)
    require(summary["acceptance"] == "dependency-progress-only-no-proof-acceptance" and
            summary["source_commit"] == SOURCE and summary["abi"] == ABI and summary["compiler_identity"] == IDENTITY and
            summary["common_driver_sha256"] == EXPORT_PACK_SHA256 and summary["metadata_sha256"] == p["metadata_sha256"] and
            summary["checkpoint"]["sha256"] == p["checkpoint_sha256"] and summary["checkpoint"]["bytes"] == p["checkpoint_bytes"] and
            summary["checkpoint"]["files"] == p["cache_files"] and summary["unpacked_bytes"] == p["cache_bytes"] and
            summary["cache"] == after and summary["original_producer_identity"] == original_identity(p) and
            summary["exporter_identity"] == exporter_identity(p), "Export summary fields differ from trust pins")
    portable = json_bytes(data["portable-artifact.json"])
    require(portable["PORTABLE_ARTIFACT_ID"] == str(p["portable_artifact_id"]) and
            portable["PORTABLE_ARTIFACT_URL"] == f"https://github.com/{REPOSITORY}/actions/runs/{p['export_run_id']}/artifacts/{p['portable_artifact_id']}" and
            portable["PORTABLE_ARTIFACT_DIGEST"] in (p["portable_zip_sha256"], "sha256:" + p["portable_zip_sha256"]),
            "Portable artifact receipt differs from authenticated metadata")
    return summary_bytes


def authenticate():
    p = pins(); current = verify_checkout(p)
    require(not (STATE / "cache").exists(), "Initial warming cache is not empty")
    REVIEW.mkdir(parents=True, exist_ok=False)
    control = workflow(CONTROL_PATH, current["control_commit"])
    require(control == (ROOT / CONTROL_PATH).read_bytes(), "Executed warming workflow differs from checkout")
    (REVIEW / "executed-warming-workflow.yml").write_bytes(control)
    (REVIEW / "pins.json").write_bytes(PINS_PATH.read_bytes())
    current.update(control_sha256=sha(control), control_blob_sha=blob(control), acceptance="dependency-progress-only-no-proof-acceptance")
    write("warming-identity.json", current)
    run = api(f"actions/runs/{p['export_run_id']}/attempts/{p['export_attempt']}")
    job = api(f"actions/jobs/{p['export_job_id']}")
    check_run_job(run, job, p["export_run_id"], p["export_attempt"], p["export_job_id"], p["export_job_name"],
                  p["export_head_commit"], EXPORT_CONTROL_PATH)
    require(run["conclusion"] == "success", "Exporter run did not succeed")
    write("export-run.json", run); write("export-job.json", job)
    export_control = workflow(EXPORT_CONTROL_PATH, p["export_control_commit"], p["export_control_sha256"], p["export_control_blob"])
    producer_control = workflow(PRODUCER_CONTROL_PATH, p["producer_control_commit"], p["producer_control_sha256"], p["producer_control_blob"])
    for label in ("portable", "provenance"):
        value = api(f"actions/artifacts/{p[label + '_artifact_id']}")
        kind = "portable-cache" if label == "portable" else "cache-provenance"
        check_artifact(value, p[label + "_artifact_id"], f"trine-6e3577-{kind}-{SOURCE}-{p['export_run_id']}-{p['export_attempt']}",
                       p["export_run_id"], p["export_head_commit"], p[label + "_zip_sha256"], p[label + "_zip_bytes"])
        write(label + "-artifact.json", value)
    small = DOWNLOADS / "provenance.zip"
    download(p["provenance_artifact_id"], small, p["provenance_zip_sha256"], p["provenance_zip_bytes"])
    data = small_zip(small)
    verify_provenance(data, p, export_control, producer_control)
    for name, content in data.items():
        target = REVIEW / "exporter" / name; target.parent.mkdir(parents=True, exist_ok=True); target.write_bytes(content)
    write("authenticated.json", {"pins_sha256": digest(PINS_PATH), "acceptance": "dependency-progress-only-no-proof-acceptance"})


def compiler(p):
    verify_checkout(p)
    spec = importlib.util.spec_from_file_location("publication_warm_common", ROOT / "tools/lean/ci.py")
    common = importlib.util.module_from_spec(spec); sys.modules[spec.name] = common; spec.loader.exec_module(common)
    identity = common.identity(ROOT)
    require(identity == IDENTITY and common.abi_key(identity) == ABI, "Compiler/platform/configuration ABI mismatch")
    return identity


def record_compiler():
    p = pins()
    require(json_bytes((REVIEW / "authenticated.json").read_bytes())["pins_sha256"] == digest(PINS_PATH), "Missing authenticated pins")
    write("compiler-identity.json", compiler(p))


def unpack_portable(zip_path, destination, p, expected_summary):
    with zipfile.ZipFile(zip_path) as archive:
        infos = zip_inventory(archive, {"checkpoint.tar.gz": p["checkpoint_bytes"], "checkpoint.tar.gz.sha256": 256,
                                        "producer-summary.json": MAX_SMALL}, {"checkpoint.tar.gz": p["checkpoint_bytes"]})
        require(archive.read(infos["producer-summary.json"]) == expected_summary, "Portable summary differs from authenticated provenance")
        require(archive.read(infos["checkpoint.tar.gz.sha256"]) == (p["checkpoint_sha256"] + "  checkpoint.tar.gz\n").encode(),
                "Checkpoint sidecar differs from pinned digest")
        total = 0; hasher = hashlib.sha256()
        with archive.open(infos["checkpoint.tar.gz"]) as source, destination.open("xb") as target:
            while chunk := source.read(1024 * 1024):
                total += len(chunk); require(total <= p["checkpoint_bytes"], "Checkpoint exceeds pinned size")
                hasher.update(chunk); target.write(chunk)
        require(total == p["checkpoint_bytes"] and hasher.hexdigest() == p["checkpoint_sha256"], "Inner checkpoint hash/size mismatch")


def checkpoint_header(archive, p):
    with tarfile.open(archive, "r|gz") as tar:
        first = tar.next()
        require(first is not None and first.name == "checkpoint.json" and first.isfile() and 0 <= first.size <= MAX_HEADER,
                "Missing bounded first checkpoint metadata member")
        raw = tar.extractfile(first).read()
    require(sha(raw) == p["metadata_sha256"], "Checkpoint metadata differs from reviewed bytes")
    metadata = json_bytes(raw)
    producer = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(p["export_run_id"]),
                "GITHUB_RUN_ATTEMPT": str(p["export_attempt"]), "GITHUB_WORKFLOW_SHA": p["export_control_commit"],
                "GITHUB_EVENT_NAME": "pull_request", "GITHUB_SHA": p["export_event_commit"]}
    require(metadata["schema"] == IDENTITY["schema"] and metadata["identity"] == IDENTITY and
            metadata["source_commit"] == SOURCE and metadata["producer"] == producer and
            metadata["acceptance"] == "cache-and-progress-only", "Checkpoint producer/ABI mismatch")
    files = metadata["files_sha256"]
    require(isinstance(files, dict) and len(files) == p["cache_files"] and p["cache_bytes"] + len(raw) <= MAX_CACHE,
            "Checkpoint inventory size mismatch")
    for name, expected in files.items():
        q = PurePosixPath(name)
        require(not q.is_absolute() and ".." not in q.parts and q.as_posix() == name and "\\" not in name and
                name.startswith(f"cache/{ABI}/") and re.fullmatch(r"[0-9a-f]{64}", expected),
                "Checkpoint metadata contains non-cache progress or an unsafe path")
    # The unchanged common restore checks the COMPLETE tar inventory, member
    # types and hashes before touching cache destinations. The above inventory
    # permits only this ABI cache, so its general runs/ allowance cannot apply.
    return metadata


def restore():
    p = pins(); current = verify_checkout(p)
    require(json_bytes((REVIEW / "authenticated.json").read_bytes())["pins_sha256"] == digest(PINS_PATH), "Authenticated pin binding changed")
    require(compiler(p) == json_bytes((REVIEW / "compiler-identity.json").read_bytes()), "Compiler changed before restore")
    require(not (STATE / "cache").exists(), "Refusing to overwrite an existing cache")
    need = p["portable_zip_bytes"] + p["checkpoint_bytes"] + p["cache_bytes"] + 2 * 1024**3
    require(shutil.disk_usage(ROOT).free >= need, "Insufficient disk reserve for download and atomic restore")
    outer = DOWNLOADS / "portable.zip"
    download(p["portable_artifact_id"], outer, p["portable_zip_sha256"], p["portable_zip_bytes"])
    archive = DOWNLOADS / "checkpoint.tar.gz"
    summary = (REVIEW / "exporter/export-summary.json").read_bytes()
    require(sha(summary) == p["summary_sha256"], "Authenticated summary changed")
    unpack_portable(outer, archive, p, summary)
    metadata = checkpoint_header(archive, p)
    command = [sys.executable, "-B", "tools/lean/ci.py", "restore", str(archive), "--sha256", p["checkpoint_sha256"]]
    result = subprocess.run(command, check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (REVIEW / "restore.log").write_text(result.stdout)
    found = {}
    for path in (STATE / "cache").rglob("*"):
        require(not path.is_symlink(), "Restored cache contains a symlink")
        if path.is_file():
            found[path.relative_to(STATE).as_posix()] = path.stat().st_size
        else:
            require(path.is_dir(), "Restored cache contains a special file")
    require(set(found) == set(metadata["files_sha256"]) and sum(found.values()) == p["cache_bytes"], "Restored cache inventory differs")
    require(compiler(p) == IDENTITY, "Compiler changed during restore")
    current = verify_checkout(p)
    key = f"lean-v1-{ABI}-publication-warm-6e3577-{current['run_id']}-{current['run_attempt']}"
    write("restore-summary.json", {"acceptance": "dependency-progress-only-no-proof-acceptance", "command": command,
          "checkpoint_sha256": p["checkpoint_sha256"], "files": len(found), "bytes": sum(found.values()),
          "cache_key": key, "cache_ref": current["ref"], "identity": IDENTITY})
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        output.write("cache-key=" + key + "\n")


def finalize():
    p = pins(); current = verify_checkout(p)
    restored = json_bytes((REVIEW / "restore-summary.json").read_bytes())
    response = api("actions/caches?" + urlencode({"key": restored["cache_key"], "per_page": 100}))
    require(response["total_count"] <= 100, "Cache lookup would require pagination")
    matches = [entry for entry in response["actions_caches"] if entry["key"] == restored["cache_key"]]
    require(len(matches) == 1 and matches[0]["ref"] == current["ref"] and matches[0]["size_in_bytes"] > 0,
            "Saved warming cache is not unique in this PR scope")
    write("saved-cache.json", matches[0])
    files = {}
    for path in REVIEW.rglob("*"):
        require(not path.is_symlink(), "Warming provenance contains a symlink")
        if path.is_file():
            require(path.name != "inventory.json" or path.parent.name == "exporter", "Final inventory already exists")
            files[path.relative_to(REVIEW).as_posix()] = {"bytes": path.stat().st_size, "sha256": digest(path)}
        else:
            require(path.is_dir(), "Warming provenance contains a special file")
    require(len(files) <= 35 and sum(row["bytes"] for row in files.values()) <= 8 * 1024**2, "Warming provenance exceeds fixed bound")
    write("inventory.json", {"files": files, "acceptance": "dependency-progress-only-no-proof-acceptance"})


if __name__ == "__main__":
    {"authenticate": authenticate, "compiler": record_compiler, "restore": restore, "finalize": finalize}[sys.argv[1]]()
