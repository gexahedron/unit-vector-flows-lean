#!/usr/bin/env python3
"""Read-only authenticated transport of one pinned diagnostic ZIP to job stdout.

This program does not build, restore caches, change repository refs, or decide
proof acceptance. Its only output is a bounded, hash-labelled evidence stream.
"""
from __future__ import annotations
import base64
import hashlib
import json
import os
import re
from pathlib import Path, PurePosixPath
import stat
import subprocess
import sys
import tempfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
API = "https://api.github.com/repos/" + REPO
CONTROL = Path("ci/cache-transport/identity-evidence-read-aa863.json")
PREFIX = "IDENTITY_EVIDENCE_V1 "
MAX_ZIP = 64 * 1024 * 1024
MAX_MEMBERS = 4096
MAX_EXPANDED = 64 * 1024 * 1024
MAX_MEMBER = 48 * 1024 * 1024
CHUNK = 12 * 1024

def require(ok: bool, message: str) -> None:
    if not ok:
        raise RuntimeError(message)

def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def canonical(value: object) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

API_OPENER = urllib.request.build_opener(NoRedirect)

def request_api(path: str, *, redirect: bool = False):
    require(path.startswith("/") and not path.startswith("//"), "invalid API path")
    token = os.environ.get("GH_TOKEN", "")
    require(bool(token), "read-only Actions token unavailable")
    request = urllib.request.Request(API + path, headers={
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "identity-evidence-read-aa863",
    })
    try:
        with API_OPENER.open(request, timeout=90) as response:
            require(not redirect, "artifact endpoint did not redirect")
            raw = response.read(16 * 1024 * 1024 + 1)
            require(len(raw) <= 16 * 1024 * 1024, "API response exceeds bound")
            return json.loads(raw)
    except urllib.error.HTTPError as error:
        if redirect and error.code in (301, 302, 303, 307, 308):
            location = error.headers.get("Location", "")
            parsed = urllib.parse.urlparse(location)
            require(parsed.scheme == "https" and parsed.username is None
                    and parsed.password is None and parsed.port in (None, 443),
                    "invalid artifact redirect")
            require((parsed.hostname or "").endswith(".blob.core.windows.net"),
                    "unexpected artifact download host")
            return location
        raise RuntimeError("approved GitHub API request failed with HTTP " + str(error.code)) from None
    except urllib.error.URLError:
        raise RuntimeError("approved GitHub API request unavailable") from None

def download_artifact(artifact: dict, path: Path) -> None:
    expected_size = artifact["size_in_bytes"]
    require(0 < expected_size <= MAX_ZIP, "diagnostic ZIP size outside bound")
    location = request_api("/actions/artifacts/" + str(artifact["id"]) + "/zip",
                           redirect=True)
    # The credential is deliberately absent from the signed-URL request.
    request = urllib.request.Request(location, headers={"User-Agent": "identity-evidence-read-aa863"})
    total = 0
    digest = hashlib.sha256()
    try:
        with urllib.request.urlopen(request, timeout=90) as response, path.open("xb") as output:
            while True:
                block = response.read(64 * 1024)
                if not block:
                    break
                total += len(block)
                require(total <= expected_size, "ZIP exceeds authenticated size")
                digest.update(block)
                output.write(block)
    except urllib.error.HTTPError as error:
        raise RuntimeError("artifact body download failed with HTTP " + str(error.code)) from None
    except urllib.error.URLError:
        raise RuntimeError("artifact body download unavailable") from None
    require(total == expected_size, "ZIP byte length mismatch")
    require(digest.hexdigest() == artifact["sha256"], "complete ZIP SHA256 mismatch")

def emit(event: dict) -> None:
    print(PREFIX + json.dumps(event, sort_keys=True, separators=(",", ":")), flush=True)

def emit_body(name: str, body: bytes, *, kind: str) -> None:
    emit({"event": "body_begin", "name": name, "kind": kind,
          "bytes": len(body), "sha256": sha(body)})
    count = 0
    for offset in range(0, len(body), CHUNK):
        block = body[offset:offset + CHUNK]
        emit({"event": "body_chunk", "name": name, "index": count,
              "bytes": len(block), "sha256": sha(block),
              "base64": base64.b64encode(block).decode("ascii")})
        count += 1
    emit({"event": "body_end", "name": name, "chunks": count,
          "bytes": len(body), "sha256": sha(body)})

def inspect_zip(path: Path, artifact: dict, producer_control: dict) -> tuple[list, list]:
    manifest = []
    selected = []
    seen = set()
    expanded = 0
    roots = producer_control["proof"]["expected"]["roots"] + producer_control["proof"]["expected"]["audits"]
    native_stems = {m.replace(".", "/") for m in roots}
    native_suffixes = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir")
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        require(len(infos) <= MAX_MEMBERS, "too many ZIP members")
        for info in infos:
            name = info.filename
            parts = name.rstrip("/").split("/")
            require(name and "\\" not in name and "\x00" not in name
                    and not name.startswith("/") and all(p not in ("", ".", "..") for p in parts),
                    "unsafe ZIP member path")
            require(name not in seen, "duplicate ZIP member")
            seen.add(name)
            mode = (info.external_attr >> 16) & 0xFFFF
            kind = stat.S_IFMT(mode)
            require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "unsupported ZIP member type")
            require(not (info.flag_bits & 1), "encrypted ZIP member")
            require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "unsupported ZIP compression")
            require(0 <= info.file_size <= MAX_MEMBER, "ZIP member exceeds bound")
            expanded += info.file_size
            require(expanded <= MAX_EXPANDED, "expanded ZIP exceeds bound")
            is_text = PurePosixPath(name).suffix in (".json", ".log", ".txt", ".sha256")
            skip_donor = name in artifact["hash_only_donor_maps"]
            retain = is_text and not skip_donor and not info.is_dir()
            if not info.is_dir() and not is_text:
                match = re.fullmatch(r"proof-evidence/state/runs/[0-9]+/strict/(.+)", name)
                require(match is not None and any(
                    match.group(1) == stem + suffix
                    for stem in native_stems for suffix in native_suffixes),
                    "undocumented nontext member; refusing to omit its body")
            # Every text body is retained in full unless it is the one explicitly
            # authenticated donor map. Archive bounds fail the entire operation;
            # they never select a prefix or silently omit a required proof body.
            digest = hashlib.sha256()
            body = bytearray() if retain else None
            size = 0
            # Reading every member completely verifies zipfile's CRC check.
            with archive.open(info) as member:
                while True:
                    block = member.read(64 * 1024)
                    if not block:
                        break
                    size += len(block)
                    require(size <= info.file_size, "member exceeds declared size")
                    digest.update(block)
                    if body is not None:
                        body.extend(block)
            require(size == info.file_size, "member byte length mismatch")
            if retain:
                bytes(body).decode("utf-8", errors="strict")
                selected.append((name, bytes(body)))
            manifest.append({"name": name, "bytes": size,
                             "compressed_bytes": info.compress_size,
                             "crc32": format(info.CRC, "08x"), "mode": mode,
                             "sha256": digest.hexdigest(),
                             "transport": ("utf8-body" if retain else
                               "hash-only-donor-map" if skip_donor else
                               "directory" if info.is_dir() else "hash-only-owned-native-facet")})
    require(set(artifact["required_text_members"]).issubset({name for name, _ in selected}),
            "required evidence members absent")
    require(set(artifact["hash_only_donor_maps"]).issubset(seen),
            "declared donor map absent")
    return sorted(manifest, key=lambda row: row["name"]), sorted(selected)

def verify_guard_coverage(manifest: list, selected: list, producer_control: dict) -> dict:
    bodies = dict(selected)
    entries = {entry["name"]: entry for entry in manifest}
    guard = json.loads(bodies["proof-evidence/guard.json"])
    require(guard["source_commit"] == producer_control["source_commit"],
            "artifact guard proof source differs")
    require(guard["source_git_blobs"] == {
        module: row["git_blob"] for module, row in producer_control["modules"].items()},
        "artifact guard source inventory differs")
    required = {}
    def need(name: str, digest: str | None = None) -> None:
        require(name in bodies, "required proof body missing or omitted: " + name)
        if digest is not None:
            require(sha(bodies[name]) == digest, "guard-listed proof digest differs: " + name)
        required[name] = sha(bodies[name])
    for probe in guard["probes"]:
        need("proof-evidence/probes/" + probe["name"] + ".log", probe["log_sha256"])
    builds = list(guard["warmups"]) + list(guard["owned_results"])
    if "log_sha256" in guard.get("full_fresh", {}):
        builds.append(guard["full_fresh"])
    for result in builds:
        if "log_sha256" not in result:
            continue
        label = result["name"]
        need("proof-evidence/plans/" + label + ".json", result["plan_sha256"])
        need("proof-evidence/logs/" + label + "-build.log", result["log_sha256"])
        need("proof-evidence/logs/" + label + "-plan.log")
        if "common_latest" not in result:
            continue
        run_path = result["common_latest"]["run"]
        match = re.fullmatch(
            r"/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean/"
            r"identity-cache-aa863/proof-evidence/state/runs/([0-9]+)", run_path)
        require(match is not None, "unrecognized common receipt path")
        prefix = "proof-evidence/state/runs/" + match.group(1) + "/"
        need(prefix + "plan.json")
        need(prefix + "summary.json")
        need(prefix + "logs/incremental.log")
        strict = prefix + "strict-results.json"
        if strict in bodies:
            need(strict)
            need(prefix + "strict-inherited.json")
            need(prefix + "logs/fresh-driver.log")
            for record in json.loads(bodies[strict])["records"]:
                if "log_sha256" in record:
                    need(prefix + "logs/" + record["module"] + ".log", record["log_sha256"])
                for relative, digest in record.get("outputs_sha256", {}).items():
                    name = prefix + relative
                    require(name in entries and entries[name]["sha256"] == digest,
                            "strict output member absent or hash mismatch")
        if result.get("fresh") and result["exit_code"] == 0:
            need(strict)
            need(prefix + "strict-inherited.json")
            need(prefix + "logs/fresh-driver.log")
    if "runtime_verifier" in guard:
        verification = guard["runtime_verifier"]
        need("proof-evidence/runtime-verifier.log", verification["log_sha256"])
        if verification.get("output_sha256") is not None:
            need("proof-evidence/runtime-verifier.json", verification["output_sha256"])
    return {"required_bodies": required, "complete": True,
            "meaning": "transport coverage only; no proof acceptance"}


def main() -> None:
    control_raw = CONTROL.read_bytes()
    control = json.loads(control_raw)
    require(control["schema"] == "identity-evidence-read-aa863-v1", "wrong reporter protocol")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "wrong reporter repository")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "wrong reporter trigger")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + control["reporter_branch"],
            "wrong reporter branch")
    checkout_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    require(checkout_sha == os.environ.get("GITHUB_SHA"), "reporter checkout mismatch")
    require(sha(Path(__file__).read_bytes()) == control["reporter_script_sha256"],
            "reporter script mismatch")
    require(sha(Path(control["reporter_workflow"]).read_bytes()) == control["reporter_workflow_sha256"],
            "reporter workflow mismatch")
    producer = control["producer"]
    require(producer["conclusion"] in ("success", "failure", "cancelled", "timed_out"),
            "producer final conclusion is not bound")
    run = request_api("/actions/runs/" + str(producer["run_id"]) +
                      "/attempts/" + str(producer["attempt"]))
    for field in ("id", "run_attempt", "head_sha", "head_branch", "event", "path",
                  "status", "conclusion"):
        expected = {"id": producer["run_id"], "run_attempt": producer["attempt"],
                    "head_sha": producer["helper_commit"], "head_branch": producer["branch"],
                    "event": "push", "path": producer["workflow"], "status": "completed",
                    "conclusion": producer["conclusion"]}[field]
        require(run.get(field) == expected, "producer run mismatch: " + field)
    require(run["repository"]["full_name"] == REPO
            and run["repository"]["id"] == producer["repository_id"]
            and run["head_repository"]["id"] == producer["repository_id"],
            "producer repository identity mismatch")
    job_page = request_api("/actions/runs/" + str(producer["run_id"]) +
                          "/attempts/" + str(producer["attempt"]) + "/jobs?per_page=100")
    require(job_page["total_count"] == 1 and len(job_page["jobs"]) == 1,
            "unexpected producer job set")
    job = job_page["jobs"][0]
    for field, expected in (("id", producer["job_id"]), ("run_id", producer["run_id"]),
                            ("run_attempt", producer["attempt"]),
                            ("head_sha", producer["helper_commit"]), ("name", "bounded-check"),
                            ("status", "completed"), ("conclusion", producer["conclusion"])):
        require(job.get(field) == expected, "producer job mismatch: " + field)
    helper_control = request_api("/git/blobs/" + producer["control_git_blob"])
    require(helper_control["sha"] == producer["control_git_blob"]
            and helper_control["encoding"] == "base64", "producer control blob mismatch")
    helper_control_raw = base64.b64decode(helper_control["content"], validate=False)
    require(sha(helper_control_raw) == producer["control_sha256"],
            "producer control bytes mismatch")
    producer_control = json.loads(helper_control_raw)
    require(producer_control["source_commit"] == producer["source_commit"],
            "producer proof source mismatch")
    evidence = []
    metadata = []
    with tempfile.TemporaryDirectory(prefix="identity-evidence-read-") as temporary:
        for expected in control["artifacts"]:
            actual = request_api("/actions/artifacts/" + str(expected["id"]))
            for field in ("id", "name", "size_in_bytes"):
                require(actual.get(field) == expected[field], "artifact metadata mismatch: " + field)
            require(actual.get("expired") is False
                    and actual.get("digest") == "sha256:" + expected["sha256"],
                    "artifact digest or expiration mismatch")
            for field, value in (("id", producer["run_id"]),
                                 ("head_sha", producer["helper_commit"]),
                                 ("head_branch", producer["branch"]),
                                 ("repository_id", producer["repository_id"]),
                                 ("head_repository_id", producer["repository_id"])):
                require(actual["workflow_run"].get(field) == value,
                        "artifact producer mismatch: " + field)
            zip_path = Path(temporary) / (str(expected["id"]) + ".zip")
            download_artifact(expected, zip_path)
            manifest, selected = inspect_zip(zip_path, expected, producer_control)
            evidence.append((expected, manifest, selected))
            metadata.append(actual)
        evidence_by_kind = {expected["kind"]: (manifest, selected)
                            for expected, manifest, selected in evidence}
        require(set(evidence_by_kind) == {"bounded-evidence", "checkpoint-status"},
                "both pinned diagnostic and status ZIPs are required")
        coverage = verify_guard_coverage(*evidence_by_kind["bounded-evidence"], producer_control)
        diagnostic_bodies = dict(evidence_by_kind["bounded-evidence"][1])
        status_bodies = dict(evidence_by_kind["checkpoint-status"][1])
        require(diagnostic_bodies["proof-evidence/guard.json"] == status_bodies["guard.json"],
                "diagnostic/status guards differ")
        # No body is emitted before both complete ZIPs, every member CRC and
        # every guard-listed log/receipt coverage check validate.
        emit({"event": "begin", "schema": control["schema"],
              "reporter_commit": checkout_sha, "reporter_control_sha256": sha(control_raw),
              "source_commit": producer["source_commit"], "producer_run": producer["run_id"],
              "producer_attempt": producer["attempt"], "producer_job": producer["job_id"],
              "proof_acceptance": "not assessed"})
        provenance = {"run": run, "job": job, "artifacts": metadata}
        emit_body("@producer-provenance.json", canonical(provenance), kind="provenance")
        emit_body("@producer-control.json", helper_control_raw, kind="producer-control")
        emit_body("@reporter-control.json", control_raw, kind="reporter-control")
        emit_body("@required-proof-body-coverage.json", canonical(coverage), kind="coverage")
        for expected, manifest, selected in evidence:
            name_prefix = str(expected["id"]) + "/"
            emit_body(name_prefix + "@member-manifest.json", canonical(manifest), kind="manifest")
            for name, body in selected:
                emit_body(name_prefix + name, body, kind="evidence")
            emit({"event": "artifact_end", "artifact_id": expected["id"],
                  "zip_bytes": expected["size_in_bytes"], "zip_sha256": expected["sha256"],
                  "members": len(manifest), "expanded_bytes": sum(x["bytes"] for x in manifest),
                  "manifest_sha256": sha(canonical(manifest)),
                  "retained_text_members": len(selected),
                  "retained_text_bytes": sum(len(body) for _, body in selected)})
        emit({"event": "end", "artifacts": len(evidence), "complete": True,
              "proof_acceptance": "not assessed"})

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        # Approved failures never print signed URLs, tokens, or arbitrary exception data.
        safe = str(error) if isinstance(error, RuntimeError) else type(error).__name__
        print(PREFIX + json.dumps({"event": "failure", "reason": safe}), flush=True)
        sys.exit(1)
