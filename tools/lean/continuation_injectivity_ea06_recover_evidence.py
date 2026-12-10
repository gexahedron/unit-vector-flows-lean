#!/usr/bin/env python3
"""Recover and reconcile one immutable ea06 evidence artifact; never push Git.

This hosted helper invokes the unchanged independently reviewed v6 reader. It
does not invoke Lean, rebuild proofs, modify the checkout, change blueprint
status, or grant mathematical acceptance. Publication is a separate workflow
step with an exact branch-head check and an explicit path allowlist.
"""
from __future__ import annotations

import argparse
import base64
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile


REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-injectivity-ea06"
ORIGIN = "https://github.com/" + REPOSITORY + ".git"
PROOF = "464dd537240853d278e3bb76c383ebbff0ecc14e"
CONTROLLER = "6c8aa9aa9fa9ab6875ca314c1234461663f23892"
SOURCE_COMMIT = "37548fbdb87072a4c6bd4ab0099c60f4622df77d"
AUTHORITY_COMMIT = "ab39a60c7317c7bca3812a073ce39917fcb4d55f"
RUN, ATTEMPT, ARTIFACT = 48474703915, 2, 16369690795
ARTIFACT_NAME = "continuation-injectivity-ea06-staged-raw-48474703915-2"
OUTER_BYTES = 130418381
OUTER_SHA = "d109cc864d8a0231eacdb7efff3ea75649cd9c1dff551eff6ed89f7db3697944"
ARCHIVE_BYTES = 130371770
ARCHIVE_SHA = "e7c0a678bec6ab3fa7a1ea51d2d039d7077196b0b5f3d2c4fda9e247ad4bbf2a"
MANIFEST_SHA = "6682cd10f277d5d222469770aaa0628192c1dc749e1d5e93e8f31e616ce85a7a"
CHECKSUM_SHA = "c2b26c938a6bccb7b115c3e2c3c2a3fbcad3d1c459e347c6cbc58232b7b40dbc"
VERIFIER_SHA = "4ecd4b4ae669c9070bc3690b25f05e924b2232dd9b066f1451c84bb047505e11"
AUTHORITY_SHA = "5f06e70cd005329101cb1f3edd21db405f70cca4088f1b63580745d264980c40"
SOURCE_RECEIPT_SHA = "cf2c040a85834984e386f62fdb21982b09496133f9e89e1b468e89cdec2b652e"
REPORT_BYTES = 12155127
REPORT_SHA = "856445513c4db0b24b010eee6ef5734c385126fa270cfafc0dde693692509b71"
INDEX_BYTES = 202636
INDEX_SHA = "cfafba6ad7c20533ab37ce08fcd7aa4ea732ccfcc9f524c2133b07e2b2a1e4aa"
HISTORICAL_GZIP_SHA = "f75da133773971c81670918b2b0cc09f2afc92eeb398c0f64ac1c2a1bc8e0594"
ACCEPTANCE_SHA = "50ae7a4334787477a8fec3422bf2f2ac183ab1bdc55460c20d9bb214882902f1"
EVIDENCE = "docs/validation/continuation-injectivity-ea06/"
ACCEPTANCE_PATH = EVIDENCE + "hosted-48474703915-attempt-2/original-contract-acceptance.md"
SELF_PATH = "tools/lean/continuation_injectivity_ea06_recover_evidence.py"
PINS = {
    "verify_hosted_packet_v6.py": (
        SOURCE_COMMIT, EVIDENCE + "recovery/bounded-reader-v6/verify_hosted_packet_v6.py",
        "d0dda6ae57afb9a00f2661ea193c69ad529dd15f", VERIFIER_SHA, 76386),
    "acquisition-authority.json": (
        AUTHORITY_COMMIT, EVIDENCE + "recovery/local-reader-checkpoint/acquisition/acquisition-authority.json",
        "2ae3f42c12568b99a80a56c4cccae53822c2a6f5", AUTHORITY_SHA, 18215),
    "source-restoration-receipt.json.gz.b64": (
        SOURCE_COMMIT, EVIDENCE + "recovery/bounded-reader-v6/source-restoration-receipt.json.gz.b64",
        "22b4b47488ff7867ba9d32e085a34e97eb69689f",
        "53f5797d933efa433524c6aa3b7bf6285103c2f9ac0770674c2e771ac7fc4388", 337188),
}
PUBLIC_FILES = {
    "verification-v6-report.json.gz", "streamed-member-index.json",
    "artifact-manifest.json", "artifact-checksum.txt", "acquisition-authority.json",
    "hosted-recovery-run-api.json", "hosted-recovery-artifact-api.json",
    "hosted-recovery-source-restoration.json", "hosted-recovery-invocation.json",
    "hosted-recovery-resource-observations.jsonl", "hosted-recovery-summary.json", "README.md",
}
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse(data):
    return json.loads(data, object_pairs_hook=unique_object)


def write_json(path, value):
    data = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    with path.open("xb") as stream:
        stream.write(data)
    return data


def describe(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": sha(data), "git_blob_sha1": git_id(data)}


def clean_environment():
    environment = dict(os.environ)
    for name in list(environment):
        if (name in {"GITHUB_TOKEN", "GH_TOKEN", "GIT_DIR", "GIT_WORK_TREE",
                     "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES"}
                or name.startswith("GIT_CONFIG_")):
            environment.pop(name)
    environment.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1")
    return environment


def git(repository, *args, input_bytes=None):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repository), *args],
        input=input_bytes, stderr=subprocess.PIPE, env=clean_environment())


def ensure_commit(repository, commit):
    require(HEX40.fullmatch(commit), "Invalid immutable commit")
    try:
        actual = git(repository, "rev-parse", "--verify", commit + "^{commit}").decode().strip()
    except subprocess.CalledProcessError:
        # Read-only network fetch of one named commit; no branch or tag ref update.
        print(json.dumps({"phase": "fetch_pinned_history", "commit": commit}), flush=True)
        subprocess.run(
            ["git", "--no-replace-objects", "-C", str(repository), "fetch", "--no-tags",
             "--no-write-fetch-head", "--depth=1", "--filter=blob:none", ORIGIN, commit],
            check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            env=clean_environment(), timeout=300)
        actual = git(repository, "rev-parse", "--verify", commit + "^{commit}").decode().strip()
    require(actual == commit, "Pinned commit unavailable")


def pinned_blob(repository, pin):
    commit, path, expected_git, expected_sha, size = pin
    specification = commit + ":" + path
    actual_git = git(repository, "rev-parse", specification).decode().strip()
    require(actual_git == expected_git, "Historical source Git identity mismatch: " + path)
    require(int(git(repository, "cat-file", "-s", actual_git)) == size,
            "Historical source size mismatch: " + path)
    data = git(repository, "cat-file", "blob", actual_git)
    require(len(data) == size and git_id(data) == expected_git and sha(data) == expected_sha,
            "Historical source bytes mismatch: " + path)
    return data


def safe_path(name):
    path = PurePosixPath(name)
    require(isinstance(name, str) and name and not path.is_absolute()
            and ".." not in path.parts and str(path) == name and "\n" not in name,
            "Noncanonical source path")
    return name


def source_inventory(repository, receipt):
    rows = receipt["files"]
    require(receipt["proof_commit"] == PROOF and len(rows) == 3110
            and receipt["project_sources"] == 3102 and receipt["controls"] == 7
            and receipt["contribution_manifests"] == 1,
            "Wrong historical proof-source inventory")
    tree = {}
    for entry in git(repository, "ls-tree", "-r", "-z", PROOF).split(b"\0"):
        if entry:
            metadata, name = entry.split(b"\t", 1)
            mode, kind, oid = metadata.decode().split()
            tree[name.decode()] = (mode, kind, oid)
    for name, row in rows.items():
        safe_path(name)
        require(set(row) == {"bytes", "git_blob", "mode", "sha256"}
                and HEX40.fullmatch(row["git_blob"]) and HEX64.fullmatch(row["sha256"])
                and isinstance(row["bytes"], int) and 0 <= row["bytes"] <= 16 * 1024**2
                and row["mode"] in {"100644", "100755"}
                and tree.get(name) == (row["mode"], "blob", row["git_blob"]),
                "Proof source tree differs: " + name)
    require(len({row["git_blob"] for row in rows.values()}) == 3110,
            "Unexpected source object aliases")
    process = subprocess.Popen(
        ["git", "--no-replace-objects", "-C", str(repository), "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        env=clean_environment())
    actual = {}
    try:
        for name, expected in sorted(rows.items()):
            process.stdin.write((expected["git_blob"] + "\n").encode())
            process.stdin.flush()
            header = process.stdout.readline(256).decode().split()
            require(header == [expected["git_blob"], "blob", str(expected["bytes"])],
                    "Missing or malformed proof object: " + name)
            data = process.stdout.read(expected["bytes"])
            require(len(data) == expected["bytes"] and process.stdout.read(1) == b"\n"
                    and git_id(data) == expected["git_blob"] and sha(data) == expected["sha256"],
                    "Proof source object bytes differ: " + name)
            actual[name] = dict(expected)
        process.stdin.close()
        error = process.stderr.read(8192)
        require(process.wait(timeout=30) == 0, "Proof object reader failed: " + error.decode(errors="replace"))
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
        process.stdout.close()
        process.stderr.close()
    return actual


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


def api_get(path, token, *, redirect=False):
    # This function has no configurable host or write method.
    require(path in {f"actions/runs/{RUN}/attempts/{ATTEMPT}",
                     f"actions/artifacts/{ARTIFACT}", f"actions/artifacts/{ARTIFACT}/zip"},
            "API endpoint is outside the immutable artifact scope")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPOSITORY + "/" + path,
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "ea06-reviewed-evidence-recovery"}, method="GET")
    try:
        response = urllib.request.build_opener(NoRedirect).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if redirect and error.code == 302:
            location = error.headers.get("Location", "")
            error.close()
            parts = urllib.parse.urlsplit(location)
            require(parts.scheme == "https" and parts.hostname and parts.username is None
                    and parts.password is None and parts.port in {None, 443} and not parts.fragment,
                    "Unsafe authenticated download redirect")
            return location
        raise
    with response:
        require(not redirect and response.status == 200, "Unexpected API status")
        data = response.read(1024 * 1024 + 1)
        require(len(data) <= 1024 * 1024, "Artifact API response exceeded bound")
        return data


def authenticate_and_download(work, publication):
    token = os.environ.get("GITHUB_TOKEN", "")
    require(token, "Missing scoped Actions token")
    run_raw = api_get(f"actions/runs/{RUN}/attempts/{ATTEMPT}", token)
    artifact_raw = api_get(f"actions/artifacts/{ARTIFACT}", token)
    run, artifact = parse(run_raw), parse(artifact_raw)
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT
            and run["head_sha"] == CONTROLLER and run["head_branch"] == BRANCH
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["repository"]["full_name"] == REPOSITORY,
            "Fresh authority does not identify the successful original run")
    require(artifact["id"] == ARTIFACT and artifact["name"] == ARTIFACT_NAME
            and artifact["size_in_bytes"] == OUTER_BYTES
            and artifact["digest"] == "sha256:" + OUTER_SHA and artifact["expired"] is False
            and artifact["workflow_run"]["id"] == RUN
            and artifact["workflow_run"]["head_sha"] == CONTROLLER
            and artifact["workflow_run"]["head_branch"] == BRANCH,
            "Fresh artifact identity differs")
    expiration = datetime.datetime.fromisoformat(artifact["expires_at"].replace("Z", "+00:00"))
    require(expiration.tzinfo is not None and expiration > datetime.datetime.now(datetime.timezone.utc),
            "Artifact has expired")
    (publication / "hosted-recovery-run-api.json").write_bytes(run_raw)
    (publication / "hosted-recovery-artifact-api.json").write_bytes(artifact_raw)
    signed_url = api_get(f"actions/artifacts/{ARTIFACT}/zip", token, redirect=True)
    # The signed download request is newly constructed with no Authorization.
    request = urllib.request.Request(signed_url, headers={"User-Agent": "ea06-reviewed-evidence-recovery"}, method="GET")
    output = work / "artifact.zip"
    digest, count = hashlib.sha256(), 0
    started = time.monotonic()
    with urllib.request.urlopen(request, timeout=60) as response, output.open("xb") as stream:
        require(response.status == 200, "Artifact download failed")
        while True:
            block = response.read(1024 * 1024)
            if not block:
                break
            count += len(block)
            require(count <= OUTER_BYTES and time.monotonic() - started <= 600,
                    "Artifact download exceeded its byte/time bound")
            digest.update(block)
            stream.write(block)
    require(count == OUTER_BYTES and digest.hexdigest() == OUTER_SHA,
            "Downloaded artifact differs from authenticated exact ZIP")
    print(json.dumps({"phase": "artifact_authenticated", "artifact_id": ARTIFACT,
                      "bytes": count, "sha256": digest.hexdigest()}), flush=True)
    return artifact


def extract_packet(work):
    packet = work / "packet"
    packet.mkdir()
    expected = {"evidence.tar.gz": (ARCHIVE_BYTES, ARCHIVE_SHA),
                "manifest.json": (46145, MANIFEST_SHA), "evidence.sha256": (82, CHECKSUM_SHA)}
    with zipfile.ZipFile(work / "artifact.zip") as archive:
        members = archive.infolist()
        require(len(members) == 3 and {m.filename for m in members} == set(expected),
                "Outer ZIP does not have exactly the three original root members")
        for member in members:
            size, expected_sha = expected[member.filename]
            mode = (member.external_attr >> 16) & 0xFFFF
            require(not member.is_dir() and not (member.flag_bits & 1)
                    and (not stat.S_IFMT(mode) or stat.S_ISREG(mode)) and member.file_size == size,
                    "Unexpected ZIP member type or length")
            target = packet / member.filename
            count, digest = 0, hashlib.sha256()
            with archive.open(member) as source, target.open("xb") as output:
                while True:
                    block = source.read(1024 * 1024)
                    if not block:
                        break
                    count += len(block)
                    require(count <= size, "ZIP member exceeds original byte bound")
                    digest.update(block)
                    output.write(block)
            require(count == size and digest.hexdigest() == expected_sha, "Original packet member hash differs")
    return packet


def execute_reader(work, repository, publication, diagnostics):
    source = work / "verify_hosted_packet_v6.py"
    report = work / "verification-v6-report.json"
    command = [sys.executable, str(source), "--authority-json", str(work / "acquisition-authority.json"),
               "--outer-zip", str(work / "artifact.zip"), "--archive", str(work / "packet/evidence.tar.gz"),
               "--checksum-file", str(work / "packet/evidence.sha256"),
               "--outside-manifest", str(work / "packet/manifest.json"),
               "--git-repo", str(repository), "--output", str(report)]
    tracked = [source, work / "acquisition-authority.json", work / "artifact.zip",
               work / "packet/evidence.tar.gz", work / "packet/manifest.json", work / "packet/evidence.sha256"]
    before = {path.name: file_sha(path) for path in tracked}
    started, last_notice, samples = time.monotonic(), 0.0, 0
    stdout, stderr = diagnostics / "hosted-recovery.stdout.log", diagnostics / "hosted-recovery.stderr.log"
    observations_path = publication / "hosted-recovery-resource-observations.jsonl"
    with stdout.open("xb") as out, stderr.open("xb") as err, observations_path.open("x") as observations:
        process = subprocess.Popen(command, stdout=out, stderr=err, cwd=work, env=clean_environment())
        while process.poll() is None:
            elapsed = time.monotonic() - started
            row = {"elapsed_seconds": elapsed}
            try:
                wanted = ("VmPeak:", "VmSize:", "VmHWM:", "VmRSS:", "Threads:")
                row["process_status"] = [line for line in (Path("/proc") / str(process.pid) / "status").read_text().splitlines()
                                         if line.startswith(wanted)]
            except (FileNotFoundError, ProcessLookupError):
                pass
            spool = report.with_name(report.name + ".streamed")
            row["audit_rows_spooled"] = len(list((spool / "audit-records").glob("*.gz")))
            row["audit_fields_spooled"] = len(list((spool / "audit-fields").glob("*.gz")))
            observations.write(json.dumps(row, sort_keys=True) + "\n")
            observations.flush()
            samples += 1
            if elapsed - last_notice >= 30:
                print(json.dumps({"phase": "unchanged_v6_reader", **row}), flush=True)
                last_notice = elapsed
            if elapsed > 1800:
                process.kill()
                process.wait()
                raise TimeoutError("Read-only verifier exceeded 30 minutes; no publication accepted")
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
        code = process.wait()
    after = {path.name: file_sha(path) for path in tracked}
    invocation = {
        "schema": "ea06-hosted-read-only-verifier-invocation/v1", "command": command,
        "hosted_recovery_run": os.environ["GITHUB_RUN_ID"],
        "hosted_recovery_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "hosted_recovery_controller": os.environ["GITHUB_SHA"],
        "current_artifact_transport": "Authenticated GitHub REST API 302 followed by a separate unsigned HTTPS request",
        "historical_authority_sha256": AUTHORITY_SHA,
        "exit_code": code, "elapsed_seconds": time.monotonic() - started,
        "verifier_sha256": VERIFIER_SHA, "inputs_before": before, "inputs_after": after,
        "inputs_stable": before == after, "resource_samples": samples,
        "child_peak_resident_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        "stdout_sha256": file_sha(stdout), "stderr_sha256": file_sha(stderr),
        "report_sha256": file_sha(report) if report.exists() else None,
        "compiler_invocations": 0,
        "acceptance": "Compiler/provenance reconciliation only; separate semantic and integration reviews remain required",
    }
    write_json(publication / "hosted-recovery-invocation.json", invocation)
    require(code == 0 and before == after, "Unchanged verifier failed or its inputs changed")
    require(report.stat().st_size == REPORT_BYTES and file_sha(report) == REPORT_SHA,
            "Actual full report does not reproduce the independently accepted original bytes")
    index = report.with_name(report.name + ".streamed") / "index.json"
    require(index.stat().st_size == INDEX_BYTES and file_sha(index) == INDEX_SHA,
            "Actual complete member/declaration index does not reproduce original bytes")
    return report, index, invocation


def compress_report(report, target):
    with report.open("rb") as source, target.open("xb") as output:
        with gzip.GzipFile(filename="", mode="wb", fileobj=output, compresslevel=9, mtime=0) as encoded:
            shutil.copyfileobj(source, encoded, length=1024 * 1024)
    require(target.stat().st_size <= 16 * 1024**2, "Compressed report exceeds publication bound")
    count, digest = 0, hashlib.sha256()
    with gzip.open(target, "rb") as decoded:
        while True:
            block = decoded.read(1024 * 1024)
            if not block:
                break
            count += len(block)
            require(count <= REPORT_BYTES, "Compressed report roundtrip exceeds exact raw report")
            digest.update(block)
    require(count == REPORT_BYTES and digest.hexdigest() == REPORT_SHA,
            "Compressed report is not lossless")
    return describe(target)


def readme(artifact, compressed):
    return f"""# Continuation breaking injectivity: complete checked evidence

The original proof source is `{PROOF}` and its successful hosted controller is
`{CONTROLLER}`. [Actions run {RUN}, attempt {ATTEMPT}](https://github.com/{REPOSITORY}/actions/runs/{RUN}/attempts/{ATTEMPT})
contains the complete raw artifact **`{ARTIFACT_NAME}`**, ID **{ARTIFACT}**.
Fresh authenticated metadata for this recovery reports expiration at
**{artifact['expires_at']}**. The source and raw artifact hashes are preserved below.

## Actual checks

The unchanged common strict gate freshly checked all **13 owned Lean roots**.
The scoped validation also compiled the exact **7 additional prerequisites**.
The unchanged independently reviewed v6 reader reconciles all **120 output
facets**, complete compiler inputs, authenticated inherited cache and runtime,
and every emitted Audit declaration. Its Audit contains **146 declarations**,
**12 implementation origins**, **66 required public heads**, **73 definition
bodies**, and **48 private declarations**. It reports no owned axioms, `sorry`,
unsafe declarations, or partial declarations. The distinct inherited axioms
are `Quot.sound`, `Classical.choice`, and `propext`.

Compiler/provenance reconciliation is separate from the already preserved
[independent original-contract acceptance](original-contract-acceptance.md)
(SHA-256 `{ACCEPTANCE_SHA}`). That review accepts the original injectivity
deduction while retaining the same supplied correction family and original
phase data. The action remains conditional on the original coherent-corrections
and phase-slice producers; it does not close the whole Jain conjecture.

## Complete durable report and index

`verification-v6-report.json.gz` contains the **entire {REPORT_BYTES:,}-byte
report**, whose uncompressed SHA-256 is `{REPORT_SHA}`. The current gzip is
**{compressed['bytes']:,} bytes**, SHA-256 `{compressed['sha256']}`. Its timestamp
is zero and its actual decompression was checked against the complete original
report. Compression implementation details may change the compressed bytes;
the complete decompressed report must remain exactly the independently reviewed
original bytes.

`streamed-member-index.json` contains the complete original raw-member and
actual-declaration index, SHA-256 `{INDEX_SHA}`. Its `gzip_path` entries describe
the private lossless verifier spool; they do not claim those spool files are
copied into this Git directory. `artifact-manifest.json`, `artifact-checksum.txt`
and the exact historical `acquisition-authority.json` bind the report and index
to the original packet. Fresh run/artifact API snapshots are preserved separately.

The complete raw packet remains in the Actions artifact. The outer ZIP is
**{OUTER_BYTES:,} bytes**, SHA-256 `{OUTER_SHA}`. Its inner `evidence.tar.gz` is
**{ARCHIVE_BYTES:,} bytes**, SHA-256 `{ARCHIVE_SHA}`. It contains 238 raw evidence
files plus the manifest. This publication makes no claim that the complete raw
archive was copied into Git or reconstructed from fetched Git blobs.

## New hosted replay

`hosted-recovery-invocation.json` records this new actual execution of the exact
reviewed v6 reader, SHA-256 `{VERIFIER_SHA}`. It invokes no Lean compiler and
does not overwrite or fabricate historical local invocation records. The actual
report and complete index must reproduce their original hashes before any
publication step can proceed. `hosted-recovery-source-restoration.json` records
all 3,110 immutable proof-source objects checked before and after this replay.

The [reviewed reader source](../recovery/bounded-reader-v6/verify_hosted_packet_v6.py)
is unchanged. `hosted-recovery-summary.json` binds the current recovery controller,
the actual invocation and every published output. A later workflow step handles
the separately reviewed blueprint update and only an ordinary push to the owned
branch after checking its expected head. This reader helper performs no remote
Git writes and grants no new mathematical acceptance.
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    repository, output = args.repository.resolve(), args.output_dir.resolve()
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
            and os.environ.get("GITHUB_EVENT_NAME") == "push", "Not the authorized own-branch push workflow")
    head = os.environ.get("GITHUB_SHA", "")
    require(HEX40.fullmatch(head) and git(repository, "rev-parse", "HEAD").decode().strip() == head,
            "Checkout differs from immutable workflow head")
    require(git(repository, "status", "--porcelain=v1", "--untracked-files=all") == b"",
            "Controller checkout is not clean")
    git_dir = Path(git(repository, "rev-parse", "--absolute-git-dir").decode().strip()).resolve()
    require(not (git_dir / "objects/info/alternates").exists(), "Unchecked external Git alternates are not accepted")
    require(not output.exists() and not output.is_relative_to(repository)
            and not output.is_relative_to(git_dir), "Private output must be new and outside the checkout/object store")
    require(shutil.disk_usage(output.parent).free >= 4 * 1024**3,
            "Less than four GiB available for bounded evidence recovery")
    self_source = Path(__file__).resolve()
    require(self_source == (repository / SELF_PATH).resolve(), "Unexpected helper path")
    self_bytes = self_source.read_bytes()
    require(git(repository, "show", head + ":" + SELF_PATH) == self_bytes,
            "Executed helper differs from the immutable workflow checkout")
    acceptance = (repository / ACCEPTANCE_PATH).read_bytes()
    require(sha(acceptance) == ACCEPTANCE_SHA, "Independent semantic acceptance note changed")
    output.mkdir()
    work, publication, diagnostics = output / "work", output / "publication", output / "diagnostics"
    for directory in (work, publication, diagnostics):
        directory.mkdir()
    for commit in (SOURCE_COMMIT, AUTHORITY_COMMIT, PROOF):
        ensure_commit(repository, commit)
    historical = {name: pinned_blob(repository, pin) for name, pin in PINS.items()}
    for name in ("verify_hosted_packet_v6.py", "acquisition-authority.json"):
        (work / name).write_bytes(historical[name])
    encoded_receipt = b"".join(historical["source-restoration-receipt.json.gz.b64"].splitlines())
    source_raw = gzip.decompress(base64.b64decode(encoded_receipt, validate=True))
    require(len(source_raw) == 806024 and sha(source_raw) == SOURCE_RECEIPT_SHA,
            "Historical source receipt differs")
    source_receipt = parse(source_raw)
    before_sources = source_inventory(repository, source_receipt)
    print(json.dumps({"phase": "proof_sources_authenticated", "paths": len(before_sources),
                      "proof_commit": PROOF}), flush=True)
    artifact = authenticate_and_download(work, publication)
    packet = extract_packet(work)
    report, index, invocation = execute_reader(work, repository, publication, diagnostics)
    after_sources = source_inventory(repository, source_receipt)
    require(before_sources == after_sources and self_source.read_bytes() == self_bytes
            and git(repository, "rev-parse", "HEAD").decode().strip() == head
            and git(repository, "status", "--porcelain=v1", "--untracked-files=all") == b"",
            "Source/controller checkout changed during read-only replay")
    restoration = {"schema": "ea06-hosted-proof-source-restoration/v1", "proof_commit": PROOF,
                   "historical_receipt_sha256": SOURCE_RECEIPT_SHA, "verified_paths": len(after_sources),
                   "before_after_identical": True,
                   "canonical_source_map_sha256": sha(json.dumps(after_sources, sort_keys=True).encode()),
                   "compiler_invocations": 0, "remote_git_writes": 0,
                   "acceptance": "source identity only"}
    write_json(publication / "hosted-recovery-source-restoration.json", restoration)
    for source, name in ((index, "streamed-member-index.json"),
                         (packet / "manifest.json", "artifact-manifest.json"),
                         (packet / "evidence.sha256", "artifact-checksum.txt"),
                         (work / "acquisition-authority.json", "acquisition-authority.json")):
        shutil.copyfile(source, publication / name)
        require(source.read_bytes() == (publication / name).read_bytes(), "Publication copy differs")
    compressed = compress_report(report, publication / "verification-v6-report.json.gz")
    (publication / "README.md").write_text(readme(artifact, compressed))
    actual = parse(report.read_bytes())
    require(actual["thirteen_owned_fresh_roots_passed"] is True
            and actual["seven_prerequisites_passed"] is True
            and actual["exact_output_facets"] == 120 and actual["audit_summary"]["declarations"] == 146,
            "Unexpected actual report summary")
    inventory = {path.name: describe(path) for path in sorted(publication.iterdir())}
    summary = {"schema": "ea06-hosted-evidence-recovery-publication/v1",
               "repository": REPOSITORY, "branch": BRANCH, "expected_publication_parent": head,
               "recovery_run": os.environ["GITHUB_RUN_ID"], "recovery_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
               "helper_sha256": sha(self_bytes), "verifier_sha256": VERIFIER_SHA,
               "proof_commit": PROOF, "original_controller_commit": CONTROLLER,
               "original_run": RUN, "original_attempt": ATTEMPT, "original_artifact_id": ARTIFACT,
               "current_artifact_transport": "Authenticated GitHub REST API 302 followed by a separate unsigned HTTPS request",
               "historical_authority_sha256": AUTHORITY_SHA,
               "raw_archive_sha256": ARCHIVE_SHA, "report_sha256": REPORT_SHA,
               "streamed_index_sha256": INDEX_SHA, "complete_original_report_and_index_reproduced": True,
               "actual_gzip": compressed, "gzip_matches_historical_encoding": compressed["sha256"] == HISTORICAL_GZIP_SHA,
               "gzip_roundtrip_exact_original_report": True,
               "semantic_acceptance_note_sha256": ACCEPTANCE_SHA,
               "invocation_exit_code": invocation["exit_code"], "audit_summary": actual["audit_summary"],
               "files": inventory, "remote_git_writes_performed": 0,
               "scope": "Exact existing artifact replay and complete lossless report publication; no Lean rebuild, blueprint mutation or new mathematical acceptance"}
    write_json(publication / "hosted-recovery-summary.json", summary)
    require({p.name for p in publication.iterdir()} == PUBLIC_FILES
            and all(p.is_file() and not p.is_symlink() for p in publication.iterdir()),
            "Publication output leaves the closed file allowlist")
    require(sum(p.stat().st_size for p in publication.iterdir()) <= 20 * 1024**2,
            "Small evidence publication exceeded its byte bound")
    print(json.dumps({"phase": "complete_evidence_ready", "publication_files": len(PUBLIC_FILES),
                      "report_sha256": REPORT_SHA, "index_sha256": INDEX_SHA,
                      "gzip": compressed, "summary": describe(publication / "hosted-recovery-summary.json")}), flush=True)


if __name__ == "__main__":
    main()
