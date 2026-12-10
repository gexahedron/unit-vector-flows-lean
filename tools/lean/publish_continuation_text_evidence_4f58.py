#!/usr/bin/env python3
"""Transport exactly three previously reviewed public JSON inventories.

The original artifact is read privately and authenticated by exact hashes. Only
the three fixed UTF-8 JSON members below may be sent to the fixed repository's
Git-blob endpoint. This program never creates a tree, commit, ref, status, PR,
or mathematical acceptance. The opaque ZIP, tar and compiled files are never
uploaded. `inspect` is entirely local and never reads an authentication token.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import pathlib
import re
import sys
import tarfile
import tempfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile


REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH_REF = "refs/heads/work/continuation-local-fullness-text-publisher-4f58"
API_ROOT = "https://api.github.com"
ARTIFACT_ID = 16359461645
PROOF_COMMIT = "8aae6fe5829cafb925b5882268572ce5dbfa2054"
PROOF_CONTROLLER_COMMIT = "70c38f7dd2f777c20e6fa2e0d8997a7a6ff9406e"
PROOF_RUN_ID = 48451753075
PROOF_RUN_ATTEMPT = 1
PUBLIC_TEXT_MANIFEST_SHA256 = "f710f5eff1b34cc66792f7606ab3f75b25f72362e66a96b2db8286004084e03a"
PUBLIC_TEXT_SCOPE_REVIEW_SHA256 = "d9f4f7f728546fce5f78502748cff72a0d825e4a11c6b8f23b036041c5caf1f7"
ZIP_BYTES = 21676855
ZIP_SHA256 = "132e1dc48ed3a263d513ca090e0f4cc58dff713412197c551e2add778ade4b77"
INNER_NAME = "packet/evidence.tar.gz"
INNER_BYTES = 14576914
INNER_SHA256 = "f79faa188a8ed887df5ce3fd7651acdec90274a7c92810e9d16de6e00ee73935"
MAX_TAR_MEMBERS = 256
MAX_TAR_BYTES = 384 * 1024 * 1024
REPOSITORY_PREFIX = "blueprint/evidence/continuation-local-fullness-4f58/text/evidence/control/"
FILES = (
    {
        "name": "full-input-boundary.json",
        "member": "control/full-input-boundary.json",
        "bytes": 1673926,
        "sha256": "58fae89c475500a027d3b4ffc2603de04634539975ec15c89b2e631865c0acd2",
        "git_blob_sha1": "fd03104c2d30523610bcf8b880311d1501840ae7",
    },
    {
        "name": "runtime-after.json",
        "member": "control/runtime-after.json",
        "bytes": 2176132,
        "sha256": "e70b3f08c6d3b118eda208c1de7c2b9e071537bb102379f1d47edc5afecc40cb",
        "git_blob_sha1": "a03736c30df08f72c68f01b84efcab5d437da514",
    },
    {
        "name": "source-graph.json",
        "member": "control/source-graph.json",
        "bytes": 4693748,
        "sha256": "815dafdda828e7be1d4242d0e86d19c896db1ab70e10d39cf7842340fb1577de",
        "git_blob_sha1": "845384edef586c4ced0b5886dab6f0edfc15974c",
    },
)


class PublisherError(Exception):
    """A deliberately non-sensitive diagnostic message."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise PublisherError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def json_bytes(raw: bytes):
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise PublisherError("Invalid UTF-8 JSON") from error


def file_sha256(path: pathlib.Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def checked_inventories(archive: pathlib.Path) -> list[tuple[dict, str]]:
    """Read only three fixed members; never extract an archive to disk."""
    require(archive.is_file() and not archive.is_symlink(), "Invalid local archive")
    require(archive.stat().st_size == ZIP_BYTES and file_sha256(archive) == ZIP_SHA256,
            "Original artifact identity mismatch")
    with zipfile.ZipFile(archive) as outer:
        matches = [entry for entry in outer.infolist() if entry.filename == INNER_NAME]
        require(len(matches) == 1, "Expected exactly one pinned inner archive")
        entry = matches[0]
        require(entry.file_size == INNER_BYTES and not (entry.flag_bits & 1),
                "Invalid inner archive size or encryption")
        with outer.open(entry) as stream:
            inner = stream.read(INNER_BYTES + 1)
        require(len(inner) == INNER_BYTES and hashlib.sha256(inner).hexdigest() == INNER_SHA256,
                "Inner archive identity mismatch")
    result = []
    with tarfile.open(fileobj=io.BytesIO(inner), mode="r:gz") as packed:
        members = packed.getmembers()
        require(len(members) <= MAX_TAR_MEMBERS and
                sum(member.size for member in members) <= MAX_TAR_BYTES,
                "Inner archive exceeds reviewed bounds")
        for spec in FILES:
            matches = [member for member in members if member.name == spec["member"]]
            require(len(matches) == 1 and matches[0].isfile(),
                    "Missing or nonregular selected inventory")
            member = matches[0]
            require(member.size == spec["bytes"], "Selected inventory size mismatch")
            stream = packed.extractfile(member)
            require(stream is not None, "Selected inventory could not be read")
            with stream:
                raw = stream.read(spec["bytes"] + 1)
            require(len(raw) == spec["bytes"] and
                    hashlib.sha256(raw).hexdigest() == spec["sha256"],
                    "Selected inventory SHA256 mismatch")
            header = b"blob " + str(len(raw)).encode("ascii") + b"\0"
            require(hashlib.sha1(header + raw).hexdigest() == spec["git_blob_sha1"],
                    "Selected inventory Git identity mismatch")
            require(b"\0" not in raw and isinstance(json_bytes(raw), dict),
                    "Selected inventory is not a plain JSON object")
            result.append((dict(spec), raw.decode("utf-8")))
    require(len(result) == 3, "Incorrect selected inventory count")
    return result


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


def api_headers(token: str) -> dict[str, str]:
    return {
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "continuation-local-fullness-text-publisher-4f58",
    }


def check_https_location(location: str) -> str:
    parsed = urllib.parse.urlsplit(location)
    require(parsed.scheme == "https" and parsed.hostname and not parsed.username and
            not parsed.password and parsed.port in (None, 443) and not parsed.fragment,
            "Invalid HTTPS artifact redirect")
    return location


def bounded_copy(response, destination: pathlib.Path) -> None:
    total = 0
    digest = hashlib.sha256()
    with destination.open("xb") as output:
        while True:
            chunk = response.read(min(1024 * 1024, ZIP_BYTES - total + 1))
            if not chunk:
                break
            total += len(chunk)
            require(total <= ZIP_BYTES, "Artifact download exceeds exact size")
            digest.update(chunk)
            output.write(chunk)
    require(total == ZIP_BYTES and digest.hexdigest() == ZIP_SHA256,
            "Downloaded artifact identity mismatch")


def download_artifact(token: str, destination: pathlib.Path) -> None:
    """The token is sent only to api.github.com; never to a redirect target."""
    opener = urllib.request.build_opener(NoRedirect())
    url = API_ROOT + "/repos/" + REPOSITORY + "/actions/artifacts/" + str(ARTIFACT_ID) + "/zip"
    request = urllib.request.Request(url, headers=api_headers(token), method="GET")
    for redirects in range(4):
        try:
            with opener.open(request, timeout=60) as response:
                require(response.status == 200, "Unexpected artifact response")
                bounded_copy(response, destination)
                return
        except urllib.error.HTTPError as error:
            if error.code not in (301, 302, 303, 307, 308):
                raise PublisherError("Artifact HTTP request failed with status " + str(error.code)) from None
            location = error.headers.get("Location", "")
            error.close()
            require(redirects < 3 and bool(location), "Invalid artifact redirect count")
            url = check_https_location(location)
            # This request intentionally has no Authorization header.
            request = urllib.request.Request(url, headers={
                "User-Agent": "continuation-local-fullness-text-publisher-4f58"}, method="GET")
        except (urllib.error.URLError, OSError) as error:
            raise PublisherError("Artifact transport failed") from error
    raise PublisherError("Artifact redirect sequence did not complete")


def create_text_blob(token: str, spec: dict, text: str) -> str:
    # Recheck the exact data immediately before the sole permitted write request.
    raw = text.encode("utf-8")
    require(len(raw) == spec["bytes"] and
            hashlib.sha256(raw).hexdigest() == spec["sha256"], "Pre-POST inventory mismatch")
    payload = json.dumps({"content": text, "encoding": "utf-8"}, ensure_ascii=False).encode("utf-8")
    require(len(payload) <= 12 * 1024 * 1024, "Unexpected text request size")
    headers = api_headers(token)
    headers["Content-Type"] = "application/json; charset=utf-8"
    request = urllib.request.Request(API_ROOT + "/repos/" + REPOSITORY + "/git/blobs",
                                     data=payload, headers=headers, method="POST")
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=90) as response:
            require(response.status == 201, "Unexpected Git blob creation status")
            reply = response.read(65537)
    except urllib.error.HTTPError as error:
        raise PublisherError("Git blob request failed with status " + str(error.code)) from None
    except (urllib.error.URLError, OSError) as error:
        raise PublisherError("Git blob transport outcome is uncertain; inspect object before retry") from error
    require(len(reply) <= 65536, "Unexpected Git blob response size")
    decoded = json_bytes(reply)
    require(isinstance(decoded, dict) and decoded.get("sha") == spec["git_blob_sha1"],
            "Returned Git blob identity mismatch")
    return decoded["sha"]


def base_receipt(mode: str) -> dict:
    return {
        "schema": "continuation-local-fullness-three-text-blob-transport/v1",
        "mode": mode,
        "scope": "Exact three reviewed UTF-8 JSON inventories only; no tree/ref or mathematical acceptance",
        "proofCommit": PROOF_COMMIT,
        "proofControllerCommit": PROOF_CONTROLLER_COMMIT,
        "proofRunId": PROOF_RUN_ID,
        "proofRunAttempt": PROOF_RUN_ATTEMPT,
        "sourceArtifactId": ARTIFACT_ID,
        "sourceZipBytes": ZIP_BYTES,
        "sourceZipSha256": ZIP_SHA256,
        "innerTarBytes": INNER_BYTES,
        "innerTarSha256": INNER_SHA256,
        "publicTextManifestSha256": PUBLIC_TEXT_MANIFEST_SHA256,
        "publicTextScopeReviewSha256": PUBLIC_TEXT_SCOPE_REVIEW_SHA256,
        "scriptSha256": file_sha256(pathlib.Path(__file__)),
        "selected": [],
        "uploaded": [],
        "writes": "Only POST /repos/gexahedron/unit-vector-flows-lean/git/blobs with encoding=utf-8",
        "excluded": ["Opaque ZIP/tar content", "Compiled bytes", "Raw archive parts",
                     "Credential values", "Private access identifiers", "Tree/ref/status/PR updates"],
    }


def save_receipt(destination: pathlib.Path, receipt: dict) -> None:
    destination.parent.mkdir(parents=True, exist_ok=True)
    temporary = destination.with_suffix(destination.suffix + ".tmp")
    with temporary.open("w", encoding="utf-8") as output:
        json.dump(receipt, output, indent=2, ensure_ascii=False)
        output.write("\n")
        output.flush()
        os.fsync(output.fileno())
    os.replace(temporary, destination)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("inspect", "publish"))
    parser.add_argument("--archive", type=pathlib.Path,
                        help="Exact local original ZIP; accepted only by inspect")
    parser.add_argument("--output", type=pathlib.Path, required=True)
    args = parser.parse_args()
    require(not args.output.exists(), "Refusing to overwrite an existing receipt")
    receipt = base_receipt(args.mode)
    phase = "preflight"
    try:
        if args.mode == "inspect":
            require(args.archive is not None, "Inspect requires the exact local archive")
            inventories = checked_inventories(args.archive)
        else:
            require(args.archive is None, "Publish cannot use a caller-supplied archive")
            require(os.environ.get("GITHUB_ACTIONS") == "true" and
                    os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
                    os.environ.get("GITHUB_REF") == BRANCH_REF and
                    os.environ.get("GITHUB_EVENT_NAME") == "push",
                    "Publish is restricted to the exact dedicated workflow branch")
            publisher_commit = os.environ.get("GITHUB_SHA", "")
            require(re.fullmatch(r"[0-9a-f]{40}", publisher_commit) is not None,
                    "Invalid publisher source commit")
            token = os.environ.get("GITHUB_TOKEN", "")
            require(bool(token) and "\n" not in token and "\r" not in token,
                    "Missing runner GitHub token")
            receipt["publisherCommit"] = publisher_commit
            phase = "download-authenticated-artifact"
            with tempfile.TemporaryDirectory(prefix="continuation-text-4f58-") as directory:
                archive = pathlib.Path(directory) / "original-artifact.zip"
                download_artifact(token, archive)
                phase = "verify-three-fixed-json-members"
                inventories = checked_inventories(archive)
        for spec, _ in inventories:
            receipt["selected"].append({**spec, "repositoryPath": REPOSITORY_PREFIX + spec["name"]})
        receipt["allSelectedBytesVerifiedBeforeAnyPost"] = True
        receipt["status"] = "selected-three-reviewed-text-files"
        save_receipt(args.output, receipt)
        if args.mode == "publish":
            for spec, text in inventories:
                phase = "create-text-blob-" + spec["name"]
                returned = create_text_blob(token, spec, text)
                record = {**spec, "repositoryPath": REPOSITORY_PREFIX + spec["name"],
                          "returnedGitBlobSha1": returned, "encoding": "utf-8"}
                receipt["uploaded"].append(record)
                save_receipt(args.output, receipt)
                print(json.dumps({"verifiedTextBlob": spec["name"], "gitBlobSha1": returned}), flush=True)
        receipt["status"] = ("three-unreferenced-text-blobs-verified" if args.mode == "publish"
                             else "three-reviewed-text-members-locally-verified")
        save_receipt(args.output, receipt)
        print(json.dumps({"status": receipt["status"], "selected": len(receipt["selected"]),
                          "uploaded": len(receipt["uploaded"])}), flush=True)
        return 0
    except Exception as error:
        receipt["status"] = "stopped-without-final-transport-acceptance"
        receipt["stoppedPhase"] = phase
        receipt["errorType"] = type(error).__name__
        receipt["error"] = str(error) if isinstance(error, PublisherError) else "Non-sensitive failure diagnostic"
        save_receipt(args.output, receipt)
        print(json.dumps({"status": receipt["status"], "phase": phase,
                          "errorType": type(error).__name__, "error": receipt["error"]}), flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())
