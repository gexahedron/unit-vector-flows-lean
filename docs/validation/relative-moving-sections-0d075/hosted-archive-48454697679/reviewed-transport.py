#!/usr/bin/env python3
"""Authenticate and publish exact evidence on one new, isolated Git branch.

This transport program does not run Lean or change the compiler validator.
It preserves the exact original provider ZIPs and exports selected original
run-six members for independent review. Mathematical acceptance stays separate.
"""
import argparse
import base64
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import sys
import tarfile
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
API = "https://api.github.com/repos/" + REPO
PREFIX = "docs/validation/relative-moving-sections-0d075/"
R4DIR = PREFIX + "hosted-archive-48416602614/"
R6DIR = PREFIX + "hosted-archive-48427760795/"
CHUNK = 262144
MAX_MEMBER = 96 * 1024 * 1024
MAX_TAR = 192 * 1024 * 1024
SUFFIXES = (".olean.private", ".olean.server", ".ir.sig", ".olean", ".ilean", ".ir")
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
COMMON = "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"
REQUIREMENTS = "95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c"
QUALIFICATION = "b27169fc71b5d48023731456814a21de6c6aedb98008dc0a85e4dbb948fb9ed5"
MANIFEST_BLOB = "d5d704cb59298b0fa7b35e87806819d8e163ada5"
MANIFEST_SHA256 = "d50322de27f5bd963032b70fed358b5df60aa56a5e3089f5bdacdba3d8a91993"
INDEX_BLOB = "b897c57655347123eff61d3261fc44bd4c0a8b50"
INDEX_SHA256 = "5cce5cfb80d4bc1507a8c6c1d7ef90dae3b400ed7c13ac1bf5dd62b7c79d342c"
ASSEMBLER_BLOB = "3c3ed7b48dee2045619a30b2ffff1ee0e0aed3db"
ROOTS = ["JainFirst.Pairwise.NativeRelativeContinuationSection" + x for x in (
    "JointReadout", "MovingNormalize", "MovingCoefficients", "MovingZero",
    "MovingAttachment", "MovingReferenceGeometry", "MovingReference",
    "MovingReferenceTransport", "MovingEndJets", "MovingReferenceSelected",
    "MovingSelectedAttachment", "MovingConstructedAudit")]
AUDIT = "JainFirst.Pairwise.NativeRelativeContinuationSectionMovingConstructedAudit"
PINS = {
    "r4": {"artifact": 16344001650, "run": 48416602614, "bytes": 16331001,
           "zip_sha256": "170049e4993b9fa26daeecca298374df8ffcf1660eb4f0d500773531e620b0ef",
           "tar_sha256": "22d98dccee9ca4fd6b82bfa6e16a91e4317e8a40275de929e685491f32665a67",
           "proof": "ef8e08d8f6918e0fa2285c1ad0713dc47acfab21",
           "helper": "5992225a429ccb6e93d1079410f999fdabab10c2",
           "members": 4992},
    "r6": {"artifact": 16348767654, "run": 48427760795, "bytes": 16964150,
           "zip_sha256": "06634547e5c9c809dba3027e9744baa35a48e171fac89a73b0c2426b3cde1a17",
           "proof": "6e2c4d2df363d4a3f933c4f61548be97f104e86b",
           "helper": "c91b743c993323f1a1cebef1b0ae91aaeeededba"},
}
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
PRIVATE_URL = re.compile(
    rb"https?://[^\s\"'<>]*(?:[?&]|%3[fF]|%26)"
    rb"(?:sig|se|sp|sv|token|access_token|X-Amz-Signature|X-Goog-Signature)=",
    re.IGNORECASE)

class Rejected(RuntimeError):
    pass

def require(test, label):
    if not test:
        raise Rejected(label)

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def blob_ids(data):
    framed = b"blob " + str(len(data)).encode("ascii") + b"\0" + data
    return {"bytes": len(data), "sha256": sha256(data),
            "git_blob_sha1": hashlib.sha1(framed).hexdigest(),
            "git_blob_sha256": sha256(framed)}

def canonical(data):
    return (json.dumps(data, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode()

def safe_name(name):
    require(isinstance(name, str) and bool(name), "Empty member name")
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and
            p.as_posix() == name and "\\" not in name and "\0" not in name,
            "Non-canonical member path")
    return p

def digest_file(path):
    h = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Github:
    def __init__(self, token):
        require(bool(token) and "\n" not in token, "GitHub token missing")
        self.token = token
        self.opener = urllib.request.build_opener(NoRedirect())
        self.trees = {}
        self.commits = {}
        self.created_blobs = 0
        self.last_write = 0.0

    def scan(self, data):
        require(self.token.encode() not in data, "Credential bytes in publication")
        require(PRIVATE_URL.search(data) is None, "Signed locator in publication")

    def call(self, path, payload=None, missing_ok=False):
        require(path.startswith("/") and not path.startswith("//") and
                "://" not in path and "\n" not in path, "Invalid API path")
        if payload is not None:
            require(path in ("/git/blobs", "/git/trees", "/git/commits", "/git/refs"),
                    "Write endpoint outside isolated publisher scope")
        raw = None if payload is None else json.dumps(payload).encode()
        for retry in range(3):
            if raw is not None:
                # Pace content creation below sixty writes per minute.
                time.sleep(max(0.0, 1.1 - (time.monotonic() - self.last_write)))
                self.last_write = time.monotonic()
            request = urllib.request.Request(API + path, data=raw, headers={
                "Authorization": "Bearer " + self.token,
                "Accept": "application/vnd.github+json",
                "Content-Type": "application/json",
                "X-GitHub-Api-Version": "2022-11-28",
                "User-Agent": "jain-0d075-exact-evidence-publisher",
            }, method="GET" if raw is None else "POST")
            try:
                with self.opener.open(request, timeout=90) as response:
                    data = response.read(160 * 1024 * 1024 + 1)
                require(len(data) <= 160 * 1024 * 1024, "API response exceeds bound")
                return json.loads(data)
            except urllib.error.HTTPError as error:
                code = error.code
                retry_after = error.headers.get("Retry-After", "")
                error.close()
                if code == 404 and missing_ok and payload is None:
                    return None
                # Retry only an explicit bounded server rate-limit rejection.
                # Network failures and ambiguous writes are never retried here.
                if code in (403, 429) and retry < 2 and retry_after.isdigit() and 0 < int(retry_after) <= 60:
                    time.sleep(int(retry_after))
                    continue
                raise Rejected("GitHub API request failed with HTTP " + str(code)) from None
            except urllib.error.URLError:
                raise Rejected("GitHub API transport failed") from None
        raise Rejected("GitHub API retry bound reached")

    def blob(self, sha, missing_ok=False):
        require(HEX40.fullmatch(sha) is not None, "Invalid Git object identity")
        row = self.call("/git/blobs/" + sha, missing_ok=missing_ok)
        if row is None:
            return None
        require(row.get("sha") == sha and row.get("encoding") == "base64",
                "Git blob metadata mismatch")
        try:
            data = base64.b64decode("".join(row["content"].split()), validate=True)
        except (ValueError, KeyError):
            raise Rejected("Git blob encoding invalid") from None
        require(len(data) == row["size"] and blob_ids(data)["git_blob_sha1"] == sha,
                "Git blob content mismatch")
        return data

    def ensure_blob(self, data):
        expected = blob_ids(data)["git_blob_sha1"]
        existing = self.blob(expected, missing_ok=True)
        if existing is not None:
            require(existing == data, "Existing Git bytes differ")
            return expected, False
        self.scan(data)
        row = self.call("/git/blobs", {
            "encoding": "base64", "content": base64.b64encode(data).decode("ascii")})
        require(row.get("sha") == expected, "Created Git blob identity mismatch")
        # Read back actual bytes before this blob is attached to a tree.
        require(self.blob(expected) == data, "Created Git blob readback differs")
        self.created_blobs += 1
        return expected, True

    def tree(self, sha):
        if sha not in self.trees:
            require(HEX40.fullmatch(sha) is not None, "Invalid tree identity")
            row = self.call("/git/trees/" + sha)
            require(row.get("sha") == sha and not row.get("truncated", False),
                    "Git tree response incomplete")
            entries = row.get("tree", [])
            require(len({x["path"] for x in entries}) == len(entries), "Duplicate Git tree name")
            for x in entries:
                require("/" not in x["path"] and x["path"] not in (".", ".."),
                        "Invalid Git tree component")
            self.trees[sha] = {x["path"]: x for x in entries}
        return self.trees[sha]

    def commit(self, sha):
        if sha not in self.commits:
            require(HEX40.fullmatch(sha) is not None, "Invalid commit identity")
            row = self.call("/git/commits/" + sha)
            require(row.get("sha") == sha and HEX40.fullmatch(row["tree"]["sha"]),
                    "Commit metadata mismatch")
            self.commits[sha] = row
        return self.commits[sha]

    def entry(self, commit, name):
        components = safe_name(name).parts
        tree = self.commit(commit)["tree"]["sha"]
        for i, part in enumerate(components):
            row = self.tree(tree).get(part)
            if row is None:
                return None
            if i == len(components) - 1:
                return row
            require(row["type"] == "tree", "Source path traverses a non-tree")
            tree = row["sha"]
        raise Rejected("Invalid source path")

    def source(self, commit, name):
        row = self.entry(commit, name)
        require(row is not None and row["type"] == "blob" and
                row["mode"] in ("100644", "100755"), "Source blob absent or non-regular")
        return self.blob(row["sha"])

    def download(self, pin, path):
        metadata = self.call("/actions/artifacts/" + str(pin["artifact"]))
        require(metadata.get("id") == pin["artifact"] and not metadata.get("expired"),
                "Artifact unavailable or expired")
        require(metadata.get("size_in_bytes") == pin["bytes"] and
                metadata.get("digest") == "sha256:" + pin["zip_sha256"],
                "Provider archive identity differs")
        producer = metadata["workflow_run"]
        require(producer["id"] == pin["run"] and producer["head_sha"] == pin["helper"] and
                producer["repository_id"] == 1477884363 and
                producer["head_repository_id"] == 1477884363, "Provider source binding differs")
        url = API + "/actions/artifacts/" + str(pin["artifact"]) + "/zip"
        authorized = True
        response = None
        for _ in range(6):
            parts = urllib.parse.urlsplit(url)
            host = (parts.hostname or "").lower()
            require(parts.scheme == "https" and not parts.username and not parts.password and
                    not parts.fragment and parts.port in (None, 443), "Unsafe redirect target")
            require(host in ("api.github.com", "github.com") or
                    host.endswith(".blob.core.windows.net") or
                    host.endswith(".githubusercontent.com"), "Unexpected artifact host")
            headers = {"User-Agent": "jain-0d075-exact-evidence-publisher",
                       "Accept": "application/vnd.github+json"}
            if authorized:
                require(host == "api.github.com", "Authorization host mismatch")
                headers["Authorization"] = "Bearer " + self.token
            try:
                response = self.opener.open(
                    urllib.request.Request(url, headers=headers), timeout=90)
                break
            except urllib.error.HTTPError as error:
                if error.code in (301, 302, 303, 307, 308):
                    location = error.headers.get("Location")
                    error.close()
                    require(bool(location), "Artifact redirect has no destination")
                    url = urllib.parse.urljoin(url, location)
                    # No credential follows any redirect, including same-host redirects.
                    authorized = False
                    continue
                raise Rejected("Artifact download failed with HTTP " + str(error.code)) from None
            except urllib.error.URLError:
                raise Rejected("Artifact download transport failed") from None
        require(response is not None, "Too many artifact redirects")
        h, total = hashlib.sha256(), 0
        with response, path.open("xb") as output:
            while True:
                block = response.read(1024 * 1024)
                if not block:
                    break
                total += len(block)
                require(total <= pin["bytes"], "Provider download exceeds pinned size")
                output.write(block)
                h.update(block)
        require(total == pin["bytes"] and h.hexdigest() == pin["zip_sha256"],
                "Downloaded provider bytes differ")
        # Only public metadata is returned; the redirect URL is never stored.
        return {k: metadata[k] for k in (
            "id", "name", "size_in_bytes", "digest", "created_at", "expires_at",
            "expired", "workflow_run")}

def scan_stream(api, source, output=None):
    h, count, tail = hashlib.sha256(), 0, b""
    for block in iter(lambda: source.read(1024 * 1024), b""):
        api.scan(tail + block)
        tail = block[-8192:]
        h.update(block)
        count += len(block)
        require(count <= MAX_MEMBER, "Individual evidence member exceeds bound")
        if output is not None:
            output.write(block)
    return count, h.hexdigest()

def inspect_archive(api, pin, archive, work, export=False):
    work.mkdir()
    tar_gz = work / "evidence.tar.gz"
    with zipfile.ZipFile(archive) as z:
        require(sorted(z.namelist()) == ["evidence.sha256", "evidence.tar.gz"],
                "Provider ZIP inventory differs")
        require(len(z.infolist()) == 2 and all(not x.is_dir() for x in z.infolist()),
                "Duplicate or directory ZIP entry")
        require(z.getinfo("evidence.sha256").file_size <= 4096, "Oversized checksum sidecar")
        expected_tar = z.read("evidence.sha256").decode("ascii").split()[0]
        require(HEX64.fullmatch(expected_tar) is not None, "Invalid inner TAR checksum")
        with z.open("evidence.tar.gz") as source, tar_gz.open("xb") as output:
            shutil.copyfileobj(source, output, 1024 * 1024)
    inner = digest_file(tar_gz)
    require(inner == expected_tar and ("tar_sha256" not in pin or inner == pin["tar_sha256"]),
            "Inner TAR digest differs")
    # Consume the complete gzip stream, including its CRC/footer, before parsing TAR.
    raw_tar, total, raw_digest = work / "evidence.tar", 0, hashlib.sha256()
    with gzip.open(tar_gz, "rb") as source, raw_tar.open("xb") as output:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            total += len(block)
            require(total <= MAX_TAR, "Expanded TAR exceeds bound")
            raw_digest.update(block)
            output.write(block)
    members, selected, seen = {}, {}, set()
    wanted = {
        "context.json", "strict-summary.json", "executed-validator.py",
        "exact-inherited-cohort-requirements.json", "inherited-qualification.json",
        "common-strict-run/plan.json", "common-strict-run/strict-results.json",
        "common-strict-run/strict-inherited.json",
    }
    with tarfile.open(raw_tar, mode="r:") as tar:
        for member in tar:
            name = member.name
            p = safe_name(name)
            require(name not in seen and p.parts[0] == "evidence", "Unexpected TAR member")
            seen.add(name)
            require(len(seen) <= 12000, "Too many evidence members")
            require(member.isdir() or member.isfile(), "Non-regular TAR member")
            if member.isdir():
                continue
            require(0 <= member.size <= MAX_MEMBER, "TAR member size exceeds bound")
            relative = p.relative_to("evidence").as_posix()
            save = export and (relative in wanted or relative.startswith("proof-source/") or
                               relative.startswith("common-strict-run/logs/"))
            source = tar.extractfile(member)
            require(source is not None, "Unreadable evidence member")
            if save:
                destination = work / "selected" / relative
                destination.parent.mkdir(parents=True, exist_ok=True)
                with source, destination.open("xb") as output:
                    size, checksum = scan_stream(api, source, output)
                selected[relative] = destination
            else:
                with source:
                    size, checksum = scan_stream(api, source)
            require(size == member.size, "Truncated evidence member")
            members[relative] = {"bytes": size, "sha256": checksum}
    if "members" in pin:
        require(len(members) == pin["members"], "Original member count differs")
    return {"inner_tar_sha256": inner, "raw_tar_sha256": raw_digest.hexdigest(),
            "raw_tar_bytes": total, "regular_members": len(members),
            "members": members, "selected": selected}

def verify_run6(api, archive):
    selected, members = archive["selected"], archive["members"]
    def parsed(name):
        require(name in selected, "Required original evidence member absent")
        return json.loads(selected[name].read_bytes())
    context = parsed("context.json")
    pin = PINS["r6"]
    require(context["proof_source_commit"] == pin["proof"] and
            context["producer"]["GITHUB_SHA"] == pin["helper"] and
            str(context["producer"]["GITHUB_RUN_ID"]) == str(pin["run"]) and
            context["producer"]["GITHUB_REPOSITORY"] == REPO, "Run-six context differs")
    require(context["compiler_sha256"] == COMPILER and
            context["requirements_sha256"] == REQUIREMENTS, "Run-six context pins differ")
    require(members["exact-inherited-cohort-requirements.json"]["sha256"] == REQUIREMENTS and
            members["inherited-qualification.json"]["sha256"] == QUALIFICATION,
            "Inherited evidence identity differs")
    plan = parsed("common-strict-run/plan.json")
    require(len(plan["roots"]) == 12 and set(plan["roots"]) == set(ROOTS) and
            plan["audits"] == [AUDIT], "Owned root inventory differs")
    source_bindings = {}
    for name, path in selected.items():
        if name.startswith("proof-source/"):
            relative = name.removeprefix("proof-source/")
            original = api.source(pin["proof"], relative)
            require(original == path.read_bytes(), "Frozen source differs from pinned Git commit")
            source_bindings[relative] = sha256(original)
    expected_source_names = {m.replace(".", "/") + ".lean" for m in ROOTS} | {
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/lean/ci.py",
        "ci/lean/contributions/relative-moving-sections-0d075.json"}
    require(set(source_bindings) == expected_source_names,
            "Expected the exact twelve sources and five configuration paths")
    require(source_bindings["tools/lean/ci.py"] == COMMON, "Common compiler helper differs")
    validator = api.source(pin["helper"], "tools/lean/moving-sections-0d075/validate.py")
    require(selected["executed-validator.py"].read_bytes() == validator,
            "Executed validator differs from pinned helper source")
    summary = parsed("strict-summary.json")
    require(summary["source_commit"] == pin["proof"] and
            summary["common_helper_sha256"] == COMMON, "Strict summary source binding differs")
    results = parsed("common-strict-run/strict-results.json")
    rows = results["records"]
    require(len(rows) == 12 and {x["module"] for x in rows} == set(ROOTS) and
            results["audits"] == [AUDIT], "Strict result inventory differs")
    borrowed = parsed("common-strict-run/strict-inherited.json")
    require(borrowed["inputs_stable"] is True and set(borrowed["owned_roots"]) == set(ROOTS),
            "Inherited stability record failed")
    verified, outputs = [], {}
    for row in rows:
        module = row["module"]
        source_name = module.replace(".", "/") + ".lean"
        require(plan["source_sha256"][module] == source_bindings[source_name],
                "Plan source digest differs")
        status = row["status"]
        require(status in ("passed", "failed", "blocked-by-failed-owned-import"),
                "Unknown strict status")
        observed = {"module": module, "status": status}
        if status != "blocked-by-failed-owned-import":
            require(row["source_sha256"] == source_bindings[source_name] and
                    row["compiler_sha256"] == COMPILER, "Receipt identity differs")
            require("-DwarningAsError=true" in row["command"] and
                    "-DwarningAsError=true" in row["compiler_command"],
                    "Strict command weakened")
            log_name = "common-strict-run/logs/" + module + ".log"
            require(members[log_name]["sha256"] == row["log_sha256"], "Compiler log differs")
            observed.update(exit_code=row["exit_code"], inputs_stable=row["inputs_stable"],
                            log_sha256=row["log_sha256"], elapsed_seconds=row["elapsed_seconds"])
            expected_outputs = row["outputs_sha256"]
            for name, checksum in expected_outputs.items():
                safe_name(name)
                require(name.startswith("strict/" + module.replace(".", "/") + "."),
                        "Unexpected owned output path")
                key = "common-strict-run/" + name
                require(key in members and members[key]["sha256"] == checksum,
                        "Owned output digest differs")
                outputs[key] = checksum
            if status == "passed":
                require(row["exit_code"] == 0 and row["inputs_stable"] is True,
                        "Passed receipt has invalid status")
                require(set(expected_outputs) == {
                    "strict/" + module.replace(".", "/") + suffix for suffix in SUFFIXES},
                    "Passed root lacks exact six-part output family")
            observed["verified_output_parts"] = len(expected_outputs)
        verified.append(observed)
    require({p for p in members if p.startswith("common-strict-run/strict/")} == set(outputs),
            "Unrecorded owned compiler output")
    return {"schema": "jain-0d075-offline-recovered-run6/v1",
            "status": "provider-and-original-records-authenticated",
            "source_commit": pin["proof"], "helper_commit": pin["helper"],
            "artifact_id": pin["artifact"], "run_id": pin["run"],
            "provider_zip_sha256": pin["zip_sha256"], "provider_zip_bytes": pin["bytes"],
            "inner_tar_sha256": archive["inner_tar_sha256"],
            "raw_tar_sha256": archive["raw_tar_sha256"],
            "regular_members_rehashed": archive["regular_members"],
            "result_counts": dict(Counter(x["status"] for x in rows)),
            "source_bindings": source_bindings, "executed_validator_sha256": sha256(validator),
            "records": verified,
            "verified_output_parts": len(outputs),
            "audit_executed": next(x for x in rows if x["module"] == AUDIT)["status"]
                              != "blocked-by-failed-owned-import",
            "acceptance": "Exact transport/source/record checks only. Independent inherited-input,"
                          " declaration, and axiom-audit review remain separate."}

def verify_tree_delta(api, before, after, changes):
    seen = set()
    def walk(old_sha, new_sha, prefix):
        old = {} if old_sha is None else api.tree(old_sha)
        new = api.tree(new_sha)
        for name in sorted(set(old) | set(new)):
            path = prefix + name
            a, b = old.get(name), new.get(name)
            if path in changes:
                require(b is not None and b["type"] == "blob" and b["mode"] == "100644" and
                        b["sha"] == changes[path], "Staged file missing from resulting tree")
                seen.add(path)
                continue
            if a is not None and b is not None and all(a[k] == b[k] for k in ("type", "mode", "sha")):
                continue
            require(b is not None and b["type"] == "tree" and
                    (a is None or a["type"] == "tree") and
                    any(x.startswith(path + "/") for x in changes),
                    "Resulting tree changes an unowned path")
            walk(None if a is None else a["sha"], b["sha"], path + "/")
    walk(before, after, "")
    require(seen == set(changes), "Resulting tree omits a staged path")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-commit", required=True)
    parser.add_argument("--base-tree", required=True)
    parser.add_argument("--publish", action="store_true")
    args = parser.parse_args()
    require(HEX40.fullmatch(args.base_commit) and HEX40.fullmatch(args.base_tree),
            "Explicit nonempty parent commit and tree are required")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "Repository context differs")
    run, attempt = os.environ.get("GITHUB_RUN_ID", ""), os.environ.get("GITHUB_RUN_ATTEMPT", "")
    require(run.isdigit() and attempt.isdigit(), "Hosted execution identity missing")
    branch = "codex/moving-evidence-0d075-" + run + "-" + attempt
    ref = "refs/heads/" + branch
    api = Github(os.environ.pop("GH_TOKEN", ""))
    require(api.commit(args.base_commit)["tree"]["sha"] == args.base_tree,
            "Explicit parent tree differs from commit")
    require(api.call("/git/ref/heads/" + branch, missing_ok=True) is None,
            "Unique evidence branch already exists")
    require(api.entry(args.base_commit, R6DIR.rstrip("/")) is None,
            "Run-six export already exists in parent")
    manifest_raw, index_raw = api.blob(MANIFEST_BLOB), api.blob(INDEX_BLOB)
    require(sha256(manifest_raw) == MANIFEST_SHA256 and sha256(index_raw) == INDEX_SHA256,
            "Frozen publication metadata differs")
    manifest, index = json.loads(manifest_raw), json.loads(index_raw)
    require(manifest["schema"] == "jain-0d075-exact-provider-zip-chunks/v1" and
            manifest["run_id"] == PINS["r4"]["run"] and len(manifest["parts"]) == 63 and
            manifest["proof_source_commit"] == PINS["r4"]["proof"] and
            manifest["helper_commit"] == PINS["r4"]["helper"] and
            manifest["inner_tar_sha256"] == PINS["r4"]["tar_sha256"] and
            manifest["provider"]["digest"] == "sha256:" + PINS["r4"]["zip_sha256"] and
            manifest["provider"]["size_in_bytes"] == PINS["r4"]["bytes"],
            "Frozen manifest pin differs")
    require(index["schema"] == "jain-0d075-provider-publication-files/v1" and
            len(index["files"]) == 75, "Frozen sidecar inventory differs")
    sidecars = {}
    for name, expected in index["files"].items():
        require(safe_name(name).name == name, "Publication entry is not a basename")
        if name.startswith("evidence.zip.part-"):
            continue
        data = api.blob(expected["git_blob_sha1"])
        require(blob_ids(data) == expected, "Frozen sidecar bytes differ")
        api.scan(data)
        old = api.entry(args.base_commit, R4DIR + name)
        require(old is None or old["sha"] == expected["git_blob_sha1"] or name == "README.md",
                "Existing sidecar differs from frozen inventory")
        sidecars[name] = data
    require(len(sidecars) == 12 and sidecars["manifest.json"] == manifest_raw and
            blob_ids(sidecars["assemble-provider-zip.py"])["git_blob_sha1"] == ASSEMBLER_BLOB,
            "Frozen sidecars incomplete")
    with tempfile.TemporaryDirectory(prefix="jain-evidence-0d075-") as temp:
        work = Path(temp)
        staged, report = {}, {"base_commit": args.base_commit, "base_tree": args.base_tree,
                              "branch": branch, "publisher_run_id": run, "publisher_attempt": attempt,
                              "complete": False, "acceptance": "Transport only; no theorem acceptance."}
        def stage(name, data):
            safe_name(name)
            require(name.startswith(R4DIR) or name.startswith(R6DIR), "Staging outside evidence scope")
            require(name not in staged, "Duplicate staged publication path")
            api.scan(data)
            path = work / "staged" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as output:
                output.write(data)
            staged[name] = {"path": path, **blob_ids(data)}
        archives, inspected, providers = {}, {}, {}
        for label in ("r4", "r6"):
            print("Authenticating provider archive " + label, flush=True)
            pin = PINS[label]
            archive = work / (label + ".zip")
            providers[label] = api.download(pin, archive)
            archives[label] = archive
            inspected[label] = inspect_archive(api, pin, archive, work / label, export=(label == "r6"))
        verification = verify_run6(api, inspected["r6"])
        complete_job_log = api.blob("12717ba9052960ddb98ad3304336dd229651ad48")
        require(len(complete_job_log) == 112793 and sha256(complete_job_log) ==
                "0d2665e6838872dae26006212d554fc3705777ab3e671761ee385d4cf47e7590",
                "Original run-six complete job log differs")
        report["run6_result_counts"] = verification["result_counts"]
        # All provider/member/source/receipt checks above precede any Git write.
        with archives["r4"].open("rb") as source:
            for number, expected in enumerate(manifest["parts"]):
                require(expected["index"] == number and expected["name"] ==
                        "evidence.zip.part-" + str(number).zfill(3), "Part ordering differs")
                data = source.read(expected["bytes"])
                require(blob_ids(data) == {k: expected[k] for k in
                        ("bytes", "sha256", "git_blob_sha1", "git_blob_sha256")},
                        "Raw provider part differs from frozen inventory")
                require(index["files"][expected["name"]] == blob_ids(data),
                        "Part differs from frozen publication index")
                old = api.entry(args.base_commit, R4DIR + expected["name"])
                if number < 28:
                    require(old is not None and old["sha"] == expected["git_blob_sha1"] and
                            api.blob(old["sha"]) == data,
                            "Committed prefix does not match raw provider bytes")
                elif old is not None:
                    require(old["sha"] == expected["git_blob_sha1"] and api.blob(old["sha"]) == data,
                            "Existing later part differs")
                stage(R4DIR + expected["name"], data)
            require(not source.read(1), "Frozen part manifest leaves trailing ZIP bytes")
        for name, data in sidecars.items():
            stage(R4DIR + name, data)
        stage(R4DIR + "publication-files.json", index_raw)
        for name in ("README.md", "transfer-state.json"):
            old = api.entry(args.base_commit, R4DIR + name)
            if old is not None:
                stage(R4DIR + "publication-history/" + args.base_commit + "-" + name, api.blob(old["sha"]))
        parts6 = []
        with archives["r6"].open("rb") as source:
            for number in range((PINS["r6"]["bytes"] + CHUNK - 1) // CHUNK):
                data = source.read(CHUNK)
                name = "evidence.zip.part-" + str(number).zfill(3)
                parts6.append({"index": number, "name": name, **blob_ids(data)})
                stage(R6DIR + name, data)
            require(not source.read(1), "Run-six chunk reader left trailing bytes")
        manifest6 = {"schema": "jain-0d075-exact-provider-zip-chunks/v1",
            "run_id": PINS["r6"]["run"], "provider": providers["r6"],
            "proof_source_commit": PINS["r6"]["proof"], "helper_commit": PINS["r6"]["helper"],
            "inner_tar_sha256": inspected["r6"]["inner_tar_sha256"], "parts": parts6,
            "regular_members": inspected["r6"]["regular_members"],
            "result_counts": verification["result_counts"],
            "audit_executed": verification["audit_executed"],
            "acceptance": "Exact transport only; independent compiler/audit review remains separate."}
        stage(R6DIR + "manifest.json", canonical(manifest6))
        stage(R6DIR + "assemble-provider-zip.py", sidecars["assemble-provider-zip.py"])
        stage(R6DIR + "verification.json", canonical(verification))
        stage(R6DIR + "provider-metadata.json", canonical(providers["r6"]))
        stage(R6DIR + "provider-complete-job.log", complete_job_log)
        stage(R6DIR + "job-log-receipt.json", canonical({
            "run_id": 48427760795, "job_id": 148745868712,
            "source_git_blob": "12717ba9052960ddb98ad3304336dd229651ad48",
            **blob_ids(complete_job_log),
            "note": "Exact complete provider job log; no terminal newline normalization."}))
        stage(R6DIR + "archive-members.json", canonical({
            k: v for k, v in inspected["r6"].items() if k != "selected"}))
        for name, path in inspected["r6"]["selected"].items():
            stage(R6DIR + "extracted/" + name, path.read_bytes())
        stage(R6DIR + "README.md", (
            "# Exact hosted evidence for run 48427760795\n\n"
            "This directory preserves the original provider ZIP byte for byte in 65 chunks. "
            "Use the supplied assembler and manifest to authenticate reconstruction. "
            "The extracted directory contains unchanged original source, plan, receipt, and log bytes. "
            "archive-members.json binds every original TAR member, including those only retained in the ZIP.\n\n"
            "verification.json records transport, immutable source binding, original log/output digest, "
            "and receipt consistency checks. The failed roots and blocked audit remain recorded. "
            "This publication does not establish the inherited-input, declaration-contract, or axiom-audit "
            "acceptance gates. It changes no Lean source or compiler checker.\n").encode())
        stage(R6DIR + "publisher-source.py", Path(__file__).read_bytes())
        report.update(complete=True, run4_parts=63, run4_frozen_sidecars=12,
                      run4_provider=providers["r4"], run6_provider=providers["r6"],
                      run4_inner_tar_sha256=inspected["r4"]["inner_tar_sha256"],
                      run6_inner_tar_sha256=inspected["r6"]["inner_tar_sha256"],
                      run4_publication_index_sha256=INDEX_SHA256)
        stage(R4DIR + "transfer-state.json", canonical(report))
        stage(R6DIR + "transfer-state.json", canonical(report))
        inventory = {name: {k: v for k, v in row.items() if k != "path"}
                     for name, row in sorted(staged.items())}
        stage(R6DIR + "publication-files.json", canonical({
            "schema": "jain-0d075-two-run-transport-files/v1", "files": inventory,
            "note": "This inventory omits itself. All identities describe exact bytes."}))
        if not args.publish:
            print(json.dumps({"status": "verified-without-Git-mutations",
                              "staged_files": len(staged), "run6": verification["result_counts"]}))
            return
        changes = {}
        for number, (name, row) in enumerate(sorted(staged.items()), 1):
            data = row["path"].read_bytes()
            require(blob_ids(data) == {k: row[k] for k in
                    ("bytes", "sha256", "git_blob_sha1", "git_blob_sha256")},
                    "Staged bytes changed before upload")
            sha, created = api.ensure_blob(data)
            changes[name] = sha
            print("Verified Git blob " + str(number) + "/" + str(len(staged)), flush=True)
        # A nonempty explicit base tree is mandatory. No from-scratch source tree exists here.
        tree = api.call("/git/trees", {"base_tree": args.base_tree, "tree": [
            {"path": name, "mode": "100644", "type": "blob", "sha": sha}
            for name, sha in sorted(changes.items())]})
        require(HEX40.fullmatch(tree.get("sha", "")), "Created tree identity missing")
        verify_tree_delta(api, args.base_tree, tree["sha"], changes)
        commit = api.call("/git/commits", {
            "message": "Preserve exact hosted evidence for moving relative sections [skip ci]",
            "tree": tree["sha"], "parents": [args.base_commit]})
        require(HEX40.fullmatch(commit.get("sha", "")), "Created commit identity missing")
        check = api.commit(commit["sha"])
        require(check["tree"]["sha"] == tree["sha"] and
                [x["sha"] for x in check["parents"]] == [args.base_commit],
                "Created commit parent/tree differs")
        require(api.call("/git/ref/heads/" + branch, missing_ok=True) is None,
                "Evidence branch appeared before publication")
        created_ref = api.call("/git/refs", {"ref": ref, "sha": commit["sha"]})
        require(created_ref.get("ref") == ref and
                created_ref["object"]["sha"] == commit["sha"], "New ref creation differs")
        final_ref = api.call("/git/ref/heads/" + branch)
        require(final_ref["object"]["sha"] == commit["sha"], "Published ref readback differs")
        print(json.dumps({"status": "complete-exact-transport", "branch": branch,
                          "commit": commit["sha"], "tree": tree["sha"],
                          "source_parent": args.base_commit, "files": len(staged),
                          "new_blobs": api.created_blobs, "run6": verification["result_counts"],
                          "acceptance": "Transport only; independent proof gates remain separate."}))

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        # Do not print request objects, response bodies, tokens, or redirect locations.
        if isinstance(error, Rejected):
            print("Evidence publication rejected: " + str(error), file=sys.stderr)
        else:
            print("Evidence publication stopped with " + type(error).__name__, file=sys.stderr)
        raise SystemExit(1)
