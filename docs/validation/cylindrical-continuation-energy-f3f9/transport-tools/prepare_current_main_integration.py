#!/usr/bin/env python3
"""Prepare an immutable integration candidate; never update a ref or claim a Lean build.

The only executed repository program is the fixed normal blueprint builder and
the separately pinned, previously reviewed promoter. All API mutations are Git
objects. A human/root reviewer must inspect the emitted candidate before moving
any branch. The accepted Lean evidence remains the original a28 producer.
"""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath
import argparse
import base64
import copy
import gzip
import hashlib
import io
import json
import os
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REMOTE = "https://github.com/" + REPOSITORY + ".git"
API_ROOT = "https://api.github.com/repos/" + REPOSITORY
PROOF = "a28a9a0d9208e82a3b438a48ca3500458aa3a452"
PRIMARY = "318526ae6cd438cc9159c3bbe76db3f422e27290"
SOURCE_TREE = "c1136cb21419efbb9e531a750cd988880f7d2fcd"
SOURCE = "JainFirst/Unconditional/CylindricalContinuationEnergy/"
OWNER = "docs/validation/cylindrical-continuation-energy-f3f9/"
NEW = OWNER + "current-main-integration/"
ACTION = "cylindrical-continuation-energy"
KEY = "cylindricalContinuationEnergyF3f9"
RUN = OWNER + "run-48502473923/"
PROMOTER = OWNER + "promote_blueprint_reviewed_main.py"
PROMOTER_SHA = "546b54aa56b6d38dae047e3c90f61bf3cc179847e64b4bd5d9485b557a44cd42"
PATCH_PLAN = OWNER + "accepted-shared-rebase-patch-plan-main540.json"
PATCH_SHA = "26477da901e7c42d8b17b2c638d5f28da28444ed74868ad1cd23bfdc5281f984"
REFERENCE_BASELINE = OWNER + "transport-tools/accepted-math-references-main21.json"
REFERENCE_BASELINE_PIN = {"bytes":302512, "git_blob":"2b24606c7805d79d0d21eea62a5348aaf693d122",
                          "sha256":"32b2edad0d88fa049954362329788b9e8c8b9088ace2177fb59cedb7596d9b9d"}
BUILDER = "blueprint/build.py"
BUILDER_SHA = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
METADATA = ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
            "blueprint/evidence/complete-source-audit.json"]
GEOMETRY = ["blueprint/frozen.json", "blueprint/frozen.lock.json",
            "blueprint/frozen_layout.json", "blueprint/layout_areas.json"]
REFS = "blueprint/math-references.json"
SHARED = ["README.md", *METADATA, REFS, "blueprint/index.html", "blueprint/dependency_graph.svg"]
GENERATED = ["blueprint/index.html", "blueprint/dependency_graph.svg",
             "blueprint/archived.html", "blueprint/bundled.html"]
FIXED_INPUTS = ["blueprint/archived.json", "blueprint/atomic/manifest.json",
                "blueprint/atomic/before-milestones.json", "blueprint/atomic/catalogue.json",
                "blueprint/atomic/coverage.json", "blueprint/atomic/decisions.json",
                "blueprint/atomic/before-math-references.json", "blueprint/pruning/manifest.json",
                "blueprint/pruning/catalogue.json", "blueprint/pruning/before-milestones.json",
                "blueprint/pruning/decisions.json", "blueprint/pruning/catalogue-math-references.json"]
WORKFLOW = ".github/workflows/cylindrical-continuation-energy-f3f9.yml"
WORKFLOW_BLOB = "df9fba516ede0815619d6964a679a703d9891c64"
CONTRIBUTION = "ci/lean/contributions/cylindrical-continuation-energy-20261210-f3f9.json"
CONTRIBUTION_BLOB = "19a18bc60a85051838994da0ff884510265cd89e"
REVIEWED_NONDEPENDENCY_CHANGES = {
 "JainFirst/Pairwise/NativeRelativeContinuationSectionMovingAttachment.lean":
  ("ef80048bcd57012e9fc7eff55fb47b3eced98017", "ae95ac4149ed370a9b7e77589761ff67eb75a1ee"),
 "JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean":
  ("8cd59791d9e0cbe9bf058570efe23cba828a235b", "8cacd7bfdd2845d6564cc0552735e85ae3fd0f54"),
}
CLOSURE_PIN = {"bytes":480209, "git_blob":"07f11dbcefef883b0ad1ead9b78e97e9594ebe3a",
               "sha256":"4f0a409994222ffd9937648b8f3b8c461e721afde954f94239f1470c1bde5e4b",
               "uncompressed_bytes":2760535,
               "uncompressed_sha256":"e3dac707911bac4de78ae476152368192e503ba863e1f0b44adf15b1f5cbf08b"}
PINS = {
 OWNER + "actual-full-contract-acceptance-a28.json": "f8be2ec08b659369070a6cd13d9d60d094c4291248753263b2e300927fdb6b57",
 OWNER + "actual-exported-contract-review-a28.json": "ffc3fda5a2038a22d594912b0846bbe161b30d76a36b444388461db5738efe92",
 RUN + "verification-report.json": "e1bb5b5eb20cebf40264e1da1076af8bc08feda415e67decc7b59f195ebe1e7a",
 RUN + "audit-review/audit-review-index.json": "52760635ebb9836b8068df928e6644fc59d54d40825f9793972c716de623e918",
 RUN + "generated-definition-review.json": "28b1020aa64f55996921ef822488b4564b86b8c1bef116b17bbea4747431e50f",
 RUN + "original-authentication.json": "6685a7e0cc7d03b17659e35347b720669b710e57b1f92c1302d055f103eb1703",
}
PAPER = {
 "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex": {
  "bytes": 152087, "git_blob": "2525db4a4ac10a6e47f89027f1e264013f0d13ad",
  "sha256": "ce3c9f37c6a992f444f145feb05bf99528cd0f0411f355720f7cf1df90cfc8d1",
  "old_sha256": "63c5fdce4fa3d0c79533dab36b26072ad22fa229257c98acdb7dcdda53d7ab66"},
 "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf": {
  "bytes": 546632, "git_blob": "cbbae3fdc0b851e29231666f668630e57bdf51c8",
  "sha256": "dad11f7d1c6fc2a44b4ea1f03631f0363c06e3a5d6a71c4b468ca417086b3647",
  "old_sha256": "bf128505b1c860bb034d65a3a11ada7b6ab01a3467cea9053d56a99da4579a0f"},
}
REPORT_NAMES = {"input-preservation.json", "integration-pin.json", "promotion-receipt.json",
                "normal-open-build.json", "normal-open-build.log", "normal-promoted-build.json",
                "normal-promoted-build.log", "validation.json", "shared-output-manifest.json", "README.md"}
MAX_BLOB = 16 * 1024 * 1024
MAX_TREE_BYTES = 48 * 1024 * 1024
MAX_HYDRATED_BYTES = 768 * 1024 * 1024
MAX_FILES = 100000
SHA1 = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def decode(raw):
    def invalid(value):
        raise ValueError("Nonfinite JSON value")
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=invalid)


def serialized(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()


def ident(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def file_ident(path):
    return ident(path.read_bytes())


def safe_path(value):
    need(isinstance(value, str) and 0 < len(value) <= 1024, "Invalid repository path")
    need(not any(c in value for c in ("\0", "\\", "\n", "\r", ":")), "Unsafe repository path")
    p = PurePosixPath(value)
    need(not p.is_absolute() and p.as_posix() == value and
         all(x not in ("", ".", "..", ".git") for x in p.parts), "Noncanonical repository path")
    return value


def write(root, name, raw):
    path = root / safe_path(name)
    need(path.resolve().is_relative_to(root.resolve()), "Write outside private preparation")
    path.parent.mkdir(parents=True, exist_ok=True)
    need(not path.is_symlink(), "Refusing symlink output")
    path.write_bytes(raw)
    return file_ident(path)


def stamp():
    return datetime.now(timezone.utc).isoformat()


def clean_env():
    # The public Git read and pinned build programs receive no GitHub credential,
    # proxy, user Git config, Python module path, shell startup or hook configuration.
    result = {"PATH": "/usr/local/bin:/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
              "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null",
              "GIT_TERMINAL_PROMPT": "0", "GIT_ATTR_NOSYSTEM": "1", "PYTHONDONTWRITEBYTECODE": "1"}
    return result


def run(args, cwd, timeout=180, limit=MAX_TREE_BYTES, input_bytes=None):
    result = subprocess.run(args, cwd=cwd, env=clean_env(), stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=timeout, check=False, input=input_bytes)
    need(len(result.stdout) <= limit, "Command output exceeds bound")
    if result.returncode:
        # Commands contain only fixed public URLs and paths. Their environment has
        # no token; a short diagnostic cannot expose the API credential.
        raise RuntimeError("Command failed (" + str(result.returncode) + "): " +
                           " ".join(args[:4]) + "\n" + result.stdout[-12000:].decode(errors="replace"))
    return result.stdout


GIT = ["git", "-c", "http.followRedirects=false", "-c", "http.proxy=", "-c", "credential.helper=",
       "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false", "-c", "core.autocrlf=false",
       "-c", "core.attributesFile=/dev/null", "-c", "protocol.file.allow=never", "-c", "protocol.ext.allow=never"]


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class GitObjects:
    def __init__(self):
        self.token = os.environ.get("GITHUB_TOKEN", "")
        need(bool(self.token), "Missing GitHub credential")
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        self.requests = 0
        self.writes = Counter()
        self.posted_blobs = {}

    def request(self, method, suffix, value=None, bound=131072):
        permitted = ((method == "GET" and re.fullmatch(r"/git/(?:blobs|commits)/[0-9a-f]{40}", suffix)) or
                     (method == "GET" and re.fullmatch(r"/git/trees/[0-9a-f]{40}\?recursive=1", suffix)) or
                     (method == "POST" and suffix in ("/git/blobs", "/git/trees", "/git/commits")))
        need(permitted, "API endpoint is outside immutable Git-object scope")
        self.requests += 1
        need(self.requests <= 256, "Git API request bound exceeded")
        body = None if value is None else json.dumps(value, separators=(",", ":"), allow_nan=False).encode()
        need(body is None or len(body) <= 24 * 1024 * 1024, "Git API request exceeds byte bound")
        request = urllib.request.Request(API_ROOT + suffix, data=body, method=method, headers={
            "Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28", "Content-Type": "application/json",
            "User-Agent": "cylindrical-energy-current-main-preparer-f3f9"})
        try:
            with self.opener.open(request, timeout=60) as response:
                need(response.status == (201 if method == "POST" else 200), "Unexpected Git API status")
                raw = response.read(bound + 1)
        except urllib.error.HTTPError as error:
            raise RuntimeError("Git-object API HTTP " + str(error.code) + " at " + suffix) from None
        need(len(raw) <= bound, "Git API response exceeds bound")
        result = decode(raw)
        if method == "POST":
            self.writes[suffix] += 1
        return result

    def blob(self, sha, expected_sha256=None, expected_bytes=None):
        need(SHA1.fullmatch(sha), "Invalid blob pin")
        if expected_bytes is not None:
            need(type(expected_bytes) is int and 0 <= expected_bytes <= MAX_BLOB, "Invalid blob size pin")
        bound = 2 * (expected_bytes if expected_bytes is not None else MAX_BLOB) + 16384
        result = self.request("GET", "/git/blobs/" + sha, bound=bound)
        need(result.get("sha") == sha and result.get("encoding") == "base64", "Blob provider identity mismatch")
        raw = base64.b64decode("".join(result["content"].split()), validate=True)
        record = ident(raw)
        need(len(raw) <= MAX_BLOB and record["git_blob"] == sha and result.get("size") == len(raw), "Blob bytes mismatch")
        need(expected_bytes is None or len(raw) == expected_bytes, "Pinned blob size mismatch")
        need(expected_sha256 is None or record["sha256"] == expected_sha256, "Pinned blob SHA256 mismatch")
        return raw

    def put_blob(self, raw):
        need(len(raw) <= MAX_BLOB, "Output blob exceeds bound")
        record = ident(raw)
        sha = record["git_blob"]
        if sha not in self.posted_blobs:
            answer = self.request("POST", "/git/blobs", {"encoding": "base64", "content": base64.b64encode(raw).decode()})
            need(answer.get("sha") == sha, "Created blob identity mismatch")
            self.posted_blobs[sha] = record
        return sha

    def index(self, sha):
        need(SHA1.fullmatch(sha), "Invalid tree pin")
        answer = self.request("GET", "/git/trees/" + sha + "?recursive=1", bound=MAX_TREE_BYTES)
        need(answer.get("sha") == sha and answer.get("truncated") is False, "Incomplete Git tree")
        need(len(answer["tree"]) <= MAX_FILES, "Git tree entry bound exceeded")
        leaves, directories = {}, {}
        for row in answer["tree"]:
            path = safe_path(row["path"])
            need(path not in leaves and path not in directories and SHA1.fullmatch(row["sha"]), "Duplicate/invalid Git entry")
            record = (row["mode"], row["type"], row["sha"])
            if row["type"] == "tree":
                need(row["mode"] == "040000", "Invalid tree mode")
                directories[path] = row["sha"]
            else:
                need(record[:2] in (("100644", "blob"), ("100755", "blob"), ("120000", "blob"), ("160000", "commit")), "Unsupported Git leaf")
                leaves[path] = record
        calculated, subtrees = tree_hash(leaves)
        need(calculated == sha and subtrees == directories, "Recursive Git tree does not reconstruct its pin")
        return leaves

    def put_tree(self, base, entries):
        need(SHA1.fullmatch(base), "Invalid base tree")
        need(len(entries) <= 64, "Tree output allowlist too large")
        for row in entries:
            safe_path(row["path"])
            need(SHA1.fullmatch(row["sha"]) and (row["mode"], row["type"]) in
                 (("100644", "blob"), ("040000", "tree")), "Invalid tree overlay entry")
        result = self.request("POST", "/git/trees", {"base_tree": base, "tree": entries}, bound=262144)
        need(SHA1.fullmatch(result.get("sha", "")), "Created tree has no valid identity")
        return result["sha"]


def tree_hash(index):
    children = {}
    for path, entry in index.items():
        safe_path(path)
        parts = path.split("/")
        for i in range(len(parts)-1):
            parent = "/".join(parts[:i]); name = parts[i]
            children.setdefault(parent, {})[name] = None
        parent = "/".join(parts[:-1]); name = parts[-1]
        need(name not in children.setdefault(parent, {}), "Git path is both file and directory")
        children[parent][name] = entry
    trees = {}
    def visit(directory):
        rows = []
        for name, entry in children.get(directory, {}).items():
            full = directory + "/" + name if directory else name
            if entry is None:
                mode, sha = "40000", visit(full)
                trees[full] = sha
                sort_key = (name + "/").encode()
            else:
                mode, kind, sha = entry
                sort_key = name.encode()
            rows.append((sort_key, mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(sha)))
        payload = b"".join(row for _, row in sorted(rows))
        return hashlib.sha1(b"tree " + str(len(payload)).encode() + b"\0" + payload).hexdigest()
    return visit(""), trees


def git_index(repo, commit):
    raw = run(GIT + ["ls-tree", "-rz", "--full-tree", commit], repo)
    index = {}
    for row in raw.split(b"\0"):
        if not row:
            continue
        header, path = row.split(b"\t", 1)
        mode, kind, sha = header.decode("ascii").split(" ")
        name = safe_path(path.decode("utf-8"))
        need(name not in index and SHA1.fullmatch(sha), "Invalid full Git inventory")
        index[name] = (mode, kind, sha)
    need(0 < len(index) <= MAX_FILES, "Invalid full Git inventory size")
    root = run(GIT + ["rev-parse", commit + "^{tree}"], repo, limit=1024).decode().strip()
    need(tree_hash(index)[0] == root, "Local Git inventory does not reconstruct its root")
    return index, root


def compile_input(path):
    return (not path.startswith(SOURCE) and (path.endswith(".lean") or
            path in {"lean-toolchain", "lakefile.toml", "lake-manifest.json"} or path.startswith("tools/lean/")))


def fingerprint(index):
    raw = (json.dumps([[p, *index[p]] for p in sorted(index)], separators=(",", ":"), ensure_ascii=True) + "\n").encode()
    return hashlib.sha256(raw).hexdigest()


def verify_reviewed_dependency_exclusions(api, accepted, current):
    """Replay the pinned actual native-header closure, not a replacement Lean build.

    Independent review binds its actual accepted compiler, all original source
    blobs, and the immutable external-package no-project-import boundary checks.
    Only the two exact reviewed old/new tuples can use this evidence.
    """
    packed = api.blob(CLOSURE_PIN["git_blob"], CLOSURE_PIN["sha256"], CLOSURE_PIN["bytes"])
    with gzip.GzipFile(fileobj=io.BytesIO(packed)) as stream:
        raw = stream.read(CLOSURE_PIN["uncompressed_bytes"]+1)
    need(len(raw)==CLOSURE_PIN["uncompressed_bytes"] and
         hashlib.sha256(raw).hexdigest()==CLOSURE_PIN["uncompressed_sha256"], "Native closure evidence bytes changed")
    report = decode(raw)
    need(report["schema"]=="cylindrical-energy-accepted-native-source-dependency-closure/v1" and
         report["accepted_proof_source_commit"]==PROOF and report["complete"] is True and
         report["pending_project_sources"]==0 and report["visited_project_sources"]==2977 and
         report["changed_paths_reachable"]==[] and
         report["compiler_sha256"]=="db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
         "Native closure evidence is incomplete or belongs to another source")
    records = {row["path"]:row for row in report["records"]}
    roots = {p for p in accepted if p.startswith(SOURCE)}
    need(len(records)==len(report["records"])==2977 and set(report["roots"])==roots and len(roots)==8,
         "Native closure root/record inventory mismatch")
    need(not (set(records)&set(REVIEWED_NONDEPENDENCY_CHANGES)), "Reviewed exception is in the accepted dependency closure")
    for path,row in records.items():
        safe_path(path)
        need(accepted.get(path)==("100644","blob",row["git_blob"]), "Native closure record differs from accepted Git source")
        need(path.startswith(SOURCE) or current.get(path)==accepted[path], "A real accepted dependency changed")
        need(isinstance(row["project_imports"],list) and set(row["project_imports"])<=records.keys(), "Native closure has an unchecked project edge")
    reached, pending = set(), list(roots)
    while pending:
        path = pending.pop()
        if path in reached:
            continue
        reached.add(path); pending.extend(records[path]["project_imports"])
    need(reached==records.keys(), "Native closure contains unreachable or omitted records")
    return {"evidence":CLOSURE_PIN,"accepted_project_dependency_sources":len(records),
            "all_accepted_project_dependency_sources_preserved":True,
            "reviewed_changed_paths_outside_closure":sorted(REVIEWED_NONDEPENDENCY_CHANGES),
            "lean_elaboration_or_build_performed_by_this_job":False}


class Materializer:
    def __init__(self, repo, main, inventory, work):
        self.repo, self.main, self.inventory, self.work = repo, main, inventory, work
        self.records = {}
        self.bytes = 0
        self.excluded_archives = set()

    def hydrate(self, paths):
        chosen = sorted(set(paths) - set(self.records))
        if not chosen:
            return
        need(len(self.records) + len(chosen) <= MAX_FILES, "Hydration path bound exceeded")
        for path in chosen:
            safe_path(path)
            need(self.inventory.get(path, ())[:2] in (("100644", "blob"), ("100755", "blob")), "Required input is missing or not a regular blob: " + path)
        # Request only these pinned blob objects, in bounded stdin batches. This
        # avoids restore's repeated single-object promisor fetches. Empty refmap
        # and source-only OIDs give no destination refs; no token reaches Git.
        blob_ids = sorted({self.inventory[path][2] for path in chosen})
        need(all(SHA1.fullmatch(sha) for sha in blob_ids), "Invalid hydration blob ID")
        print("ENERGY_INPUT_HYDRATION_PREFETCH_JSON " + json.dumps({
            "main_commit": self.main, "paths": len(chosen), "unique_blobs": len(blob_ids),
            "batch_limit": 2048, "status": "starting"}, sort_keys=True), flush=True)
        for offset in range(0, len(blob_ids), 2048):
            requested = ("\n".join(blob_ids[offset:offset+2048]) + "\n").encode("ascii")
            run(GIT + ["-c", "fetch.negotiationAlgorithm=noop", "fetch", "--quiet",
                       "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance",
                       "--no-write-commit-graph", "--recurse-submodules=no", "--refmap=",
                       "--filter=blob:none", "--stdin", "origin"], self.repo,
                timeout=300, limit=1048576, input_bytes=requested)
        print("ENERGY_INPUT_HYDRATION_PREFETCH_JSON " + json.dumps({
            "main_commit": self.main, "paths": len(chosen), "unique_blobs": len(blob_ids),
            "status": "fetched"}, sort_keys=True), flush=True)
        pathspec = self.work / "hydrate-pathspec.nul"
        pathspec.write_bytes(b"".join((":(literal)" + p).encode() + b"\0" for p in chosen))
        run(GIT + ["restore", "--source=" + self.main, "--worktree", "--pathspec-from-file=" + str(pathspec), "--pathspec-file-nul"], self.repo, timeout=300, limit=1048576)
        for path in chosen:
            p = self.repo / path
            need(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(self.repo), "Unsafe hydrated input")
            size = p.stat().st_size
            need(size <= MAX_BLOB, f"Required input exceeds per-file bound: {path} ({size} bytes; limit {MAX_BLOB})")
            record = file_ident(p)
            need(record["git_blob"] == self.inventory[path][2], "Hydrated bytes differ from pinned main: " + path)
            self.records[path] = record
            self.bytes += record["bytes"]
            need(self.bytes <= MAX_HYDRATED_BYTES, "Hydration total byte bound exceeded")

    def references(self, name, value):
        found = set()
        def walk(x, depth=0):
            need(depth <= 80, "Metadata nesting bound exceeded")
            if isinstance(x, dict):
                for key, val in x.items():
                    walk(key, depth+1); walk(val, depth+1)
            elif isinstance(x, list):
                for val in x:
                    walk(val, depth+1)
            elif isinstance(x, str) and 0 < len(x) <= 1024 and not any(c in x for c in (":", "\\", "\0", "\n", "\r", "#", "?")):
                if x.startswith("/"):
                    return
                for base in ("", posixpath.dirname(name), "blueprint"):
                    candidate = posixpath.normpath(posixpath.join(base, x))
                    if candidate not in self.inventory:
                        continue
                    safe_path(candidate)
                    # Native caches and original archives are preserved in Git,
                    # never downloaded or executed by this metadata-only job.
                    if candidate.endswith((".zip", ".gz", ".xz", ".zst", ".tar", ".olean", ".ilean", ".o", ".so")):
                        self.excluded_archives.add(candidate)
                        continue
                    found.add(candidate)
        walk(value)
        return found

    def close_metadata(self, initial):
        pending, scanned = set(initial), set()
        metadata_inputs = {*METADATA, *GEOMETRY, *FIXED_INPUTS, REFS}
        for _ in range(12):
            self.hydrate(pending)
            pending = set()
            if METADATA[0] in self.records:
                data = decode((self.repo/METADATA[0]).read_bytes())
                audit_name = data.get("meta", {}).get("sourceAudit")
                if audit_name is not None:
                    need(isinstance(audit_name, str), "Invalid current source-audit path")
                    audit_path = safe_path(posixpath.normpath(posixpath.join("blueprint", audit_name)))
                    need(audit_path.startswith("blueprint/"), "Source-audit path escapes blueprint")
                    metadata_inputs.add(audit_path)
                    pending.add(audit_path)
            for path in sorted((set(self.records) & metadata_inputs) - scanned):
                scanned.add(path)
                # Recurse only through JSON that the pinned normal builder
                # interprets. Direct evidence references are authenticated leaves;
                # their historical manifests are not further builder inputs.
                pending.update(self.references(path, decode((self.repo/path).read_bytes())))
            pending -= set(self.records)
            if not pending:
                return
        raise ValueError("Metadata input closure exceeded twelve bounded rounds")


def load_seed(api, args, trusted):
    raw = api.blob(args.seed_blob, args.seed_sha256, args.seed_bytes)
    seed = decode(raw)
    need(seed.get("schema") == "energy-current-main-integration-seed/v1", "Wrong seed schema")
    need(seed.get("repository") == REPOSITORY and seed.get("proof_source_commit") == PROOF and
         seed.get("primary_parent_commit") == PRIMARY and seed.get("source_tree") == SOURCE_TREE,
         "Seed repository/source/parent mismatch")
    need(SHA1.fullmatch(seed.get("owner_tree", "")), "Invalid owner tree pin")
    files = seed.get("files")
    need(isinstance(files, list) and 12 <= len(files) <= 32, "Invalid seed file allowlist")
    entries = {}
    for row in files:
        need(set(row) == {"path", "bytes", "sha256", "git_blob"}, "Invalid seed descriptor fields")
        path = safe_path(row["path"])
        need(path not in entries and (path.startswith(OWNER) or path in PAPER), "Seed file outside trusted namespace")
        need(SHA256.fullmatch(row["sha256"]) and SHA1.fullmatch(row["git_blob"]), "Invalid seed byte pin")
        data = api.blob(row["git_blob"], row["sha256"], row["bytes"])
        need(write(trusted, path, data) == {k:row[k] for k in ("bytes", "sha256", "git_blob")}, "Seed materialization mismatch")
        entries[path] = row
    required = {*PINS, OWNER+"original-action.json", PROMOTER, PATCH_PLAN, REFERENCE_BASELINE,
                *PAPER, seed.get("input_paths_path", "")}
    need(required <= entries.keys(), "Seed omitted required pinned input")
    for path, sha in {**PINS, PROMOTER:PROMOTER_SHA, PATCH_PLAN:PATCH_SHA}.items():
        need(entries[path]["sha256"] == sha, "Reviewed code/evidence pin changed: " + path)
    for path, expected in PAPER.items():
        need(all(entries[path][k] == expected[k] for k in ("bytes", "sha256", "git_blob")), "Accepted paper bytes changed")
    need(all(entries[REFERENCE_BASELINE][k] == v for k,v in REFERENCE_BASELINE_PIN.items()), "Reviewed reference baseline changed")
    packed = (trusted/seed["input_paths_path"]).read_bytes()
    with gzip.GzipFile(fileobj=io.BytesIO(packed)) as stream:
        unpacked = stream.read(8*1024*1024+1)
    need(len(unpacked) <= 8*1024*1024, "Original input path manifest exceeds bound")
    manifest = decode(unpacked)
    rows = manifest.get("records", manifest.get("paths")) if isinstance(manifest, dict) else manifest
    need(isinstance(rows, list) and 0 < len(rows) <= MAX_FILES, "Invalid original input path list")
    paths = [safe_path(row["path"] if isinstance(row, dict) else row) for row in rows]
    need(len(paths) == len(set(paths)), "Duplicate original input path")
    return seed, entries, paths, ident(raw)


def json_change_keys(a, b):
    return sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k))


def apply_reference_patch(value, plan):
    result = copy.deepcopy(value)
    changes = plan["manuscript_reference_changes"]
    need(len(changes) == 20 and len({x["path"] for x in changes}) == 20, "Reference patch is not twenty distinct scalars")
    need(result["sources"]["manuscript"]["pages"] == 54, "Manuscript page count changed")
    for row in changes:
        parts = [v.replace("~1", "/").replace("~0", "~") for v in row["path"].split("/")[1:]]
        cursor = result
        for part in parts[:-1]:
            cursor = cursor[int(part)] if isinstance(cursor, list) else cursor[part]
        key = int(parts[-1]) if isinstance(cursor, list) else parts[-1]
        need(cursor[key] == row["old"] and not isinstance(cursor[key], (list, dict)), "Reference old value changed: " + row["path"])
        cursor[key] = row["new"]
    return result


def capture(tree, paths):
    return {p:(tree/p).read_bytes() for p in paths}


def normal_build(tree, label, reports):
    need(file_ident(tree/BUILDER)["sha256"] == BUILDER_SHA, "Builder code changed")
    before = stamp()
    log = run([sys.executable, "-I", BUILDER], tree, timeout=180, limit=1048576)
    after = stamp()
    need(file_ident(tree/BUILDER)["sha256"] == BUILDER_SHA, "Builder modified itself")
    name = "normal-" + label + "-build"
    reports[name + ".log"] = log
    record = {"schema":"cylindrical-energy-normal-build/v1", "main_commit":reports["main_commit"],
              "accepted_proof_source_commit":PROOF, "command":[sys.executable,"-I",BUILDER],
              "exit_code":0, "start_utc":before, "end_utc":after, "builder":file_ident(tree/BUILDER),
              "log":ident(log), "lean_executed":False}
    reports[name+".json"] = serialized(record)
    return record


def node_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return hashlib.sha256(json.dumps({k:v for k,v in node.items() if k not in generated},
                                    ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def check_metadata(before, tree, original, verification, acceptance, main, review_path):
    m0,c0,a0 = [decode(before[p]) for p in METADATA]
    m,c,a = [decode((tree/p).read_bytes()) for p in METADATA]
    need(json_change_keys(m0,m) == ["nodes"], "Unexpected milestones metadata change")
    need(json_change_keys(c0,c) == ["nodes","sourceEvidence"], "Unexpected catalogue sections changed")
    need(json_change_keys(a0,a) == sorted(["activeContracts","sourceSha256","reviewFiles","statusCounts",KEY]), "Unexpected source audit sections changed")
    nodes0, nodes = {n["id"]:n for n in m0["nodes"]}, {n["id"]:n for n in m["nodes"]}
    need(list(nodes0) == list(nodes) and len(nodes)==len(m["nodes"]), "Active nodes added/removed/reordered")
    for old,new in ((m0,m),(c0,c)):
        need([n["id"] for n in old["nodes"]] == [n["id"] for n in new["nodes"]], "Catalogue node ordering changed")
        need([x["id"] for x,y in zip(old["nodes"],new["nodes"]) if x!=y] == [ACTION], "Peer mathematical record changed")
    target = nodes[ACTION]
    need(nodes0[ACTION] == original and json_change_keys(original,target)==["evidence","files","status"], "Original target contract changed")
    need(target["status"] == "proved" and next(n for n in c["nodes"] if n["id"]==ACTION)==target, "Target status mismatch")
    need(all(nodes[x]["status"]=="proved" for x in original["needs"]), "Original prerequisites changed")
    need(set(c["sourceEvidence"])-set(c0["sourceEvidence"])=={KEY} and
         all(c["sourceEvidence"].get(k)==v for k,v in c0["sourceEvidence"].items()), "Peer source evidence changed")
    packet = c["sourceEvidence"][KEY]
    need(packet["scope"]==acceptance["mathematical_contract"] and packet["proofSourceCommit"]==PROOF and
         packet["integrationBaseCommit"]==main, "Acceptance scope/source mismatch")
    need(packet["requiredPublicDeclarations"] == sorted(verification["audit"]["required_public_full_types"]) and
         len(packet["requiredPublicDeclarations"])==17, "Public theorem audit mismatch")
    expected_sources = {SOURCE+n+".lean" for n in ("Core","Endpoints","PhysicalArea","PhysicalAreaRelative","PhysicalAreaSelected","Bounds","Paper","Audit")}
    records = packet["records"]
    need(len(records)==8 and {r["path"] for r in records}==expected_sources and
         target["files"]==original["files"]+[r["path"] for r in records], "Target source attachment changed")
    for row in records:
        path = row["path"]
        need(row["activeSupport"]==[ACTION] and row["sourceSha256"]==verification["source_control_sha256"][path]==
             file_ident(tree/path)["sha256"]==a["sourceSha256"][path], "Accepted owned source changed")
    need(set(a["activeContracts"])==set(a0["activeContracts"]) and
         json_change_keys(a0["activeContracts"],a["activeContracts"])==[ACTION], "Peer contract audit changed")
    need(a["activeContracts"][ACTION]["nodeSha256"]==node_digest(target), "Target audit digest mismatch")
    need(set(a["sourceSha256"])-set(a0["sourceSha256"])==expected_sources and
         all(a["sourceSha256"].get(k)==v for k,v in a0["sourceSha256"].items()), "Peer source fingerprints changed")
    reviews = {"../"+p:h for p,h in PINS.items()}
    reviews["../"+review_path] = file_ident(tree/review_path)["sha256"]
    need(all(a["reviewFiles"].get(k)==v for k,v in a0["reviewFiles"].items()) and
         {k:v for k,v in a["reviewFiles"].items() if k not in a0["reviewFiles"]}==reviews, "Review fingerprint delta mismatch")
    before_counts = dict(Counter(n["status"] for n in nodes0.values()))
    after_counts = dict(Counter(n["status"] for n in nodes.values()))
    expected = dict(before_counts); expected["proved"]+=1; expected["open"]-=1
    need(after_counts==expected==a["statusCounts"], "Status accounting mismatch")
    need(packet["statusCountsBefore"]==before_counts and packet["statusCountsAfter"]==after_counts, "Packet accounting mismatch")
    return nodes0,nodes,packet


def check_rendered(open_outputs, tree, nodes0, nodes, build_record):
    ns = "{http://www.w3.org/2000/svg}"
    xlink = "{http://www.w3.org/1999/xlink}title"
    svg0 = open_outputs["blueprint/dependency_graph.svg"].decode()
    svg = (tree/"blueprint/dependency_graph.svg").read_text()
    x0,x = ET.fromstring(svg0), ET.fromstring(svg)
    groups0 = {g.get("id"):g for g in x0.iter(ns+"g") if g.get("id")}
    groups = {g.get("id"):g for g in x.iter(ns+"g") if g.get("id")}
    need(list(groups0)==list(groups), "Rendered SVG groups changed")
    def ready(node, index):
        return node["status"]=="open" and all(index[k]["status"]=="proved" for k in node["needs"])
    allowed = {ACTION}|{key for key in nodes if ready(nodes0[key],nodes0)!=ready(nodes[key],nodes)}
    normal = copy.deepcopy(x)
    normal_groups = {g.get("id"):g for g in normal.iter(ns+"g") if g.get("class")=="node"}
    need(set(normal_groups)=={"node-"+k for k in nodes}, "Rendered node inventory changed")
    for key in allowed:
        old,new = groups0["node-"+key], normal_groups["node-"+key]
        is_ready = ready(nodes[key], nodes)
        need(new.get("data-inputs-formalized")==str(is_ready).lower(), "Rendered readiness flag mismatch")
        new.set("data-inputs-formalized",old.get("data-inputs-formalized"))
        old_links,new_links = list(old.iter(ns+"a")),list(new.iter(ns+"a"))
        need(len(old_links)==len(new_links), "Rendered links changed")
        for l0,l in zip(old_links,new_links):
            label = "Formalized" if nodes[key]["status"]=="proved" else "Open"
            expected = nodes[key]["title"]+" — "+label+" · "+nodes[key]["paperLabel"]+(" · All inputs Formalized" if is_ready else "")
            need(l.get(xlink)==expected, "Rendered status title mismatch")
            l.set(xlink,l0.get(xlink))
        for tag in ("ellipse","polygon","path"):
            old_shapes,new_shapes = list(old.iter(ns+tag)),list(new.iter(ns+tag))
            need(len(old_shapes)==len(new_shapes), "Rendered shape inventory changed")
            for s0,s in zip(old_shapes,new_shapes):
                fill = "#c8e9ae" if key==ACTION else "#ffffff"
                stroke = "#263341" if is_ready else "#60953b" if key==ACTION else "#777777"
                width = "3" if is_ready else "2" if key=="target" else "1"
                need((s.get("fill"),s.get("stroke"),s.get("stroke-width"))==(fill,stroke,width), "Rendered status style mismatch")
                for attr in ("fill","stroke","stroke-width"):
                    s.set(attr,s0.get(attr))
    need(ET.tostring(normal)==ET.tostring(x0), "Unexpected SVG geometry/arrow/peer change")
    need(sum(g.get("class")=="node" for g in groups.values())==len(nodes), "SVG node count mismatch")
    edges = sum(len(n["needs"]) for n in nodes.values())
    need(sum(g.get("class")=="edge" for g in groups.values())==edges, "SVG edge count mismatch")
    def html_parts(raw, standalone):
        text = raw.decode(); matches = list(re.finditer(r"const data\s*=\s*",text))
        need(len(matches)==1, "HTML data marker mismatch")
        start = matches[0].end(); data,end = json.JSONDecoder().raw_decode(text[start:])
        matches = re.findall(r"<svg\b[\s\S]*?</svg>",text)
        need(len(matches)==1 and matches[0]==re.search(r"<svg\b[\s\S]*?</svg>",standalone).group(), "Inline SVG differs from reviewed standalone SVG")
        shell = re.sub(r"<svg\b[\s\S]*?</svg>","<svg-reviewed/>",text[:start])+"<data-reviewed/>"+text[start+end:]
        return data,shell
    d0,shell0 = html_parts(open_outputs["blueprint/index.html"],svg0)
    d,shell = html_parts((tree/"blueprint/index.html").read_bytes(),svg)
    need(json_change_keys(d0,d)==["meta","nodes"] and json_change_keys(d0["meta"],d["meta"])==["generated","source_digest"], "Unexpected generated HTML data change")
    need(d["meta"]["source_digest"]==file_ident(tree/METADATA[0])["sha256"], "HTML source fingerprint mismatch")
    need(build_record["start_utc"] <= d["meta"]["generated"] <= build_record["end_utc"], "HTML timestamp is outside executed build")
    need([n["id"] for n in d0["nodes"]]==[n["id"] for n in d["nodes"]], "HTML node ordering changed")
    for old,new in zip(d0["nodes"],d["nodes"]):
        need(old==new or (old["id"]==ACTION and json_change_keys(old,new)==["evidence","files","sources","status"]), "HTML peer node changed")
    def legend(index):
        counts = Counter(n["status"] for n in index.values())
        labels = (("proved","Formalized"),("partial","Partial"),("open","Open"),("conditional","Conditional"))
        result = "\n".join('    <span><i class="key '+status+'"></i>'+label+' ('+str(counts[status])+')</span>' for status,label in labels if counts[status])
        count = sum(ready(n,index) for n in index.values())
        if count:
            result += '\n    <span><i class="key inputs-formalized"></i>Open with formalized inputs ('+str(count)+')</span>'
        return result
    old_legend,new_legend = legend(nodes0),legend(nodes)
    need(shell0.count(old_legend)==1 and shell0.replace(old_legend,new_legend,1)==shell, "HTML shell changed beyond computed legend counts")
    for path in ("blueprint/archived.html","blueprint/bundled.html"):
        need((tree/path).read_bytes()==open_outputs[path], "Archive output changed during target promotion")
    return {"nodes":len(nodes),"edges":edges,"status_node":ACTION,
            "derived_readiness_changes":sorted(allowed-{ACTION}),"all_other_svg_geometry_and_html_preserved":True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed-blob", required=True)
    parser.add_argument("--seed-sha256", required=True)
    parser.add_argument("--seed-bytes", type=int, required=True)
    args = parser.parse_args()
    need(SHA1.fullmatch(args.seed_blob) and SHA256.fullmatch(args.seed_sha256) and 0<args.seed_bytes<=262144, "Invalid immutable seed pins")
    need(os.environ.get("GITHUB_REPOSITORY")==REPOSITORY and os.environ.get("GITHUB_EVENT_NAME")=="push" and
         os.environ.get("GITHUB_REF")=="refs/heads/astra/energy-current-main-prepare-f3f9" and
         os.environ.get("GITHUB_RUN_ATTEMPT")=="1", "Unexpected workflow activation context")
    api = GitObjects()
    with tempfile.TemporaryDirectory(prefix="energy-current-main-", dir="/tmp") as temporary:
        work = Path(temporary); tree = work/"main"; trusted = work/"trusted"; trusted.mkdir()
        need(shutil.disk_usage(work).free >= 3*1024**3, "Insufficient hosted disk for bounded source preparation")
        # This is the sole observation of the moving main branch. Every later read
        # is pinned to the commit obtained by this fresh, public, filtered clone.
        clone_start = stamp()
        clone_log = run(GIT+["clone","--filter=blob:none","--depth=1","--no-checkout","--single-branch","--branch","main",REMOTE,str(tree)],work,timeout=300,limit=1048576)
        main_sha = run(GIT+["rev-parse","HEAD"],tree,limit=1024).decode().strip()
        need(SHA1.fullmatch(main_sha), "Clone did not yield a pinned main commit")
        current,current_root = git_index(tree,main_sha)
        run(GIT+["fetch","--depth=1","--filter=blob:none","--no-tags","origin",PROOF],tree,timeout=300,limit=1048576)
        accepted,accepted_root = git_index(tree,PROOF)
        preserved = {p:v for p,v in accepted.items() if compile_input(p)}
        changed_inputs = [{"path":p,"accepted":list(v),"current":list(current[p]) if p in current else None}
                          for p,v in sorted(preserved.items()) if current.get(p)!=v]
        print("ENERGY_CURRENT_MAIN_INPUT_SNAPSHOT_JSON "+json.dumps({"main_commit":main_sha,
              "main_tree":current_root,"accepted_proof_source_commit":PROOF,"accepted_tree":accepted_root,
              "old_compile_input_paths_checked":len(preserved),"changed_old_inputs":changed_inputs},
              separators=(",",":")),flush=True)
        need(bool(preserved), "Accepted compiler-input inventory is empty")
        for row in changed_inputs:
            pair = REVIEWED_NONDEPENDENCY_CHANGES.get(row["path"])
            need(pair is not None and row["accepted"]==["100644","blob",pair[0]] and
                 row["current"]==["100644","blob",pair[1]],
                 "An unreviewed pre-existing compiler input changed or disappeared: "+row["path"])
        closure_review = verify_reviewed_dependency_exclusions(api,accepted,current) if changed_inputs else None
        owned = {p[len(SOURCE):]:v for p,v in accepted.items() if p.startswith(SOURCE)}
        need(tree_hash(owned)[0]==SOURCE_TREE and len(owned)==8, "Accepted owned source tree changed")
        current_owned = {p[len(SOURCE):]:v for p,v in current.items() if p.startswith(SOURCE)}
        need(SOURCE.rstrip("/") not in current and
             all(name in owned and owned[name]==entry for name,entry in current_owned.items()),
             "Current owned source subtree contains an extra or conflicting path")
        for path,blob in ((WORKFLOW,WORKFLOW_BLOB),(CONTRIBUTION,CONTRIBUTION_BLOB)):
            need(path not in current or current[path]==("100644","blob",blob), "Owned controller path conflicts")
        seed,seed_files,old_paths,seed_identity = load_seed(api,args,trusted)
        owner_index = api.index(seed["owner_tree"])
        need(owner_index.get("run-48502473923/original.zip") ==
             ("100644","blob","a88a46459d22e4d4b5021373b2c88712dc050ca9"),
             "Pinned owner tree omitted or changed the authenticated original evidence ZIP")
        existing_owner = {p[len(OWNER):]:v for p,v in current.items() if p.startswith(OWNER)}
        need(not existing_owner or existing_owner==owner_index, "Current owner namespace contains unreviewed changes")
        for path,row in seed_files.items():
            if path.startswith(OWNER):
                need(owner_index.get(path[len(OWNER):])==("100644","blob",row["git_blob"]), "Trusted input is not in pinned owner tree")
        need(not any(p.startswith("current-main-integration/") for p in owner_index), "Seed already contains current-main integration outputs")
        verification = decode((trusted/(RUN+"verification-report.json")).read_bytes())
        acceptance = decode((trusted/(OWNER+"actual-full-contract-acceptance-a28.json")).read_bytes())
        need(verification["source_commit"]==acceptance["source_commit"]==PROOF and
             acceptance["status"]=="accepted-for-the-original-cylindrical-continuation-energy-action", "Original proof acceptance mismatch")
        for name,entry in owned.items():
            path = SOURCE+name
            need(entry[:2]==("100644","blob"), "Owned source is not a regular source blob")
            data = api.blob(entry[2],verification["source_control_sha256"][path])
            write(trusted,path,data)
        plan = decode((trusted/PATCH_PLAN).read_bytes())
        material = Materializer(tree,main_sha,current,work)
        initial = {p for p in old_paths if p in current and not p.startswith(OWNER)}
        initial.update(p for p in current if p.endswith(".lean") and (p.startswith("JainFirst/") or "/" not in p))
        initial.update(["README.md",BUILDER,*METADATA,*GEOMETRY,*FIXED_INPUTS,REFS,
                        "blueprint/template.html","blueprint/archive_template.html",*PAPER])
        # Generated upstream outputs are not inputs: create Open and promoted
        # outputs with the pinned builder, preserving their published identities.
        initial -= set(GENERATED)
        material.close_metadata(initial)
        need(file_ident(tree/BUILDER)["sha256"]==BUILDER_SHA, "Current normal builder differs from reviewed code")
        original = decode((trusted/(OWNER+"original-action.json")).read_bytes())["action"]
        baseline_metadata = capture(tree,METADATA)
        milestones = decode(baseline_metadata[METADATA[0]])
        nodes0 = {n["id"]:n for n in milestones["nodes"]}
        counts0 = dict(Counter(n["status"] for n in nodes0.values()))
        need(len(nodes0)==len(milestones["nodes"]) and set(counts0)=={"proved","open","conditional"}, "Unexpected current action inventory")
        need(nodes0.get(ACTION)==original and original["status"]=="open" and len(original["needs"])==5 and
             all(nodes0.get(p,{}).get("status")=="proved" for p in original["needs"]), "Original target or five proved prerequisites changed")
        geometry = {p:file_ident(tree/p) for p in GEOMETRY}
        upstream_refs = decode((tree/REFS).read_bytes())
        for path,record in PAPER.items():
            need(file_ident(tree/path)["sha256"]==record["old_sha256"], "Current manuscript changed; fresh manuscript review is required")
        patched_refs = apply_reference_patch(upstream_refs,plan)
        reference_baseline = decode((trusted/REFERENCE_BASELINE).read_bytes())
        need(patched_refs["sources"]["manuscript"] == reference_baseline["sources"]["manuscript"], "Manuscript citation record changed beyond the reviewed patch")
        surviving_manuscript_references = []
        for key, reference in patched_refs["references"].items():
            if reference.get("source") == "manuscript":
                need(reference_baseline["references"].get(key) == reference,
                     "Surviving manuscript reading record needs fresh review: " + key)
                surviving_manuscript_references.append(key)
        for path in PAPER:
            write(tree,path,(trusted/path).read_bytes())
        write(tree,REFS,serialized(patched_refs))
        for path in {*PINS,OWNER+"original-action.json"}:
            write(tree,path,(trusted/path).read_bytes())
        for name in owned:
            write(tree,SOURCE+name,(trusted/(SOURCE+name)).read_bytes())
        review_path = NEW+"input-preservation.json"
        source_report = {
          "schema":"cylindrical-energy-current-main-input-preservation/v1",
          "status":"accepted-a28-dependencies-preserved-current-metadata-prepared",
          "integration_main_commit":main_sha,"accepted_proof_source_commit":PROOF,
          "integration_main_root":current_root,"accepted_proof_root":accepted_root,
          "clone_started_utc":clone_start,"clone_log":ident(clone_log),"seed":seed_identity,
          "complete_current_inventory_sha256":fingerprint(current),
          "complete_accepted_inventory_sha256":fingerprint(accepted),
          "old_compile_input_paths_checked":len(preserved),
          "byte_preserved_compile_inputs":len(preserved)-len(changed_inputs),
          "checked_compile_input_inventory_sha256":fingerprint(preserved),
          "reviewed_non_dependency_changes":changed_inputs,"accepted_dependency_closure_review":closure_review,
          "compile_input_policy":"Every old non-owned .lean file, root Lean/lake input and existing tools/lean file retains exact Git mode/type/blob except the two fixed independently reviewed old/new tuples outside the actual accepted dependency closure. Every actual dependency is unchanged. Additions are allowed; existing workflows are preserved but never executed.",
          "new_compile_input_paths":[p for p in sorted(current) if compile_input(p) and p not in accepted],
          "hydrated_inputs":len(material.records),"hydrated_bytes":material.bytes,
          "hydrated_input_inventory_sha256":hashlib.sha256(serialized(material.records)).hexdigest(),
          "unread_cache_or_archive_references_preserved_in_git":sorted(material.excluded_archives-material.records.keys()),
          "original_action":original,"status_counts":counts0,"active_nodes":len(nodes0),
          "active_edges":sum(len(n["needs"]) for n in nodes0.values()),
          "metadata":{p:ident(baseline_metadata[p]) for p in METADATA},"geometry":geometry,
          "builder":file_ident(tree/BUILDER),"manuscript_reference_patch":file_ident(trusted/PATCH_PLAN),
          "reviewed_manuscript_reference_baseline":file_ident(trusted/REFERENCE_BASELINE),
          "surviving_manuscript_reference_records_preserved":sorted(surviving_manuscript_references),
          "actual_lean_acceptance":{"source":PROOF,"run":48502473923,"attempt":1,"job":148999926128},
          "fresh_lean_compilation_performed":False,"native_cache_downloaded":False}
        write(trusted,review_path,serialized(source_report)); write(tree,review_path,serialized(source_report))
        pin = {"schema":"cylindrical-energy-reviewed-integration-pin/v1","main_commit":main_sha,"proof_source_commit":PROOF,
               "status_counts":counts0,"active_nodes":len(nodes0),"active_edges":source_report["active_edges"],
               "metadata_sha256":{p:ident(baseline_metadata[p])["sha256"] for p in METADATA},
               "geometry_sha256":{p:v["sha256"] for p,v in geometry.items()},"builder_sha256":BUILDER_SHA,
               "integration_review":{"path":review_path,"sha256":file_ident(trusted/review_path)["sha256"]}}
        pin_path = trusted/(NEW+"integration-pin.json"); write(trusted,NEW+"integration-pin.json",serialized(pin))
        reports = {"main_commit":main_sha,"input-preservation.json":serialized(source_report),"integration-pin.json":serialized(pin)}
        open_build = normal_build(tree,"open",reports)
        need(all((tree/p).read_bytes()==raw for p,raw in baseline_metadata.items()), "Open build changed mathematical metadata")
        open_outputs = capture(tree,GENERATED)
        for path in ("blueprint/archived.html","blueprint/bundled.html"):
            need(ident(open_outputs[path])["git_blob"] == current[path][2], "Normal Open build differs from current-main preserved archive: " + path)
        promotion_path = trusted/(NEW+"promotion-receipt.json")
        run([sys.executable,"-I",str(trusted/PROMOTER),"--source-repo",str(trusted),"--prepared-tree",str(tree),
             "--output",str(promotion_path),"--integration-pin",str(pin_path),
             "--integration-pin-sha256",file_ident(pin_path)["sha256"]],work,timeout=120,limit=1048576)
        reports["promotion-receipt.json"] = promotion_path.read_bytes()
        promoted_build = normal_build(tree,"promoted",reports)
        nodes_before,nodes_after,packet = check_metadata(baseline_metadata,tree,original,verification,acceptance,main_sha,review_path)
        rendered = check_rendered(open_outputs,tree,nodes_before,nodes_after,promoted_build)
        need(geometry=={p:file_ident(tree/p) for p in GEOMETRY}, "Frozen geometry changed")
        need(decode((tree/REFS).read_bytes())==patched_refs, "Unreviewed manuscript-reference change")
        for path,expected in PAPER.items():
            need(file_ident(tree/path)["sha256"]==expected["sha256"], "Accepted paper changed during builds")
        counts = dict(Counter(n["status"] for n in nodes_after.values()))
        original_readme = (tree/"README.md").read_text()
        rp = plan["readme"]; paragraph = rp["paragraph_exact"]; anchor = rp["accepted_following_paragraph_exact"]
        need(len(paragraph.encode())==913 and hashlib.sha256(paragraph.encode()).hexdigest()==rp["paragraph_sha256"], "Accepted README paragraph changed")
        need(original_readme.count(anchor)==1 and paragraph not in original_readme, "README insertion anchor conflicts")
        headline_prefix = f"The active blueprint has **{len(nodes0)} actions and {source_report['active_edges']} arrows: "
        headline_pattern = re.escape(headline_prefix)+r"([0-9]+) Formalized, ([0-9]+) Open and ([0-9]+) Conditional\*\*"
        headlines = list(re.finditer(headline_pattern,original_readme))
        need(len(headlines)==1, "Current README active count headline is missing or ambiguous")
        headline = headlines[0]
        observed_headline_counts = dict(zip(("proved","open","conditional"),map(int,headline.groups())))
        need(sum(observed_headline_counts.values())==len(nodes0), "Current README active counts do not sum to the exact current graph")
        old_head = headline.group()
        new_head = headline_prefix+f"{counts['proved']} Formalized, {counts['open']} Open and {counts['conditional']} Conditional**"
        new_readme = original_readme.replace(old_head,new_head,1).replace(anchor,paragraph+"\n\n"+anchor,1)
        write(tree,"README.md",new_readme.encode())
        shared_records = [{"path":p,**file_ident(tree/p)} for p in [*SHARED,*PAPER]]
        reports["validation.json"] = serialized({
          "schema":"cylindrical-energy-current-main-integration-validation/v1",
          "preparer":file_ident(Path(__file__)),
          "status":"pinned-normal-builds-and-current-peer-preservation-checks-passed",
          "integration_main_commit":main_sha,"accepted_proof_source_commit":PROOF,
          "status_counts_before":counts0,"status_counts_after":counts,"active_nodes":len(nodes0),
          "active_edges":source_report["active_edges"],"changed_actions":[ACTION],
          "all_peer_records_order_arrows_and_frozen_files_preserved":True,"rendered":rendered,
          "open_build":ident(reports["normal-open-build.json"]),"promoted_build":ident(reports["normal-promoted-build.json"]),
          "original_contract_review":packet["originalContractReview"],"actual_verification":packet["verification"],
          "manuscript_scalar_changes":20,"readme_scope":"One computed count headline and the exact accepted 913-byte paragraph; all other prose retained.",
          "readme_observed_active_headline":old_head,"readme_observed_active_counts":observed_headline_counts,
          "readme_current_metadata_counts":counts0,"readme_promoted_metadata_counts":counts,
          "readme_stale_status_counts_corrected":observed_headline_counts!=counts0,
          "readme_correction_scope":"Only the unique active headline for the exact current node/arrow counts; observed status counts must sum to that graph. Historical summaries and every other peer paragraph are preserved.",
          "fresh_whole_project_or_owned_lean_build_claimed":False,
          "remaining_boundary":"Only the original energy action is promoted. All other fixed-index, regularity, compactification, gluing and Jain theorem obligations retain their current scope."})
        reports["shared-output-manifest.json"] = serialized({"schema":"cylindrical-energy-current-main-shared-output/v1",
          "integration_main_commit":main_sha,"accepted_proof_source_commit":PROOF,"files":shared_records,
          "status_counts":counts,"active_nodes":len(nodes0),"active_edges":source_report["active_edges"]})
        reports["README.md"] = ("# Current-main integration candidate\n\nThis metadata integration starts from immutable main `"+main_sha+"`. "
          "It retains the accepted Lean proof at `"+PROOF+"` and producer run 48502473923; no Lean compilation or cache operation was performed here.\n\n"
          "The pinned normal Open and promoted blueprint builds passed. Only `"+ACTION+"` changes status; every other action, dependency and frozen geometry file is preserved. "
          "Counts change from "+str(counts0)+" to "+str(counts)+". See [validation.json](validation.json), "
          "[input-preservation.json](input-preservation.json), and [shared-output-manifest.json](shared-output-manifest.json).\n\n"
          "The prepared Git commit is unreferenced. Repository integration still requires independent review and a separate branch update by the coordinating agent.\n").encode()
        need(set(reports)-{"main_commit"}==REPORT_NAMES, "Owner output paths differ from the closed allowlist")
        owner_rows = []
        expected_owner = dict(owner_index)
        report_records = []
        # All semantic/build checks finish before the first remote mutation.
        for name in sorted(REPORT_NAMES):
            raw = reports[name]; sha = api.put_blob(raw)
            relative = "current-main-integration/"+name
            owner_rows.append({"path":relative,"mode":"100644","type":"blob","sha":sha})
            expected_owner[relative] = ("100644","blob",sha)
            report_records.append({"path":OWNER+relative,**ident(raw)})
        owner_tree = api.put_tree(seed["owner_tree"],owner_rows)
        need(owner_tree==tree_hash(expected_owner)[0], "Created owner tree differs from the complete expected tree")
        overlays = [{"path":OWNER.rstrip("/"),"mode":"040000","type":"tree","sha":owner_tree},
                    {"path":SOURCE.rstrip("/"),"mode":"040000","type":"tree","sha":SOURCE_TREE},
                    {"path":WORKFLOW,"mode":"100644","type":"blob","sha":WORKFLOW_BLOB},
                    {"path":CONTRIBUTION,"mode":"100644","type":"blob","sha":CONTRIBUTION_BLOB}]
        for row in shared_records:
            sha = row["git_blob"] if row["path"] in PAPER else api.put_blob((tree/row["path"]).read_bytes())
            overlays.append({"path":row["path"],"mode":"100644","type":"blob","sha":sha})
        need({r["path"] for r in overlays}=={OWNER.rstrip("/"),SOURCE.rstrip("/"),WORKFLOW,CONTRIBUTION,*SHARED,*PAPER}, "Root output allowlist changed")
        expected_root = {p:v for p,v in current.items() if not p.startswith(OWNER) and not p.startswith(SOURCE)}
        expected_root.update({OWNER+p:v for p,v in expected_owner.items()})
        expected_root.update({SOURCE+p:v for p,v in owned.items()})
        for row in overlays:
            if row["type"]=="blob":
                expected_root[row["path"]] = (row["mode"],row["type"],row["sha"])
        candidate_tree = api.put_tree(current_root,overlays)
        need(candidate_tree==tree_hash(expected_root)[0], "Created integration tree differs from complete peer-preserving overlay")
        need(api.index(candidate_tree)==expected_root, "Read-back candidate does not preserve the complete expected inventory")
        message = ("Integrate accepted cylindrical continuation energy on current main\n\n"
                   "Preserve all peer work from "+main_sha+". Reuse the independently accepted Lean proof at "+PROOF+" and original producer 48502473923. "
                   "Pinned normal blueprint builds and target-only metadata/rendering checks passed. No new Lean build is claimed. "
                   "This candidate was prepared without updating any ref.")
        commit = api.request("POST","/git/commits",{"message":message,"tree":candidate_tree,"parents":[PRIMARY,main_sha]})
        candidate = commit.get("sha","")
        need(SHA1.fullmatch(candidate), "Candidate commit has no identity")
        readback = api.request("GET","/git/commits/"+candidate)
        need(readback["tree"]["sha"]==candidate_tree and [p["sha"] for p in readback["parents"]]==[PRIMARY,main_sha] and
             readback["message"]==message, "Candidate commit read-back mismatch")
        output = {"schema":"cylindrical-energy-unreferenced-current-main-candidate/v1",
          "status":"prepared-for-independent-review-no-ref-updated","preparer":file_ident(Path(__file__)),
          "base_main_commit":main_sha,"base_main_tree":current_root,"accepted_proof_source_commit":PROOF,
          "primary_parent_commit":PRIMARY,"candidate_tree":candidate_tree,"candidate_commit":candidate,
          "parents":[PRIMARY,main_sha],"owner_tree":owner_tree,"seed":seed_identity,
          "workflow_context":{"run_id":os.environ.get("GITHUB_RUN_ID"),"run_attempt":1,
                              "workflow_source_commit":os.environ.get("GITHUB_SHA")},
          "before_counts":counts0,"after_counts":counts,"active_nodes":len(nodes0),"active_edges":source_report["active_edges"],
          "shared_outputs":shared_records,"owner_reports":report_records,
          "complete_candidate_inventory_sha256":fingerprint(expected_root),"git_object_writes":dict(api.writes),
          "executed_validations":["complete old compiler-input comparison with only the two pinned independently reviewed nondependency exceptions","immutable source/evidence/seed byte checks",
             "exact original target and five proved prerequisites","original manuscript and twenty scalar patch",
             "pinned normal Open build","unchanged pinned promoter","pinned normal promoted build",
             "complete peer metadata/order/arrow preservation","frozen geometry byte preservation",
             "independent HTML/SVG semantic and shell comparison","closed-path exact Git-tree reconstruction and remote read-back"],
          "fresh_lean_build":False,"native_cache_work":False,"refs_updated":False,"pull_requests_or_messages_sent":False}
        print("ENERGY_CURRENT_MAIN_CANDIDATE_JSON "+json.dumps(output,ensure_ascii=True,separators=(",",":")),flush=True)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print("ENERGY_CURRENT_MAIN_PREPARATION_FAILED "+type(error).__name__+": "+str(error),file=sys.stderr,flush=True)
        raise SystemExit(1)
