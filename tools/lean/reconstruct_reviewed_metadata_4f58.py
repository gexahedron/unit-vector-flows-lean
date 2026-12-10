#!/usr/bin/env python3
"""Reconstruct eight already accepted metadata files from immutable public inputs.

This is byte reconstruction, not a Lean build or new mathematical acceptance.
The updater and builder are used unchanged. Only the recorded HTML payload
timestamp is restored afterward, and every final byte identity must match the
independent accepted review before any output directory is created.
No token, GitHub mutation, remote ref update, cache or raw archive is used.
"""
from __future__ import annotations
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import sys

REPOSITORY = "https://github.com/gexahedron/unit-vector-flows-lean.git"
BASE = "82ac107abaf37ef4eb8740863f12d5bd90cf1bfd"
BASE_TREE = "0d031e44eb5f193c0ef93cced88c8c99f99a1ac6"
EVIDENCE = "1ed91b41400cd07a04413e5bd3bd5220a058a57e"
ANCHOR = "d1af58f24a2b94a18fef8be4e561bca948743879"
PROOF = "8aae6fe5829cafb925b5882268572ce5dbfa2054"
TARGET = "continuation-maps--breaking-local-fullness"
DOCS = "docs/validation/continuation-local-fullness-4f58/"
PENDING = "docs/validation/continuation-local-fullness-4f58/pending-metadata-82ac107a/"
SOURCE = "JainFirst/Unconditional/ContinuationLocalFullness/"
TIMESTAMP = "2026-12-10T08:41:58.691497+00:00"
MANIFEST_SHA = "0c078007f701a32892f711f26d3e36867cfa17bdc7c01d7830906946ad26a082"
BINDINGS_PATH = "docs/validation/continuation-local-fullness-4f58/accepted-bindings-82ac107a.json"
REVIEW_PATH = "docs/validation/continuation-local-fullness-4f58/final-generated-diff-review-82ac107a.json"
COMPARISON_PATH = "docs/validation/continuation-local-fullness-4f58/final-generated-comparison-82ac107a.json"
MANIFEST_PATH = "docs/validation/continuation-local-fullness-4f58/metadata-publication-manifest-82ac107a.json"
BINDINGS_SHA = "6faf00c336bf15937e7e9e4738ceecff6c7361d00b30c9a6b073582ec27c8b7a"
REVIEW_SHA = "a1cf6c4bfeb30542ff8d944e0848dbf23f9ac7149744730c4ab2c7135022379d"
COMPARISON_SHA = "102098a57632cd8f8e7652c49969346722f962ba881712039dcd594a911d1dff"
CANDIDATE_SHA = "1d480275829c03d0c2f1a584c52648fe26c423c8e22e0ac764f9e331915c9df7"
UPDATER_SHA = "cf1dfe44b1857f33c21993194b0e343912947a1a6542af5435c75ec38aff802d"
RECONSTRUCTION_SHA = "5fee0d9413690974b39aec331abd48015cb8ccd21e35cefa0ea0b52a9aca6ad1"
PATHS = (
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/manifest.json", "blueprint/evidence/complete-source-audit.json",
    "blueprint/README.md",
    "blueprint/atomic/history/continuation-local-fullness-4f58-before.json",
    "blueprint/index.html", "blueprint/dependency_graph.svg",
)
ROLE_FILES = {
    "verification": DOCS + "verification-82ac107a.json",
    "strictGate": DOCS + "strict-acceptance.json",
    "audit": DOCS + "actual-audit-acceptance.json",
    "contractReview": DOCS + "actual-contract-acceptance.json",
    "evidenceReview": DOCS + "independent-evidence-acceptance.json",
    "integrationReview": DOCS + "source-integration-82ac107a-current-main-review.json",
}
CONTROL_SHA = {
    "blueprint/build.py": "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3",
    "blueprint/organized_layout.py": "0e6eeb5f305690dd7b7e5d04ed07f2a87956640f68e150a553f57ab7b8054511",
    "blueprint/template.html": "771c80fc5c2443648dd0afc8bea52beb4382fd7053e11da7b3b5df28c1cdfb4e",
    "blueprint/archive_template.html": "d8ff416ca6e8f992fcf9b11c5e05dc32d6d66d12b57e2b474a364983b93a1a22",
    "blueprint/frozen.json": "8c1fa9c3339a583e6ddd80415e39b8e568ee368b4f6078da53f6625360a9c37a",
    "blueprint/frozen_layout.json": "2aa1827a192722c48c8968bbd057d8f24b9676cae537afe5aa805313d174fc9d",
    "blueprint/frozen.lock.json": "db7af124855bd1fc63d0a5b08859f70ed7cc18d6240821e4e589f5a70d2ed08c",
    "blueprint/layout_areas.json": "173c44516ee72bf0000b926305b6f5df811bff396eaa739a620a27c9b810febf"
}
PENDING_NAMES = {
    "accepted-bindings.template.json",
    "candidate.json",
    "continuation_local_fullness_metadata.py",
    "local-fullness-source-commit.json",
    "metadata-reconstruction.json",
    "preparation-receipt.json",
    "target.pending.json",
}
ENV = {
    "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
    "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
    "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_NO_REPLACE_OBJECTS": "1",
    "PYTHONDONTWRITEBYTECODE": "1",
}

def require(value, message):
    if not value:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob_id(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()

def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def loads(raw):
    return json.loads(raw, object_pairs_hook=unique_pairs)

def safe_name(name):
    require(isinstance(name, str) and name and not PurePosixPath(name).is_absolute(),
            "Repository path must be relative")
    require(all(p not in ("", ".", "..", ".git") for p in name.split("/")),
            "Unsafe repository path: " + name)
    return name

def require_final_pins():
    """A draft with any unset final review pin must not perform network I/O."""
    for value in (BASE, BASE_TREE, EVIDENCE, ANCHOR, PROOF):
        require(re.fullmatch("[0-9a-f]{40}", value) is not None,
                "Final immutable commit/tree pins are not ready")
    for value in (BINDINGS_SHA, REVIEW_SHA, COMPARISON_SHA, CANDIDATE_SHA,
                  UPDATER_SHA, RECONSTRUCTION_SHA, MANIFEST_SHA):
        require(re.fullmatch("[0-9a-f]{64}", value) is not None,
                "Final independently accepted input/output pins are not ready")
    require(re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{6})?\+00:00",
                         TIMESTAMP) is not None, "Final reviewed HTML timestamp is not ready")
    for path in (BINDINGS_PATH, REVIEW_PATH, COMPARISON_PATH, MANIFEST_PATH):
        safe_name(path)

def command(args, *, cwd=None, input_bytes=None):
    result = subprocess.run(args, cwd=cwd, input=input_bytes, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, env=ENV, timeout=900)
    if result.returncode:
        raise RuntimeError("Command failed: " + str(args[:4]) + "\n" +
                           result.stderr.decode("utf-8", errors="replace")[-6000:])
    return result.stdout

def git(repo, *args, input_bytes=None):
    return command(["git", "-C", str(repo), *args], input_bytes=input_bytes)

def tree(repo, commit):
    result = {}
    for row in git(repo, "ls-tree", "-r", "-z", commit).split(b"\0"):
        if row:
            header, name = row.split(b"\t", 1)
            mode, kind, oid = header.decode().split()
            path = safe_name(name.decode("utf-8"))
            require(path not in result, "Duplicate Git path")
            result[path] = (mode, kind, oid)
    return result

def fetch_missing(repo, object_ids):
    ids = sorted(set(object_ids))
    require(len(ids) <= 6000 and all(re.fullmatch("[0-9a-f]{40}", oid) for oid in ids),
            "Invalid or unbounded object inventory")
    request = "".join(oid + "\n" for oid in ids).encode()
    env = {**ENV, "GIT_NO_LAZY_FETCH": "1"}
    probe = subprocess.run(["git", "-C", str(repo), "-c", "protocol.allow=never",
                            "cat-file", "--batch-check"], input=request,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                           env=env, timeout=120, check=True)
    missing = [line.split()[0] for line in probe.stdout.decode().splitlines()
               if line.endswith(" missing")]
    if missing:
        git(repo, "-c", "fetch.negotiationAlgorithm=noop", "fetch", "--quiet",
            "--no-tags", "--no-write-fetch-head", "--filter=blob:none", "origin",
            "--stdin", input_bytes="".join(oid + "\n" for oid in missing).encode())

def small_files(repo, inventory, names):
    names = sorted(set(names))
    require(len(names) <= 40, "Unexpected control/source scope")
    for name in names:
        safe_name(name)
        require(name in inventory and inventory[name][0] in ("100644", "100755") and inventory[name][1] == "blob",
                "Missing regular immutable input: " + name)
    fetch_missing(repo, [inventory[name][2] for name in names])
    result = {}
    for name in names:
        oid = inventory[name][2]
        raw = git(repo, "-c", "protocol.allow=never", "cat-file", "blob", oid)
        require(len(raw) <= 2 * 1024 * 1024 and blob_id(raw) == oid,
                "Control/source bytes or identity outside bound: " + name)
        result[name] = raw
    return result

def sparse_pattern(name):
    for char in ("\\", "[", "]", "*", "?", "!"):
        name = name.replace(char, "\\" + char)
    return "/" + name

def materialize_base(repo, inventory, names):
    require(len(names) <= 6000, "Too many builder inputs")
    banned = (".zip", ".tar", ".tar.gz", ".tgz", ".bin", ".olean", ".ilean",
              ".so", ".o", ".a")
    for name in names:
        safe_name(name)
        require(name in inventory and inventory[name][0] in ("100644", "100755") and inventory[name][1] == "blob",
                "Missing regular baseline input: " + name)
        require(not name.endswith(banned), "Archive or compiled cache input excluded: " + name)
    (repo / ".git/info/sparse-checkout").write_text(
        "\n".join(sparse_pattern(name) for name in sorted(names)) + "\n",
        encoding="utf-8")
    git(repo, "read-tree", "-mu", BASE)
    records = {}
    total = 0
    for name in sorted(names):
        path = repo / name
        require(path.is_file() and not path.is_symlink(), "Missing materialized input")
        raw = path.read_bytes()
        total += len(raw)
        require(len(raw) <= 128 * 1024 * 1024 and total <= 2 * 1024**3,
                "Builder input byte bound exceeded")
        require(blob_id(raw) == inventory[name][2], "Materialized Git identity mismatch")
        records[name] = sha(raw)
    return records

def initial_names(inventory):
    return {name for name in inventory
            if (name.startswith("blueprint/") and name.count("/") == 1)
            or (name.startswith(("blueprint/atomic/", "blueprint/pruning/"))
                and name.count("/") == 2 and name.endswith(".json"))
            or name.startswith("blueprint/atomic/history/")
            or name in ("blueprint/evidence/complete-source-audit.json", "AGENTS.md")}

def required_names(repo, inventory, initial):
    names = set(initial)
    def add(name):
        name = posixpath.normpath(name)
        safe_name(name)
        require(name in inventory, "Referenced input missing from pinned baseline: " + name)
        names.add(name)
    def data(name):
        return loads((repo / "blueprint" / name).read_bytes())
    for filename in ("milestones.json", "atomic/catalogue.json", "archived.json",
                     "atomic/before-milestones.json", "pruning/catalogue.json",
                     "pruning/before-milestones.json"):
        for node in data(filename)["nodes"]:
            for name in node["files"]:
                add(name)
    for packet in data("atomic/catalogue.json").get("sourceEvidence", {}).values():
        for record in packet.get("records", []):
            add(record["path"])
    audit = data("evidence/complete-source-audit.json")
    for name in audit["sourceSha256"]:
        add(name)
    for review in audit["activeContracts"].values():
        for check in review["sourceChecks"]:
            add(check["path"])
    for name in audit["reviewFiles"]:
        add("blueprint/" + name)
    for name in data("atomic/manifest.json")["preserved"]:
        add("blueprint/" + name)
    for name in data("pruning/manifest.json")["before"]:
        add("blueprint/pruning/" + name)
    for filename in ("math-references.json", "atomic/before-math-references.json",
                     "pruning/catalogue-math-references.json"):
        for source in data(filename)["sources"].values():
            for field in ("path", "tex"):
                if source.get(field):
                    add(source[field])
    require(len(names) == 5384, "Pinned 82ac107a minimal input census changed")
    return names

def checked_controls(raw, candidate, bindings, review, comparison, manifest):
    require(sha(raw["candidate"]) == CANDIDATE_SHA and
            sha(raw["updater"]) == UPDATER_SHA and
            sha(raw["reconstruction"]) == RECONSTRUCTION_SHA and
            sha(raw["bindings"]) == BINDINGS_SHA and
            sha(raw["review"]) == REVIEW_SHA and
            sha(raw["comparison"]) == COMPARISON_SHA and
            sha(raw["manifest"]) == MANIFEST_SHA, "Pinned control bytes changed")
    require(candidate["action"] == TARGET and candidate["proofSourceCommit"] == PROOF,
            "Candidate source/action mismatch")
    require(bindings["acceptanceStatus"] == "accepted" and
            bindings["publicationBaseCommit"] == BASE and
            bindings["evidenceCommit"] == EVIDENCE and
            bindings["proofSourceCommit"] == PROOF and bindings["action"] == TARGET and
            bindings["sourceSha256"] == candidate["sourceSha256"], "Acceptance binding mismatch")
    require(set(bindings["records"]) == set(ROLE_FILES), "Exactly six accepted roles required")
    for role, record in bindings["records"].items():
        require(record["path"] == ROLE_FILES[role] and record["result"] == "accepted",
                "Wrong accepted role path/result")
    require(review["result"] == "accepted" and review["publicationBaseCommit"] == BASE and
            review["acceptedEvidenceCommit"] == EVIDENCE and
            review["proofSourceCommit"] == PROOF and
            review["acceptedBindingsSha256"] == BINDINGS_SHA and
            review["candidateSha256"] == CANDIDATE_SHA and
            review["updaterSha256"] == UPDATER_SHA, "Independent review binding mismatch")
    require(manifest["publicationBaseCommit"] == BASE and
            manifest["acceptedEvidenceCommit"] == EVIDENCE and
            manifest["proofSourceCommit"] == PROOF and
            manifest["acceptedBindingsSha256"] == BINDINGS_SHA and
            manifest["generatedDiffReviewSha256"] == REVIEW_SHA and
            manifest["generatedTimestamp"] == TIMESTAMP,
            "Original reviewed output manifest binding mismatch")
    expected = {item["path"]: item for item in review["reviewedFiles"]}
    require(len(expected) == len(review["reviewedFiles"]) == 8 and set(expected) == set(PATHS),
            "Wrong accepted output scope")
    compared = {item["path"]: item for item in comparison["outputs"]}
    require(set(compared) == set(PATHS), "Comparison output scope differs")
    manifested = {item["path"]: item for item in manifest["files"]}
    require(len(manifested) == len(manifest["files"]) == 8 and set(manifested) == set(PATHS),
            "Original reviewed manifest must contain exactly eight output identities")
    for name, item in expected.items():
        require(set(manifested[name]) == {"path", "bytes", "sha256", "gitBlobSha1"} and
                manifested[name] == item, "Manifest and independent output review disagree")
        require(item["bytes"] == compared[name]["afterBytes"] and
                item["sha256"] == compared[name]["afterSha256"] and
                item["gitBlobSha1"] == compared[name]["afterGitBlob"],
                "Independent accepted outputs disagree")
    return expected

def restore_timestamp(raw, expected_milestones_sha):
    text = raw.decode("utf-8")
    marker = "const data = "
    require(text.count(marker) == 1, "Ambiguous HTML payload marker")
    start = text.index(marker) + len(marker)
    payload, end = json.JSONDecoder(object_pairs_hook=unique_pairs).raw_decode(text[start:])
    original = payload["meta"]["generated"]
    require(isinstance(original, str) and
            payload["meta"]["source_digest"] == expected_milestones_sha,
            "Unexpected generated payload/source digest")
    payload_text = text[start:start + end]
    old = '"generated": ' + json.dumps(original, ensure_ascii=False)
    new = '"generated": ' + json.dumps(TIMESTAMP, ensure_ascii=False)
    require(payload_text.count(old) == 1, "Timestamp token is not unique")
    replaced = payload_text.replace(old, new, 1)
    expected = copy.deepcopy(payload)
    expected["meta"]["generated"] = TIMESTAMP
    require(loads(replaced) == expected, "Post-build replacement changed other payload data")
    result = (text[:start] + replaced + text[start + end:]).encode("utf-8")
    return result, original

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--output-root", type=Path, required=True)
    args = parser.parse_args()
    require_final_pins()
    work = args.work_dir.resolve()
    output = args.output_root.resolve()
    require(not work.exists() and not output.exists(), "Work/output directories must be fresh")
    require(work != output and not work.is_relative_to(output),
            "Output cannot contain the working directory")
    work.mkdir(parents=True)
    repo = work / "repo"
    require(not output.is_relative_to(repo), "Output cannot be inside the mutable repository")
    command(["git", "init", "--quiet", str(repo)])
    git(repo, "config", "remote.origin.url", REPOSITORY)
    git(repo, "config", "remote.origin.promisor", "true")
    git(repo, "config", "remote.origin.partialclonefilter", "blob:none")
    git(repo, "config", "core.sparseCheckout", "true")
    git(repo, "config", "core.sparseCheckoutCone", "false")
    git(repo, "fetch", "--quiet", "--no-tags", "--no-write-fetch-head",
        "--filter=blob:none", "--depth=1", "origin", BASE, EVIDENCE, ANCHOR, PROOF)
    require(git(repo, "rev-parse", BASE + "^{tree}").decode().strip() == BASE_TREE,
            "Wrong pinned publication base tree")
    git(repo, "update-ref", "--no-deref", "HEAD", BASE)
    base_tree, evidence_tree, anchor_tree, proof_tree = (
        tree(repo, commit) for commit in (BASE, EVIDENCE, ANCHOR, PROOF))
    anchor_names = [BINDINGS_PATH, REVIEW_PATH, COMPARISON_PATH, MANIFEST_PATH]
    anchor_files = small_files(repo, anchor_tree, anchor_names)
    pending_names = {name for name in evidence_tree if name.startswith(PENDING)}
    require({name.removeprefix(PENDING) for name in pending_names} == PENDING_NAMES,
            "Pending package scope changed")
    pending_files = small_files(repo, evidence_tree, pending_names)
    raw = {"candidate": pending_files[PENDING + "candidate.json"],
           "updater": pending_files[PENDING + "continuation_local_fullness_metadata.py"],
           "reconstruction": pending_files[PENDING + "metadata-reconstruction.json"],
           "bindings": anchor_files[anchor_names[0]], "review": anchor_files[anchor_names[1]],
           "comparison": anchor_files[anchor_names[2]], "manifest": anchor_files[anchor_names[3]]}
    candidate, bindings, review, comparison, manifest = (
        loads(raw[key]) for key in ("candidate", "bindings", "review", "comparison", "manifest"))
    expected = checked_controls(raw, candidate, bindings, review, comparison, manifest)
    initial = initial_names(base_tree)
    require(len(initial) == 236, "Pinned initial builder inventory changed")
    materialize_base(repo, base_tree, initial)
    names = required_names(repo, base_tree, initial)
    protected = materialize_base(repo, base_tree, names)
    for name, digest in CONTROL_SHA.items():
        require(protected[name] == digest, "Builder/layout/template changed: " + name)
    require(candidate["frozenAndBuilderSha256"] == {
        name: CONTROL_SHA[name] for name in candidate["frozenAndBuilderSha256"]},
        "Candidate frozen/build pins changed")
    sources = set(candidate["sourceSha256"])
    require(len(sources) == 8 and all(name.startswith(SOURCE) for name in sources),
            "Owned source scope changed")
    require(all(evidence_tree[name] == proof_tree[name] for name in sources),
            "Owned source differs from proof commit")
    extra_files = small_files(repo, evidence_tree, sources | set(ROLE_FILES.values()))
    for name, data in extra_files.items():
        require(name not in base_tree or base_tree[name] == evidence_tree[name],
                "Existing owned source/record differs from accepted evidence")
        digest = (candidate["sourceSha256"].get(name) or
                  next(r["sha256"] for r in bindings["records"].values() if r["path"] == name))
        require(sha(data) == digest, "Accepted source/record digest mismatch")
        path = repo / name
        if name in base_tree and (path.exists() or path.is_symlink()):
            require(path.is_file() and not path.is_symlink() and path.read_bytes() == data,
                    "Materialized owned source/record differs from accepted bytes")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        protected[name] = digest
    pending = work / "pending"
    pending.mkdir()
    for name, data in pending_files.items():
        (pending / name.removeprefix(PENDING)).write_bytes(data)
    binding_path = work / "accepted-bindings.json"
    binding_path.write_bytes(raw["bindings"])
    apply_dir = work / "apply"
    apply_dir.mkdir()
    (apply_dir / "candidate.json").write_bytes(raw["candidate"])
    log = command([sys.executable, str(pending / "continuation_local_fullness_metadata.py"),
                   "apply", "--repo", str(repo), "--out", str(apply_dir),
                   "--accepted-bindings", str(binding_path)], cwd=work)
    (work / "updater-output.json").write_bytes(log)
    applied = loads((apply_dir / "applied-metadata-receipt.json").read_bytes())
    require(applied["builderExitCode"] == 0 and
            applied["acceptedBindingsSha256"] == BINDINGS_SHA and
            set(applied["changedPaths"]) == set(PATHS) and
            applied["statusCountsBefore"] == {"proved":610,"open":132,"conditional":9} and
            applied["statusCountsAfter"] == {"proved":610,"open":131,"conditional":10},
            "Unchanged updater/builder did not reproduce the scoped application")
    for name, digest in protected.items():
        if name not in PATHS:
            require(sha((repo / name).read_bytes()) == digest, "Protected input changed: " + name)
    require(sha((pending / "continuation_local_fullness_metadata.py").read_bytes()) == UPDATER_SHA,
            "Updater was modified")
    before_html = (repo / "blueprint/index.html").read_bytes()
    fixed_html, original_timestamp = restore_timestamp(
        before_html, expected["blueprint/milestones.json"]["sha256"])
    (repo / "blueprint/index.html").write_bytes(fixed_html)
    verified = []
    output_bytes = {}
    for name in PATHS:
        data = (repo / name).read_bytes()
        item = expected[name]
        require(len(data) == item["bytes"] and sha(data) == item["sha256"] and
                blob_id(data) == item["gitBlobSha1"],
                "Reconstructed output is not the exact accepted bytes: " + name)
        data.decode("utf-8")
        output_bytes[name] = data
        verified.append({"path":name, "bytes":len(data), "sha256":sha(data),
                         "gitBlobSha1":blob_id(data)})
    require(sha((repo / "blueprint/build.py").read_bytes()) == CONTROL_SHA["blueprint/build.py"],
            "Builder was modified")
    receipt = {
        "schema":"continuation-local-fullness-exact-metadata-reconstruction/v1",
        "result":"exact-reviewed-bytes-reconstructed",
        "publicationBaseCommit":BASE, "publicationBaseTree":BASE_TREE,
        "acceptedEvidenceCommit":EVIDENCE, "publicControlCommit":ANCHOR,
        "proofSourceCommit":PROOF, "acceptedBindingsSha256":BINDINGS_SHA,
        "generatedDiffReviewSha256":REVIEW_SHA, "generatedComparisonSha256":COMPARISON_SHA,
        "originalManifestCommit":ANCHOR, "originalManifestPath":MANIFEST_PATH,
        "originalManifestSha256":MANIFEST_SHA,
        "candidateSha256":CANDIDATE_SHA, "updaterSha256":UPDATER_SHA,
        "controllerSha256":sha(Path(__file__).read_bytes()),
        "actualTimestampBeforeReplacement":original_timestamp,
        "acceptedGeneratedTimestamp":TIMESTAMP,
        "timestampProvenance":{"confirmedPublicManifestCommit":ANCHOR,
            "manifestPath":MANIFEST_PATH,"manifestSha256":MANIFEST_SHA,
            "jsonPointer":"/generatedTimestamp","occurrencesReplaced":1,
            "htmlSha256BeforeReplacement":sha(before_html),
            "htmlSha256AfterReplacement":sha(fixed_html),
            "scope":"Only the parsed payload timestamp value was replaced after the unchanged build."},
        "baselineBuilderInputs":len(names), "ownedSourceFiles":len(sources),
        "protectedInputCount":len(protected)-sum(name in protected for name in PATHS),
        "builderExitCode":0, "builderAndUpdaterUnchanged":True,
        "noLeanRun":True, "byteReconstructionOnly":True,
        "remoteMutationPerformed":False, "outputs":verified,
        "boundary":"Reconstruction of previously independently accepted public metadata bytes; no new proof or mathematical acceptance."
    }
    output.mkdir(parents=True)
    for name, data in output_bytes.items():
        path = output / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    (output / "reconstruction-receipt.json").write_bytes(encoded(receipt))
    print(json.dumps({"result":receipt["result"], "outputs":len(verified),
                      "bytes":sum(item["bytes"] for item in verified),
                      "receiptSha256":sha(encoded(receipt))}, sort_keys=True))

if __name__ == "__main__":
    main()
