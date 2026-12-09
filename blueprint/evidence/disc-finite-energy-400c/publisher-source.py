#!/usr/bin/env python3
"""Stage reviewed disc-energy evidence and one-node blueprint publication.

The accepted immutable control is mandatory. This helper can create only Git
blobs, never commits, refs, pull requests, or active branch updates. The root
reviewer receives the complete path/blob/digest inventory and decides integration.
"""
from __future__ import annotations

import argparse
import base64
from collections import Counter
import copy
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import urllib.error
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
PROOF = "6175012ae6b01fb52804d20e94477d6dfb6109e8"
PROOF_TREE = "637dfc503a208dd57436209c9241f2ebfa630150"
ACTION = "face-pregluing--disc-coherent-finite-energy"
EVIDENCE = "blueprint/evidence/disc-finite-energy-400c"
SPEC_SCHEMA = "disc-finite-energy-publication-spec-400c/v1"
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
           "tools/lean/ci.py", "tools/lean/lean_gate.py")
CONTRIBUTION = "ci/lean/contributions/disc-finite-energy-20261209-400c.json"
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
AUDIT = "blueprint/evidence/complete-source-audit.json"
FROZEN = ("blueprint/frozen.json", "blueprint/frozen.lock.json",
          "blueprint/frozen_layout.json", "blueprint/layout_areas.json")
GENERATED = ("blueprint/index.html", "blueprint/dependency_graph.svg",
             "blueprint/archived.html", "blueprint/bundled.html")
PART = 8 * 1024**2
MAX_ARCHIVE = 160 * 1024**2
MAX_EXPANDED = 384 * 1024**2
ORIGINAL_NODE_HASH = "3f3071c0f38d5d172f3cfa9fe35b88124e418755d852ce3f1d6d1ff59ac9e69a"
README_PARAGRAPH = """<!-- BEGIN disc-finite-energy-400c -->
The original disc-face corrections have finite energy for every ordinary stage,
including the empty stage, and every local-S face, using each datum's unchanged
common scale and literal tube maps. The action is **Conditional** on its three
original inputs: the coherent correction family, closed-strip smoothness, and
the original physical equation. The ordinary proof derives longitudinal L²
from the retained weighted coordinate and actual preglue; the local-S case
reuses the existing measured-zero theorem. Complete fresh compiler evidence,
the exhaustive six-origin audit, and independent full-contract review are
preserved in the [verification](blueprint/evidence/disc-finite-energy-400c/verification.json)
and [mathematical review](blueprint/evidence/disc-finite-energy-400c/mathematical-review.md).
The original paper statement and all three dependency arrows are retained.
The full Jain theorem remains open.
<!-- END disc-finite-energy-400c -->
"""


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def compact(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def pairs_unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def decode(data):
    return json.loads(data, object_pairs_hook=pairs_unique)


def relative(name):
    require(isinstance(name, str) and name and "\\" not in name, "Invalid relative path")
    path = PurePosixPath(name)
    require(path.parts and not path.is_absolute() and ".." not in path.parts and "\x00" not in name and
            path.as_posix() == name, "Unsafe or noncanonical relative path")
    return name


def hex_value(value, length, label):
    require(isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(length) + "}", value), label)


def validate(spec):
    require(spec["schema"] == SPEC_SCHEMA and spec["status"] == "accepted-for-scoped-publication",
            "Publication is blocked: specification remains unaccepted")
    require(spec["action"] == ACTION and spec["proofCommit"] == PROOF and spec["proofTree"] == PROOF_TREE and
            spec["evidenceDirectory"] == EVIDENCE, "Wrong publication source/action scope")
    require(sha(compact(spec["originalNode"])) == ORIGINAL_NODE_HASH ==
            spec["originalCanonicalCompactSha256"], "Original reviewed node changed")
    require(set(spec["patch"]) == {"status", "files", "evidence", "conditionalOn"} and
            spec["patch"]["status"] == "conditional", "Only the reviewed Conditional patch is permitted")
    require([c["node"] for c in spec["patch"]["conditionalOn"]] == spec["originalNode"]["needs"] and
            all(c["hypothesis"].strip() for c in spec["patch"]["conditionalOn"]),
            "Conditional application must retain the three original prerequisites")
    require((spec["expectedFreshRoots"], spec["expectedCompanions"], spec["expectedOrigins"],
             spec["expectedPublicHeads"], spec["expectedDefinitionBodies"]) == (7, 42, 6, 14, 4),
            "Reviewed evidence scope changed")
    reviewed = copy.deepcopy(spec)
    reviewed.update(status="draft-not-accepted", mathematicalAcceptance=None,
                    receiverArtifact=None, integrationBase=None)
    require(sha(compact(reviewed)) == "798ca1a725639c6d0dc1c64ee182b2a0da2ffc3ee653f07af56e12595eb62518",
            "The reviewed node patch/source-check specification changed")
    base, receiver, math = spec["integrationBase"], spec["receiverArtifact"], spec["mathematicalAcceptance"]
    require(isinstance(base, dict) and isinstance(receiver, dict) and isinstance(math, dict),
            "Publication is blocked by a pending integration, receiver, or mathematical acceptance gate")
    for field in ("commit", "tree"):
        hex_value(base[field], 40, "Integration base is not immutable")
    for field in ("runId", "attempt", "artifactId"):
        require(type(receiver[field]) is int and receiver[field] > 0, "Receiver provider identity is pending")
    hex_value(receiver["receiverCommit"], 40, "Receiver code commit is pending")
    hex_value(receiver["producerController"], 40, "Producer controller commit is pending")
    for field in ("archiveSha256", "reviewSha256", "receiverScriptSha256"):
        hex_value(receiver[field], 64, "Receiver evidence digest is pending")
    require(math["status"] == "accepted" and isinstance(math["content"], str) and math["content"].strip(),
            "Complete independent mathematical acceptance is pending")
    require(math["sha256"] == sha(math["content"].encode()) and
            math["reviewSha256"] == receiver["reviewSha256"] and
            math["proofCommit"] == PROOF and math["proofTree"] == PROOF_TREE,
            "Mathematical acceptance does not bind the exact checked report and proof")
    hex_value(math["providerArchiveSha256"], 64, "Mathematical review lacks original provider digest")
    require(spec["reviewBasisKey"] == "discFiniteEnergy400c" and len(spec["sourceChecks"]) == 17 and
            set(spec["sourceSha256"]) == set(spec["patch"]["files"]), "Source-review specification changed")
    return base, receiver, math


class Frozen:
    def __init__(self, path, commit, tree):
        self.path, self.commit = Path(path).resolve(), commit
        require(self.run("rev-parse", commit + "^{commit}").decode().strip() == commit, "Git commit mismatch")
        require(self.run("rev-parse", commit + "^{tree}").decode().strip() == tree, "Git tree mismatch")
        self.entries = {}
        for record in self.run("ls-tree", "-r", "-z", commit).split(b"\0"):
            if record:
                header, name = record.split(b"\t", 1)
                self.entries[name.decode()] = tuple(header.decode().split())
        self.batch = subprocess.Popen(["git", "cat-file", "--batch"], cwd=self.path,
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def run(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.path)

    def read(self, path):
        relative(path)
        require(path in self.entries, "Missing immutable input: " + path)
        mode, kind, oid = self.entries[path]
        require(mode in ("100644", "100755") and kind == "blob", "Nonregular immutable input")
        self.batch.stdin.write((oid + "\n").encode())
        self.batch.stdin.flush()
        head = self.batch.stdout.readline().decode().split()
        require(len(head) == 3 and head[:2] == [oid, "blob"], "Git blob header")
        data = self.batch.stdout.read(int(head[2]))
        require(self.batch.stdout.read(1) == b"\n" and
                hashlib.sha1(("blob " + str(len(data)) + "\0").encode() + data).hexdigest() == oid,
                "Immutable Git bytes disagree")
        return data

    def close(self):
        self.batch.stdin.close()
        self.batch.stdout.close()
        self.batch.wait(timeout=30)
        require(self.batch.returncode == 0, "Git object reader failed")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None


def api(endpoint, payload=None, binary=False):
    """The sole write endpoint is Git's content-addressed, unreferenced blob store."""
    require(endpoint.startswith("/repos/" + REPO + "/"), "API request outside the owned repository")
    if payload is not None:
        require(endpoint == "/repos/" + REPO + "/git/blobs" and not binary, "Forbidden repository mutation")
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    require(token, "A scoped provider token is required")
    headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "disc-energy-scoped-publisher-400c",
               "Content-Type": "application/json"}
    data = None if payload is None else json.dumps(payload).encode()
    request = urllib.request.Request("https://api.github.com" + endpoint, data=data, headers=headers)
    try:
        response = urllib.request.build_opener(NoRedirect).open(request, timeout=120)
    except urllib.error.HTTPError as error:
        require(binary and error.code in (301, 302, 303, 307, 308), "Provider request failed")
        location = error.headers.get("Location", "")
        require(location.startswith("https://"), "Unsafe artifact redirect")
        response = urllib.request.urlopen(location, timeout=120)
    with response:
        limit = MAX_ARCHIVE if binary else 32 * 1024**2
        result = response.read(limit + 1)
    require(len(result) <= limit, "Provider response exceeds publication bounds")
    return result


def artifact(run_id, attempt, artifact_id, commit, digest):
    prefix = "/repos/" + REPO
    run_raw = api(prefix + "/actions/runs/" + str(run_id))
    metadata_raw = api(prefix + "/actions/artifacts/" + str(artifact_id))
    run, metadata = decode(run_raw), decode(metadata_raw)
    require(run["id"] == run_id and run["run_attempt"] == attempt and run["status"] == "completed" and
            run["conclusion"] == "success" and run["head_sha"] == commit and
            run["repository"]["full_name"] == REPO, "Original successful provider run mismatch")
    require(metadata["id"] == artifact_id and metadata["expired"] is False and
            metadata["workflow_run"]["id"] == run_id and metadata["workflow_run"]["head_sha"] == commit and
            metadata["digest"] == "sha256:" + digest, "Original provider artifact identity/digest mismatch")
    archive = api(prefix + "/actions/artifacts/" + str(artifact_id) + "/zip", binary=True)
    require(sha(archive) == digest, "Original provider ZIP bytes differ")
    return archive, run_raw, metadata_raw


def unzip(data, expected=None):
    files, size = {}, 0
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        for entry in archive.infolist():
            name = relative(entry.filename)
            require(name not in files and not entry.is_dir() and
                    stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG), "Unsafe original ZIP member")
            size += entry.file_size
            require(0 <= entry.file_size <= MAX_EXPANDED and size <= MAX_EXPANDED, "Unbounded ZIP contents")
            files[name] = archive.read(entry)
    if expected is not None:
        require(set(files) == set(expected), "Unexpected original ZIP inventory")
    return files


def original_packet(archive, controller):
    outer = unzip(archive, ("manifest.json", "evidence.tar.gz", "evidence.sha256"))
    require(outer["evidence.sha256"].decode().strip() ==
            sha(outer["evidence.tar.gz"]) + "  evidence.tar.gz", "Original nested archive checksum")
    files, size = {}, 0
    with tarfile.open(fileobj=io.BytesIO(outer["evidence.tar.gz"]), mode="r:gz") as tar:
        for entry in tar:
            name = relative(entry.name)
            require(entry.isfile() and name not in files, "Unsafe original TAR member")
            size += entry.size
            require(0 <= entry.size <= MAX_EXPANDED and size <= MAX_EXPANDED + 1024**2, "Unbounded TAR contents")
            data = tar.extractfile(entry).read(entry.size + 1)
            require(len(data) == entry.size, "Truncated original TAR member")
            files[name] = data
    require(files.get("manifest.json") == outer["manifest.json"], "Original manifests disagree")
    manifest = decode(files["manifest.json"])
    require(set(manifest["files"]) == set(files) - {"manifest.json"}, "Original manifest is incomplete")
    for name, row in manifest["files"].items():
        require(row["sha256"] == sha(files[name]) and row["bytes"] == len(files[name]), "Original member hash")
    require(manifest["source_commit"] == PROOF and manifest["source_tree"] == PROOF_TREE and
            manifest["controller_commit"] == controller and manifest["action"] == ACTION, "Original proof identity")
    return manifest, files


def checked_evidence(spec):
    receiver = spec["receiverArtifact"]
    receiver_zip, receiver_run, receiver_metadata = artifact(
        receiver["runId"], receiver["attempt"], receiver["artifactId"],
        receiver["receiverCommit"], receiver["archiveSha256"])
    require(decode(receiver_run)["path"] == ".github/workflows/disc-finite-energy-receiver-400c.yml",
            "The accepted receiver was not run by its reviewed workflow")
    source_payload = decode(api("/repos/" + REPO +
        "/contents/tools/lean/verify_disc_finite_energy_400c.py?ref=" + receiver["receiverCommit"]))
    independent_source = base64.b64decode(source_payload["content"])
    require(sha(independent_source) == receiver["receiverScriptSha256"], "Immutable receiver source changed")
    received = unzip(receiver_zip)
    require(sha(received["review.json"]) == receiver["reviewSha256"] and
            sha(received["receiver-source.py"]) == receiver["receiverScriptSha256"], "Accepted receiver bytes changed")
    review = decode(received["review.json"])
    required_receiver = {"review.json", "audit-public-contracts.json", "provider/run.json",
                         "provider/artifact.json", "receiver-source.py", "receiver-control.json"}
    bootstrap_mode = review["bootstrap"]["mode"]
    require(bootstrap_mode in ("actions-cache-hit", "portable-main-checkpoint"), "Unknown accepted cache provenance")
    if bootstrap_mode == "portable-main-checkpoint":
        required_receiver |= {"provider/bootstrap-run.json", "provider/bootstrap-artifact.json"}
    require(set(received) == required_receiver, "Accepted receiver artifact inventory is incomplete or unexpected")
    require(review["schema"] == "disc-finite-energy-independent-review-400c/v1" and
            review["status"] == "compiler-evidence-verified-original-contract-review-required" and
            review["mathematical_action_acceptance"] is False, "Unexpected receiver acceptance boundary")
    require(review["source_commit"] == PROOF and review["source_tree"] == PROOF_TREE and
            review["controller_commit"] == receiver["producerController"] and
            review["receiver_sha256"] == receiver["receiverScriptSha256"], "Accepted receiver proof/controller binding")
    require(review["receipts"]["owned_roots"] == 7 and review["receipts"]["fresh_companions"] == 42 and
            review["audit"]["actual_origins"] == 6 and review["audit"]["public_heads"] == 14 and
            review["audit"]["complete_definition_bodies"] == 4, "Receiver checked another scope")
    require(review["provider_archive_sha256"] == spec["mathematicalAcceptance"]["providerArchiveSha256"],
            "Mathematical acceptance names another original provider archive")
    original_zip, original_run, original_metadata = artifact(
        review["producer_run_id"], review["producer_run_attempt"], review["provider_artifact_id"],
        receiver["producerController"], review["provider_archive_sha256"])
    manifest, original = original_packet(original_zip, receiver["producerController"])
    require(manifest["identity"] == review["identity"], "Accepted producer compiler identity")
    old_run, new_run = decode(received["provider/run.json"]), decode(original_run)
    require(all(old_run[key] == new_run[key] for key in
                ("id", "run_attempt", "head_sha", "path", "event")), "Producer run changed since receiver inspection")
    old_meta = decode(received["provider/artifact.json"])
    require(old_meta["id"] == review["provider_artifact_id"] and
            old_meta["digest"] == "sha256:" + review["provider_archive_sha256"], "Receiver's original provider metadata")
    # The received contracts must be the same complete rows printed in the raw audit.
    audit_name = "JainFirst.Unconditional.DiscFiniteEnergy.Audit"
    contracts = {"public": [], "contract_definitions": []}
    for line in original["run/logs/" + audit_name + ".log"].decode().splitlines():
        match = re.search(r"\bDISC_FINITE_ENERGY_(PUBLIC|CONTRACT) (\{.*\})$", line)
        if match:
            contracts["public" if match[1] == "PUBLIC" else "contract_definitions"].append(decode(match[2]))
    require(contracts == decode(received["audit-public-contracts.json"]) and
            len(contracts["public"]) == 14 and len(contracts["contract_definitions"]) == 4,
            "Manual-review contract text differs from the original fresh compiler audit")
    preserved = {"original-provider-artifact.zip": original_zip, "receiver-provider-artifact.zip": receiver_zip,
                 **{"original/" + p: b for p, b in original.items()},
                 **{"receiver/" + p: b for p, b in received.items()},
                 "provider-live/producer-run.json": original_run,
                 "provider-live/producer-artifact.json": original_metadata,
                 "provider-live/receiver-run.json": receiver_run,
                 "provider-live/receiver-artifact.json": receiver_metadata}
    return review, original, preserved


def source_basis(spec, original, base, proof):
    before, after = decode(original["inputs/before.json"]), decode(original["inputs/after.json"])
    require(before == after, "Accepted original source/runtime inventory changed")
    inherited = decode(original["run/strict-inherited.json"])
    receipts = decode(original["run/strict-results.json"])
    require(inherited["inputs_stable"] is True, "Accepted original inherited imports unstable")
    paths = set(spec["sourceSha256"])
    project_inputs = set(inherited["borrowed"])
    for row in receipts["records"]:
        require(row["inputs_stable"] is True and row["status"] == "passed", "Accepted root unstable")
        paths.add(row["module"].replace(".", "/") + ".lean")
        project_inputs.update(p for p in row["imports_sha256"] if "/strict/JainFirst" in p)
    for artifact_path in project_inputs:
        require("/strict/JainFirst" in artifact_path, "Inherited namespace outside the original strict project")
        tail = artifact_path.split("/strict/", 1)[1]
        source = str(PurePosixPath(tail).parent / (PurePosixPath(tail).name.split(".")[0] + ".lean"))
        paths.add(source)
    result = {}
    for path in sorted(paths):
        accepted = proof.read(path)
        require(sha(accepted) == before["project_sources_sha256"][path] and base.read(path) == accepted,
                "Accepted owned/native-import source changed in integration base: " + path)
        result[path] = sha(accepted)
    for path in (*CONFIGS, CONTRIBUTION):
        accepted = proof.read(path)
        require(base.read(path) == accepted and original["source/" + path] == accepted,
                "Accepted build input/manifest changed in integration base: " + path)
        result[path] = sha(accepted)
    for path, digest in spec["sourceSha256"].items():
        require(result[path] == digest, "Reviewed source-check hash differs from accepted proof")
    return result


def put(repo, path, data):
    relative(path)
    target = repo / path
    require(not target.is_symlink(), "Refusing to overwrite a symlink")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)


def preserve(repo, values):
    inventory = {}
    for name, data in values.items():
        relative(name)
        if len(data) <= PART:
            paths = [EVIDENCE + "/" + name]
            chunks = [data]
        else:
            paths = [EVIDENCE + "/" + name + ".parts/" + str(i // PART).zfill(6) + ".bin"
                     for i in range(0, len(data), PART)]
            chunks = [data[i:i + PART] for i in range(0, len(data), PART)]
        rows = []
        for path, chunk in zip(paths, chunks):
            require(not (repo / path).exists(), "Evidence destination already exists: " + path)
            put(repo, path, chunk)
            rows.append({"path": path, "sha256": sha(chunk), "bytes": len(chunk)})
        inventory[name] = {"sha256": sha(data), "bytes": len(data), "parts": rows}
    return inventory


def patch_blueprint(spec, repo, base, verification):
    old_milestones, old_catalogue, old_audit = (decode(base.read(p)) for p in (MILESTONES, CATALOGUE, AUDIT))
    milestones, catalogue, source_audit = map(copy.deepcopy, (old_milestones, old_catalogue, old_audit))
    originals = [n for n in milestones["nodes"] if n["id"] == ACTION]
    require(len(originals) == 1 and originals[0] == spec["originalNode"], "Latest original target differs from reviewed node")
    require([n for n in catalogue["nodes"] if n["id"] == ACTION] == originals, "Latest atomic target differs")
    changed = {**originals[0], **spec["patch"]}
    for document in (milestones, catalogue):
        for i, node in enumerate(document["nodes"]):
            if node["id"] == ACTION:
                document["nodes"][i] = changed
    for original, updated in ((old_milestones, milestones), (old_catalogue, catalogue)):
        require({k: v for k, v in original.items() if k != "nodes"} ==
                {k: v for k, v in updated.items() if k != "nodes"}, "Unrelated blueprint metadata changed")
        require([n for n in original["nodes"] if n["id"] != ACTION] ==
                [n for n in updated["nodes"] if n["id"] != ACTION], "A peer's node changed")
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    node_digest = sha(json.dumps({k: v for k, v in changed.items() if k not in generated},
                                 ensure_ascii=False, sort_keys=True).encode())
    record = copy.deepcopy(source_audit["activeContracts"][ACTION])
    basis = spec["reviewBasisKey"]
    require(basis not in source_audit, "Publication review basis already exists")
    record.update(nodeSha256=node_digest, sourceChecks=spec["sourceChecks"],
                  reviewBasis=[*record["reviewBasis"], basis])
    source_audit["activeContracts"][ACTION] = record
    for path, digest in spec["sourceSha256"].items():
        previous = source_audit["sourceSha256"].get(path)
        require(previous is None or previous == digest, "Another source audit pins different Lean bytes")
        source_audit["sourceSha256"][path] = digest
    counts = dict(Counter(node["status"] for node in milestones["nodes"]))
    arrows = sum(len(node["needs"]) for node in milestones["nodes"])
    source_audit["statusCounts"] = counts
    source_audit[basis] = {
        "actions": [ACTION], "statusChanges": {ACTION: "open -> conditional"},
        "proofSourceCommit": PROOF, "proofSourceTree": PROOF_TREE,
        "verification": EVIDENCE + "/verification.json",
        "verificationSha256": sha(json_bytes(verification)),
        "mathematicalReview": EVIDENCE + "/mathematical-review.md",
        "mathematicalReviewSha256": spec["mathematicalAcceptance"]["sha256"],
        "conditionalOn": changed["conditionalOn"], "sourceSha256": spec["sourceSha256"],
        "scope": spec["scope"], "addedActions": [], "retiredActions": [],
        "arrowsAdded": 0, "arrowsRemoved": 0,
    }
    # Every old peer contract/source pin is preserved, independently of the builder.
    require({k: v for k, v in old_audit["activeContracts"].items() if k != ACTION} ==
            {k: v for k, v in source_audit["activeContracts"].items() if k != ACTION}, "A peer source-review record changed")
    require(all(source_audit["sourceSha256"][k] == v for k, v in old_audit["sourceSha256"].items()),
            "An existing source pin changed")
    allowed_audit = {"activeContracts", "sourceSha256", "statusCounts", basis}
    require({k: v for k, v in old_audit.items() if k not in allowed_audit} ==
            {k: v for k, v in source_audit.items() if k not in allowed_audit}, "Unrelated complete-audit metadata changed")
    for path, value in ((MILESTONES, milestones), (CATALOGUE, catalogue), (AUDIT, source_audit)):
        put(repo, path, json_bytes(value))
    readme = base.read("README.md").decode()
    pattern = (r"The displayed blueprint contains \*\*\d+ atomic actions and \d+ arrows\*\*, "
               r"the full prerequisite closure of target: \*\*\d+ Formalized, \d+ Open and \d+ Conditional\*\*\.")
    replacement = (f"The displayed blueprint contains **{len(milestones['nodes'])} atomic actions and {arrows} arrows**, "
                   f"the full prerequisite closure of target: **{counts.get('proved', 0)} Formalized, "
                   f"{counts.get('open', 0)} Open and {counts.get('conditional', 0)} Conditional**.")
    readme, count = re.subn(pattern, replacement, readme)
    require(count == 1 and "<!-- BEGIN disc-finite-energy-400c -->" not in readme, "Current README count or contribution anchor")
    anchor = "Lean formalization of *S²-flows on bridgeless graphs*.\n"
    require(readme.count(anchor) == 1, "README introduction changed")
    readme = readme.replace(anchor, anchor + "\n" + README_PARAGRAPH, 1)
    put(repo, "README.md", readme.encode())
    return {"before": dict(Counter(n["status"] for n in old_milestones["nodes"])),
            "after": counts, "nodes": len(milestones["nodes"]), "arrows": arrows,
            "targetNodeSha256": node_digest}


def save_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(json_bytes(value))


def build_and_inventory(repo, base, frozen_hashes, basis, output, archive_inventory, original_streams):
    command = [sys.executable, "-E", "-B", "blueprint/build.py"]
    require((repo / "blueprint/build.py").read_bytes() == base.read("blueprint/build.py"),
            "The ordinary blueprint builder changed")
    result = subprocess.run(command, cwd=repo, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "blueprint-build.log").write_bytes(result.stdout)
    put(repo, EVIDENCE + "/build.log", result.stdout)
    require(result.returncode == 0, "The unchanged ordinary blueprint build failed")
    for path, digest in {**frozen_hashes, **basis}.items():
        require(sha((repo / path).read_bytes()) == digest, "Frozen layout or accepted Lean/build source changed: " + path)
    for path in ("blueprint/build.py", "blueprint/template.html", "blueprint/archive_template.html"):
        require((repo / path).read_bytes() == base.read(path), "A blueprint generator/template changed")
    validation = {"command": command, "exitCode": result.returncode, "logSha256": sha(result.stdout),
                  "frozenLayoutSha256": frozen_hashes,
                  "generated": {p: sha((repo / p).read_bytes()) for p in GENERATED},
                  "acceptedSourceInputsUnchanged": len(basis),
                  "scope": "Normal build; no freeze, relayout, Lean rebuild, or ref operation."}
    put(repo, EVIDENCE + "/publication-validation.json", json_bytes(validation))
    changed = set(filter(None, base.run("diff", "--name-only", "--no-renames", "-z").decode().split("\0")))
    untracked = set(filter(None, base.run("ls-files", "--others", "-z").decode().split("\0")))
    evidence_root = repo / EVIDENCE
    require(evidence_root.is_dir() and not evidence_root.is_symlink(), "Invalid owned evidence directory")
    new = set()
    for path in evidence_root.rglob("*"):
        require(not path.is_symlink(), "A preserved evidence path is a symlink")
        if path.is_file():
            new.add(path.relative_to(repo).as_posix())
        else:
            require(path.is_dir(), "A preserved evidence path is not a regular file or directory")
    allowed = {"README.md", MILESTONES, CATALOGUE, AUDIT, *GENERATED}
    require(changed <= allowed and {"README.md", MILESTONES, CATALOGUE, AUDIT, "blueprint/index.html"} <= changed,
            "The publication changed an unexpected existing file")
    require(new and untracked == new,
            "The publication created a file outside its evidence directory or omitted an evidence file")
    # Reconcile the reconstructible streams with actual filesystem bytes before
    # any network write. Git's ignore rules cannot hide logs or Lean companions.
    require(set(archive_inventory) == set(original_streams), "A preserved original byte stream is unaccounted")
    require((repo / EVIDENCE / "archive-manifest.json").read_bytes() == json_bytes(archive_inventory),
            "The original archive reconstruction manifest changed")
    accounted = set()
    for name, row in archive_inventory.items():
        relative(name)
        original = original_streams[name]
        require(row["sha256"] == sha(original) and row["bytes"] == len(original), "Original stream manifest binding")
        expected_paths = ([EVIDENCE + "/" + name] if len(original) <= PART else
                          [EVIDENCE + "/" + name + ".parts/" + str(i // PART).zfill(6) + ".bin"
                           for i in range(0, len(original), PART)])
        require([part["path"] for part in row["parts"]] == expected_paths, "Original stream part order/inventory")
        whole, total = hashlib.sha256(), 0
        for part in row["parts"]:
            path = relative(part["path"])
            require(path.startswith(EVIDENCE + "/") and path not in accounted and path in new,
                    "Missing, duplicate or out-of-scope original stream part")
            full = repo / path
            require(full.is_file() and not full.is_symlink(), "Nonregular original stream part")
            data = full.read_bytes()
            require(len(data) == part["bytes"] <= PART and sha(data) == part["sha256"],
                    "Original stream part bytes changed")
            whole.update(data)
            total += len(data)
            accounted.add(path)
        require(total == row["bytes"] and whole.hexdigest() == row["sha256"], "Reconstructed original stream mismatch")
    auxiliary = {EVIDENCE + "/" + name for name in
                 ("archive-manifest.json", "verification.json", "README.md", "build.log", "publication-validation.json")}
    require(new == accounted | auxiliary, "Missing or extra unaccounted evidence file")
    records = []
    for path in sorted(changed | new):
        full = repo / relative(path)
        require(full.is_file() and not full.is_symlink(), "Nonregular publication output")
        data = full.read_bytes()
        require(len(data) <= PART, "A publication blob exceeds 8 MiB: " + path)
        mode = base.entries[path][0] if path in base.entries else "100644"
        require(mode in ("100644", "100755"), "Unexpected publication file mode")
        records.append({"path": path, "mode": mode, "bytes": len(data), "sha256": sha(data),
                        "gitBlobSha": hashlib.sha1(("blob " + str(len(data)) + "\0").encode() + data).hexdigest(),
                        "previousBlobSha": base.entries[path][2] if path in base.entries else None})
    return validation, records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", type=Path, required=True)
    parser.add_argument("--resolve-inputs", action="store_true")
    parser.add_argument("--repo", type=Path)
    parser.add_argument("--proof-repo", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--emit-blobs", action="store_true")
    args = parser.parse_args()
    control_bytes = args.control.read_bytes()
    spec = decode(control_bytes)
    base_pin, receiver, math = validate(spec)
    if args.resolve_inputs:
        require(not args.emit_blobs, "Input resolution cannot emit blobs")
        print("integration_commit=" + base_pin["commit"])
        print("proof_commit=" + PROOF)
        return
    require(args.repo and args.proof_repo and args.output, "Explicit checkout and output paths are required")
    repo, output = args.repo.resolve(), args.output.resolve()
    require(not output.exists() and not output.is_relative_to(repo), "Use a new output directory outside the integration checkout")
    output.mkdir(parents=True)
    base = proof = None
    try:
        base = Frozen(repo, base_pin["commit"], base_pin["tree"])
        proof = Frozen(args.proof_repo, PROOF, PROOF_TREE)
        require(base.run("rev-parse", "HEAD").decode().strip() == base_pin["commit"] and
                not base.run("status", "--porcelain", "--untracked-files=all").strip() and
                not base.run("ls-files", "--others", "-z").strip(),
                "The integration checkout is not the exact clean approved base")
        require(not any(p == EVIDENCE or p.startswith(EVIDENCE + "/") for p in base.entries),
                "Owned evidence directory already exists in the integration base")
        frozen_hashes = {p: sha(base.read(p)) for p in FROZEN}
        review, original, values = checked_evidence(spec)
        basis = source_basis(spec, original, base, proof)
        values.update({"mathematical-review.md": math["content"].encode(),
                       "publication-spec.json": control_bytes,
                       "publisher-source.py": Path(__file__).read_bytes(),
                       "source-basis.json": json_bytes(basis)})
        require(len(values["mathematical-review.md"]) <= PART, "Mathematical review exceeds linked-text budget")
        archive_inventory = preserve(repo, values)
        put(repo, EVIDENCE + "/archive-manifest.json", json_bytes(archive_inventory))
        verification = {
            "schema": "disc-finite-energy-accepted-publication-400c/v1",
            "action": ACTION, "status": "conditional", "proofCommit": PROOF, "proofTree": PROOF_TREE,
            "integrationBase": base_pin, "producerController": receiver["producerController"],
            "receiverArtifact": receiver, "originalProviderArtifactId": review["provider_artifact_id"],
            "originalProviderArchiveSha256": review["provider_archive_sha256"],
            "mathematicalReviewSha256": math["sha256"],
            "acceptedReceiverReviewSha256": receiver["reviewSha256"],
            "archiveManifestSha256": sha(json_bytes(archive_inventory)),
            "sourceBasisSha256": sha(json_bytes(basis)),
            "sourceBasisFiles": len(basis), "conditionalOn": spec["patch"]["conditionalOn"],
            "receiverFindings": {"receipts": review["receipts"], "audit": review["audit"], "bootstrap": review["bootstrap"],
                                 "provenanceBoundary": review["scope"]},
            "scope": spec["scope"], "manuscriptChange": False,
        }
        put(repo, EVIDENCE + "/verification.json", json_bytes(verification))
        counts = patch_blueprint(spec, repo, base, verification)
        readme = (
            "# Original disc finite-energy evidence\n\n"
            "The original producer and receiver ZIP bytes, original receipts, all 42 owned compiler-output companions, "
            "full audit logs, public contracts, and checked source/controller bytes are preserved here. "
            "archive-manifest.json gives each original byte stream's SHA256, size and ordered parts. "
            "Files over 8 MiB are stored as raw consecutive binary parts. Concatenating the listed "
            "parts in order reconstructs the exact original bytes; verify the recorded whole-file digest.\n\n"
            "verification.json binds the accepted independent receiver and complete mathematical review. "
            "The action remains Conditional on its three unchanged original prerequisites. "
            "The borrowed project/package dependency binaries were absent from the bounded producer "
            "artifact; their native qualification and stability are recorded without claiming an "
            "independent replay of those binaries.\n\n"
            "publication-validation.json records the unchanged normal blueprint build. "
            "The scoped publisher creates only unreferenced Git blobs. Its external modification "
            "inventory must be reviewed before a separate integration commit is made.\n")
        put(repo, EVIDENCE + "/README.md", readme.encode())
        validation, records = build_and_inventory(repo, base, frozen_hashes, basis, output, archive_inventory, values)
        inventory = {"schema": "disc-finite-energy-unreferenced-publication-blobs-400c/v1",
                     "integrationBase": base_pin, "proofCommit": PROOF,
                     "controlSha256": sha(control_bytes), "publisherSha256": sha(Path(__file__).read_bytes()),
                     "receiverArtifact": receiver, "counts": counts, "validation": validation,
                     "files": records, "createdBlobs": [], "commitsCreated": 0, "refsUpdated": 0,
                     "status": "staged-for-independent-review"}
        save_json(output / "publication-inventory.json", inventory)
        if args.emit_blobs:
            for row in records:
                data = (repo / row["path"]).read_bytes()
                require(sha(data) == row["sha256"], "Staged output changed before blob creation")
                response = decode(api("/repos/" + REPO + "/git/blobs",
                                      {"encoding": "base64", "content": base64.b64encode(data).decode()}))
                require(response["sha"] == row["gitBlobSha"], "Provider Git blob hash differs")
                inventory["createdBlobs"].append({"path": row["path"], "sha": response["sha"],
                                                  "sha256": row["sha256"], "bytes": row["bytes"], "mode": row["mode"]})
                save_json(output / "publication-inventory.json", inventory)
            inventory["status"] = "unreferenced-blobs-created-review-required"
            save_json(output / "publication-inventory.json", inventory)
        print("BEGIN_DISC_FINITE_ENERGY_PUBLICATION_INVENTORY")
        print(json.dumps(inventory, ensure_ascii=False))
        print("END_DISC_FINITE_ENERGY_PUBLICATION_INVENTORY")
    except Exception as error:
        save_json(output / "rejection.json", {"status": "rejected", "error": str(error),
                                            "commitsCreated": 0, "refsUpdated": 0})
        raise
    finally:
        if base is not None:
            base.close()
        if proof is not None:
            proof.close()


if __name__ == "__main__":
    main()
