#!/usr/bin/env python3
"""Replay the reviewed target-only Conditional blueprint on an integrated source checkout.

Inputs are ordinary UTF-8 metadata and already committed readable evidence.
This performs no network operation, Lean invocation, binary-replica operation,
remote Git mutation, checker modification, or blueprint freeze/relayout.
"""
import argparse
from collections import Counter
import copy
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

PAYLOAD_BLOB = "9dd9acfa9a8b4f086cadebb10d22654bf0cd3d27"
BASE_CONTEXT_BLOB = "b7c7b5bfa212762895cccd0981eda1eb142ed614"
ACTION = "continuation-maps--breaking-physical-jets"
RECORD = "continuationPhysicalJetsApplicationA822"
NS = "JainFirst.Unconditional.ContinuationJets."
FIVE = [
    "blueprint/atomic/catalogue.json",
    "blueprint/dependency_graph.svg",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/index.html",
    "blueprint/milestones.json",
]
THREE = [
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
]
GENERATED = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob_sha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def rendered(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2) + "\n").encode()

def main(args):
    repo = Path(args.repo).resolve()
    out = Path(args.output).resolve()
    require(repo.is_dir(), "Source checkout is absent")
    require(not out.is_relative_to(repo), "Evidence output must be outside the source checkout")
    out.mkdir(parents=True, exist_ok=True)
    require(not (out / "replay-result.json").exists(), "Do not overwrite a prior replay result")
    payload_raw = Path(args.payload).read_bytes()
    require(git_blob_sha(payload_raw) == PAYLOAD_BLOB, "Replay payload is not the reviewed immutable Git blob")
    p = json.loads(payload_raw)
    require(p["action"] == ACTION and p["recordKey"] == RECORD, "Unexpected action or record")
    context_raw = Path(args.context).read_bytes()
    require(git_blob_sha(context_raw) == BASE_CONTEXT_BLOB, "Current-base context is not the reviewed immutable Git blob")
    q = json.loads(context_raw)
    require(q["originalPayloadGitBlob"] == PAYLOAD_BLOB and q["originalPayloadSha256"] == sha(payload_raw),
            "Historical immutable recipe binding changed")
    require(q["historicalBaseCommit"] == p["baseCommit"] and
            q["historicalAcceptedBeforeStorageSha256"] == p["acceptedBeforeStorageSha256"],
            "Historical exact reconstruction expectation changed")
    require(q["builderSha256"] == p["builderSha256"] and q["guardSha256"] == p["guardSha256"],
            "Builder or guard expectation changed")
    base = q["baseCommit"]
    require(re.fullmatch(r"[0-9a-f]{40}", base) is not None, "Base must be an exact commit")

    def git(*words):
        return subprocess.check_output(["git", *words], cwd=repo).decode().strip()

    def located(name):
        path = (repo / name).resolve()
        require(path.is_relative_to(repo) and path.is_file(), "Missing or escaping input: " + name)
        return path

    def raw(name):
        return located(name).read_bytes()

    def obj(name):
        return json.loads(raw(name))

    require(git("status", "--porcelain=v1", "--untracked-files=normal") == "",
            "Use a clean isolated source checkout")
    before = git("rev-parse", "HEAD")
    require(before == q["sourceCommit"], "Source checkout is not the exact reviewed integration input")
    require(git("rev-parse", before + "^{tree}") == q["sourceTree"], "Integration input tree changed")
    require(git("rev-list", "--parents", "-n", "1", before).split()[1:] == q["sourceParents"],
            "Integration input parent chain changed")
    require(git("rev-parse", base + "^{tree}") == q["baseTree"], "Current main base tree changed")
    git("merge-base", "--is-ancestor", p["baseCommit"], base)
    git("merge-base", "--is-ancestor", base, before)
    require(git("diff", "--name-only", base, before, "--", "blueprint") == "",
            "Integrated source must preserve the complete current-main blueprint before replay")
    require(sha(raw("blueprint/build.py")) == p["builderSha256"], "Normal builder changed")
    guard = located(p["guardPath"])
    require(sha(guard.read_bytes()) == p["guardSha256"], "Reviewed scope guard changed")
    require(sha(raw(p["originalArchive"])) == p["originalArchiveSha256"], "Archived original action changed")
    original = obj(p["originalArchive"])
    require(original["id"] == ACTION and original["status"] == "open", "Original action is not the expected Open record")
    require(original["needs"] == p["needs"], "Original four prerequisites or order changed")
    require([c["node"] for c in p["conditions"]] == p["needs"], "Conditional premise IDs/order changed")

    manifest = obj(p["manifest"])
    rec = copy.deepcopy(p["acceptanceRecordBeforeStorage"])
    require(manifest["action"] == ACTION, "Wrong contribution action")
    require(manifest["roots"] == rec["implementationRoots"] and manifest["audits"] == rec["auditRoots"],
            "Contribution implementation/audit scope changed")
    require(len(manifest["roots"]) == 12 and len(manifest["audits"]) == 1, "Wrong owned scope")
    owned = [m.replace(".", "/") + ".lean" for m in manifest["roots"] + manifest["audits"]]
    require(len(set(owned)) == 13 and list(rec["sourceSha256"]) == owned, "Owned source inventory changed")
    for path, digest in rec["sourceSha256"].items():
        require(sha(raw(path)) == digest, "Accepted owned source changed: " + path)
    for path, digest in rec["unchangedCoreDependency"]["source_sha256"].items():
        require(sha(raw(path)) == digest, "Unchanged analytic core dependency changed: " + path)
    for path, digest in rec["durableEvidenceSha256"].items():
        require(sha(raw(path)) == digest, "Durable readable evidence changed: " + path)
    require(rec["proofSourceCommit"] == p["proofCommit"] and rec["publicationBaseCommit"] == p["baseCommit"],
            "Historical proof or publication-base binding changed")
    runtime = obj(rec["verification"])
    contract = obj(rec["mathematicalAcceptance"])
    require(runtime["status"] == "compiler-evidence-integrity-passed" and not runtime["pending_roots"],
            "Source-bound fresh compiler evidence is not accepted")
    require(runtime["proof_commit"] == p["proofCommit"] and runtime["artifact_sha256"] == rec["providerZipSha256"],
            "Runtime proof/artifact identity changed")
    require(contract["contract_review_passed"] and contract["required_blueprint_status"] == "conditional",
            "Actual emitted original-contract review is not accepted")
    require(contract["proof_commit"] == p["proofCommit"] and contract["original_prerequisite_ids_in_order"] == p["needs"],
            "Contract review proof/prerequisites changed")

    current_documents = []
    historical_documents = []
    for path in THREE:
        current_raw = raw(path)
        require(sha(current_raw) == q["baseJsonSha256"][path] and
                git_blob_sha(current_raw) == q["baseJsonGitBlobs"][path],
                "Current-base metadata input changed: " + path)
        current_documents.append(json.loads(current_raw))
        historical_raw = subprocess.check_output(["git", "show", p["baseCommit"] + ":" + path], cwd=repo)
        require(sha(historical_raw) == q["historicalBaseJsonSha256"][path],
                "Historical metadata input changed: " + path)
        historical_documents.append(json.loads(historical_raw))
    old_milestones, old_catalogue, old_receipt = copy.deepcopy(current_documents)
    require(len(old_milestones["nodes"]) == q["peerScope"]["activeNodes"] and
            len(old_catalogue["nodes"]) == q["peerScope"]["catalogueNodes"],
            "Current-base node inventory changed")
    require(len(old_receipt["sourceSha256"]) == q["peerScope"]["sourceFingerprintsBefore"],
            "Current-base source inventory changed")

    checks = []
    require(len(p["sourceCheckSpecs"]) == 25, "Expected source-check inventory changed")
    for module, declaration, hypotheses, role in p["sourceCheckSpecs"]:
        path = "JainFirst/Unconditional/ContinuationJets/" + module + ".lean"
        require(path in owned, "Source-check path is outside owned scope")
        text = raw(path).decode()
        pattern = (r"^run_cmd do" if declaration == "run_cmd" else
            r"^(?:@\[[^\]]+\]\s*)*(?:noncomputable\s+)?(?:def|theorem)\s+" + re.escape(declaration) + r"\b")
        match = re.search(pattern, text, flags=re.M)
        require(match is not None, "Reviewed declaration not found: " + module + "." + declaration)
        checks.append({
            "path": path,
            "declaration": NS + declaration if declaration != "run_cmd" else "run_cmd exhaustive application-origin audit",
            "line": text[:match.start()].count("\n") + 1,
            "materialHypotheses": hypotheses,
            "role": role,
        })
    def reconstruct(documents, publication_base, expected_counts):
        milestones, catalogue, receipt = copy.deepcopy(documents)
        old_target = next(n for n in milestones["nodes"] if n["id"] == ACTION)
        other_target = next(n for n in catalogue["nodes"] if n["id"] == ACTION)
        require(old_target == other_target == original, "Full original target differs in an active store")
        require(RECORD not in receipt, "Scoped acceptance record already exists; re-coordinate")
        require(not set(owned) & set(receipt["sourceSha256"]), "Owned source fingerprints already registered")
        require(rec["conditionalOn"] == p["conditions"], "Receipt and node conditions differ")
        target = copy.deepcopy(old_target)
        target["status"] = "conditional"
        target["files"] += owned
        target["conditionalOn"] = copy.deepcopy(p["conditions"])
        target["evidence"] = p["nodeEvidence"]
        for node_store in (milestones, catalogue):
            for i, node in enumerate(node_store["nodes"]):
                if node["id"] == ACTION:
                    node_store["nodes"][i] = copy.deepcopy(target)
        review = receipt["activeContracts"][ACTION]
        require(review["reviewBasis"] == ["blueprintSplit025"], "Prior target review history changed")
        review["reviewBasis"].append(RECORD)
        review["sourceChecks"].extend(copy.deepcopy(checks))
        node_record = {k: v for k, v in target.items() if k not in GENERATED}
        review["nodeSha256"] = sha(json.dumps(node_record, ensure_ascii=False, sort_keys=True).encode())
        for path in owned:
            receipt["sourceSha256"][path] = rec["sourceSha256"][path]
        receipt["statusCounts"] = dict(Counter(n["status"] for n in milestones["nodes"]))
        require(receipt["statusCounts"] == expected_counts, "Unexpected final status counts")
        current_record = copy.deepcopy(rec)
        current_record["publicationBaseCommit"] = publication_base
        receipt[RECORD] = current_record
        return milestones, catalogue, receipt

    # Preserve the old recipe as an exact whole-file check.  Only Git-show data
    # from that historical base enter this check; no historical file is written
    # into the current checkout.
    historical = reconstruct(historical_documents, p["baseCommit"], p["expectedStatusCounts"])
    historical_hashes = {path: sha(rendered(value)) for path, value in zip(THREE, historical)}
    for path in THREE:
        require(historical_hashes[path] == p["acceptedBeforeStorageSha256"][path],
                "Historical reconstruction differs from accepted candidate: " + path +
                "; actual=" + historical_hashes[path] + "; expected=" + p["acceptedBeforeStorageSha256"][path])
    (out / "accepted-historical-reconstruction-hashes.json").write_text(json.dumps(historical_hashes, indent=2) + "\n")

    # Apply precisely the same target delta to the independently pinned current
    # main documents, retaining the current peer records and their source audit.
    milestones, catalogue, receipt = reconstruct(current_documents, base, q["expectedStatusCounts"])
    review = receipt["activeContracts"][ACTION]
    prepared = {path: rendered(value) for path, value in zip(THREE, (milestones, catalogue, receipt))}
    before_storage_hashes = {path: sha(content) for path, content in prepared.items()}
    require(before_storage_hashes == q["expectedBeforeStorageSha256"],
            "Current-base semantic reconstruction differs from reviewed exact expectation")
    require(len(receipt["sourceSha256"]) == q["peerScope"]["sourceFingerprintsAfter"],
            "Unexpected final source inventory")
    (out / "current-base-reconstruction-hashes.json").write_text(json.dumps(before_storage_hashes, indent=2) + "\n")

    clarification = p["storageClarification"]
    require(set(clarification) == {"providerArtifactURL", "binaryReplicaAcceptance"}, "Storage delta expanded")
    require(clarification["providerArtifactURL"] ==
            "https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/artifacts/16311777131",
            "Provider artifact URL changed")
    require(clarification["binaryReplicaAcceptance"] ==
            "not claimed by this receipt; original provider ZIP and durable readable evidence are source-bound",
            "Storage acceptance wording changed")
    require(not set(clarification) & set(receipt[RECORD]), "Storage fields unexpectedly pre-exist")
    receipt[RECORD].update(clarification)
    prepared[THREE[2]] = rendered(receipt)
    after_storage_hashes = {path: sha(content) for path, content in prepared.items()}
    require(after_storage_hashes == q["expectedAfterStorageSha256"],
            "Two-field storage clarification differs from reviewed exact expectation")

    # Read-only semantic assertions supplement the immutable accepted-byte pins.
    for old, new in ((old_milestones, milestones), (old_catalogue, catalogue)):
        require({k: v for k, v in old.items() if k != "nodes"} ==
                {k: v for k, v in new.items() if k != "nodes"}, "Store metadata changed")
        require([n["id"] for n in old["nodes"]] == [n["id"] for n in new["nodes"]], "Node order changed")
        for a, b in zip(old["nodes"], new["nodes"]):
            if a["id"] != ACTION:
                require(a == b, "Peer node changed: " + a["id"])
    for key in old_receipt["activeContracts"]:
        if key != ACTION:
            require(old_receipt["activeContracts"][key] == receipt["activeContracts"][key],
                    "Peer source-review record changed")
    require(review["reviewBasis"][:-1] == old_receipt["activeContracts"][ACTION]["reviewBasis"],
            "Prior review basis dropped")
    old_checks = old_receipt["activeContracts"][ACTION]["sourceChecks"]
    require(review["sourceChecks"][:len(old_checks)] == old_checks, "Prior source checks dropped")
    require(all(receipt["sourceSha256"][path] == digest for path, digest in old_receipt["sourceSha256"].items()),
            "Existing source fingerprint changed")
    archives = {path: sha(raw(path)) for path in ("blueprint/archived.html", "blueprint/bundled.html")}
    require(git("rev-parse", "HEAD") == before and
            git("status", "--porcelain=v1", "--untracked-files=normal") == "", "Checkout changed during preparation")
    for path, content in prepared.items():
        (repo / path).write_bytes(content)

    build = subprocess.run([sys.executable, "blueprint/build.py"], cwd=repo, capture_output=True, text=True)
    (out / "blueprint-build.log").write_text(build.stdout + build.stderr)
    require(build.returncode == 0, "Unchanged normal builder failed; see blueprint-build.log")
    # The current base has an independently proved peer node.  Its new SVG is
    # checked by the unchanged real-commit guard below against the current base:
    # exact status/readiness styling and every frozen geometric/label/edge field.
    require(all(sha(raw(path)) == digest for path, digest in archives.items()), "Archive HTML changed")
    require(git("ls-files", "--others", "--exclude-standard") == "", "Builder created an untracked source file")
    changed = git("diff", "--name-only", "HEAD").splitlines()
    require(sorted(changed) == FIVE, "Replay changed files outside the exact five-file scope: " + repr(changed))
    git("diff", "--check")
    require(sha(raw("blueprint/build.py")) == p["builderSha256"] and sha(guard.read_bytes()) == p["guardSha256"],
            "Builder or guard changed during replay")

    # A reversible local commit supplies the genuine Git candidate checked by the guard.
    # This script never pushes or changes a remote ref.
    git("add", "--", *FIVE)
    git("-c", "user.name=Jain Blueprint Replay", "-c", "user.email=blueprint-replay@localhost",
        "commit", "-m", "Record conditional physical jets on the original continuation families", "--only", "--", *FIVE)
    candidate = git("rev-parse", "HEAD")
    require(git("rev-parse", candidate + "^") == before, "Unexpected local candidate parent")
    require(sorted(git("diff", "--name-only", before, candidate).splitlines()) == FIVE,
            "Local commit scope differs")
    checked = subprocess.run([sys.executable, str(guard), "--repo", str(repo),
        "--base", base, "--candidate", candidate, "--expected-status", "conditional",
        "--report", str(out / "blueprint-scope-final.json")], cwd=repo, capture_output=True, text=True)
    (out / "blueprint-scope-guard.log").write_text(checked.stdout + checked.stderr)
    require(checked.returncode == 0, "Reviewed real-commit scope guard failed; see blueprint-scope-guard.log")
    scope = json.loads((out / "blueprint-scope-final.json").read_text())
    require(scope["scope_check_passed"] and scope["base_commit"] == base and scope["candidate_commit"] == candidate,
            "Scope result identity mismatch")
    files = []
    for path in FIVE:
        content = raw(path)
        files.append({"path": path, "sha256": sha(content), "git_blob_sha": git_blob_sha(content), "bytes": len(content)})
        target_path = out / "candidate" / path
        target_path.parent.mkdir(parents=True, exist_ok=True)
        target_path.write_bytes(content)
    result = {
        "schema": "jain-a822-hosted-blueprint-replay-result-v2",
        "status": "historical-reviewed-bytes-reconstructed-current-peers-preserved-builder-and-real-scope-guard-passed",
        "base_commit": base, "source_commit": before, "candidate_commit": candidate,
        "candidate_tree": git("rev-parse", candidate + "^{tree}"),
        "proof_commit": p["proofCommit"], "readable_evidence_commit": p["readableEvidenceCommit"],
        "payload_git_blob": PAYLOAD_BLOB, "payload_sha256": sha(payload_raw),
        "base_context_git_blob": BASE_CONTEXT_BLOB, "base_context_sha256": sha(context_raw),
        "replay_script_sha256": sha(Path(__file__).read_bytes()),
        "builder_sha256": p["builderSha256"], "guard_sha256": p["guardSha256"],
        "historical_base_commit": p["baseCommit"],
        "accepted_historical_before_storage_sha256": historical_hashes,
        "current_base_before_storage_sha256": before_storage_hashes,
        "current_after_storage_sha256": after_storage_hashes,
        "peer_scope": q["peerScope"],
        "storage_clarification": clarification,
        "files": files, "status_counts": receipt["statusCounts"],
        "new_kernel_check_claimed": False, "binary_replica_claimed": False,
        "network_or_remote_write_performed_by_this_script": False,
        "remaining_parent_gate": "Independently verify the actual integrated project source closure and hosted result, refresh main, then publish the authorized reviewed candidate.",
    }
    (out / "replay-result.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, help="Exact clean integrated source checkout containing current main and proof/readable evidence")
    parser.add_argument("--payload", required=True, help="Exact unchanged historical UTF-8 recipe blob")
    parser.add_argument("--context", required=True, help="Exact reviewed current-base UTF-8 context blob")
    parser.add_argument("--output", required=True, help="Fresh evidence directory outside source checkout")
    main(parser.parse_args())
