#!/usr/bin/env python3
"""Guarded two-action integration after independently authenticated strict acceptance.

Reconstructed after temporary executor loss. This version requires a fresh
independent code review; it does not claim the earlier script's byte identity.
No Git staging, commit, push or merge is performed here.
"""
import argparse
import copy
import datetime as dt
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tempfile
from collections import Counter
from zoneinfo import ZoneInfo

HERE = Path(__file__).resolve().parent
TARGET = "gluing-uniqueness--trine-local-fullness"
OLD = "local-index-gluing--trine-coherent-recovered-index-two"
NEW = "strip-gluing--trine-coherent-class-addition"
ORDINARY = "gluing-uniqueness--local-fullness"
IDS = (TARGET, ORDINARY)
KEY = "nativeCoherentLocalFullness"
SCHEMA = "jain-first.native-local-fullness-hosted-independent-acceptance.v1"
PREFIX = "blueprint/evidence/native-coherent-local-fullness"
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
MANIFEST = "blueprint/atomic/manifest.json"
AUDIT = "blueprint/evidence/complete-source-audit.json"
REFERENCES = "blueprint/math-references.json"
COORDINATION = "blueprint/coordination.md"
BUILD_OUTPUTS = ("blueprint/index.html", "blueprint/dependency_graph.svg", "blueprint/archived.html", "blueprint/bundled.html")
PINS = {
    "before.json": "98e643e8e9e9a0b2197be809199b8098fbe81b62229a0bd07783adaeda9bdc26",
    "nodes.after-validation.json": "a9142673e9bd0b991be4b2e2e2c33808bbf71325f18e78c92c4ddd2bf7254fae",
    "source-audit.after-validation.json": "f211ad0bc6c2821880610542b03aa044e088172e54844354db0a7692bf95ce31",
    "public-inventory.json": "0734f2b5d4cdde4e5558ad6c320e6f0f517ba934d291697c39ddef6d80eee762",
    "stage_frozen_edge.py": "ce3bdb385d0202a6519c6325d8eaa36be696d2a160edd65e702dea9089947f17",
    "patch-plan.json": "df49e4b2eef60c2469dc7892ffde75730fd13648e2db49f21077c54ceaf406fd",
    "contract-review.md": "c396a389c7492656ec108ce7ab7ae01de3ff43b0651292dadaaefd273620f6d1",
    "math-reference-notes.json": "890fc004f6375684d91193f3b1cd58ab99b2082fcb7c103fa58e36defbdc52ea",
    "coordination.after-validation.txt": "25cac1f41df3bd10536ab17525f60c410cb8711357ede913c94fb4c276c02f0d",
}
def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(body):
    return hashlib.sha256(body).hexdigest()

def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def safe_path(name):
    require(isinstance(name, str) and name, "Repository path must be a nonempty string")
    p = PurePosixPath(name)
    require(not p.is_absolute() and str(p) == name and p.parts and
            all(s not in ("", ".", "..", ".git") for s in p.parts),
            "Unsafe repository path: " + name)
    require(not any(c in name for c in ("\x00", "\n", "\r", "\t", "\\")), "Unsafe path characters")
    return str(p)

def file_snapshot(path, *, include_bytes=False, missing_ok=False):
    """Read one regular file without treating a dangling symlink as absence."""
    try:
        descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    except FileNotFoundError:
        require(missing_ok and not os.path.lexists(path), "Missing file: " + str(path))
        return None
    with os.fdopen(descriptor, "rb") as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode), "Non-regular input: " + str(path))
        content_hash = hashlib.sha256()
        blob_hash = hashlib.sha1(("blob " + str(before.st_size) + "\0").encode())
        parts, length = [], 0
        while chunk := stream.read(1024 * 1024):
            content_hash.update(chunk)
            blob_hash.update(chunk)
            length += len(chunk)
            if include_bytes:
                parts.append(chunk)
        after = os.fstat(stream.fileno())
    identity = lambda s: (s.st_dev, s.st_ino, s.st_mode, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    require(length == before.st_size and identity(before) == identity(after) == identity(path.lstat()),
            "File changed during read: " + str(path))
    result = {"sha256": content_hash.hexdigest(), "gitBlobSha1": blob_hash.hexdigest(),
              "bytes": length, "mode": "100755" if before.st_mode & 0o111 else "100644"}
    if include_bytes:
        result["body"] = b"".join(parts)
    return result

def regular_bytes(path, *, missing_ok=False):
    result = file_snapshot(path, include_bytes=True, missing_ok=missing_ok)
    return None if result is None else result["body"]

def action_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    record = {k:v for k,v in node.items() if k not in generated}
    return sha(json.dumps(record, ensure_ascii=False, sort_keys=True).encode())

def git(repo, *args, check=True):
    return subprocess.run(["git", "--no-optional-locks", "-C", str(repo), *args],
                          check=check, capture_output=True)

def git_text(repo, *args):
    return git(repo, *args).stdout.decode().strip()

def immutable(repo, ref):
    require(re.fullmatch(r"[a-f0-9]{40}", ref or ""), "Expected an explicit immutable commit")
    require(git_text(repo, "rev-parse", ref + "^{commit}") == ref, "Commit did not resolve exactly")
    return ref

def tree(repo, ref):
    result = {}
    for entry in git(repo, "ls-tree", "-r", "-z", ref).stdout.split(b"\0"):
        if not entry:
            continue
        description, path = entry.split(b"\t", 1)
        mode, kind, oid = description.decode().split()
        result[path.decode()] = (mode, kind, oid)
    return result

def tracked_snapshot(repo, ref):
    """Bind every tracked builder input to the exact clean committed bytes."""
    result = {}
    for name, (mode, kind, oid) in tree(repo, ref).items():
        safe_path(name)
        require(kind == "blob" and mode in ("100644", "100755"),
                "Unsupported tracked input type: " + name)
        snapshot = file_snapshot(repo / name)
        require(snapshot["gitBlobSha1"] == oid and snapshot["mode"] == mode,
                "Tracked input differs from immutable HEAD: " + name)
        result[name] = snapshot
    return result

def assert_tracked_snapshot(repo, expected, excluded=()):
    excluded = set(excluded)
    for name, snapshot in expected.items():
        if name not in excluded:
            require(file_snapshot(repo / name) == snapshot, "Concurrent tracked input change: " + name)

def git_blobs(repo, ref, paths):
    entries = tree(repo, ref)
    names = sorted(paths)
    for name in names:
        safe_path(name)
        require(name in entries and entries[name][0] == "100644" and entries[name][1] == "blob",
                "Accepted source is not an ordinary tracked file: " + name)
    data = b"".join((entries[n][2] + "\n").encode() for n in names)
    proc = subprocess.run(["git", "-C", str(repo), "cat-file", "--batch"],
                          input=data, capture_output=True, check=True)
    stream = io.BytesIO(proc.stdout)
    out = {}
    for name in names:
        oid, kind, size = stream.readline().decode().strip().split()
        require(oid == entries[name][2] and kind == "blob", "Git batch identity changed")
        body = stream.read(int(size))
        require(len(body) == int(size) and stream.read(1) == b"\n", "Truncated Git blob")
        out[name] = body
    require(stream.read() == b"", "Unconsumed Git batch output")
    return out

def declaration_line(body, name):
    lines = body.decode().splitlines()
    if name.startswith("run_cmd"):
        matches = [i for i,line in enumerate(lines, 1) if line.startswith("run_cmd do")]
    else:
        short = name.split(";", 1)[0].strip().split(".")[-1]
        matches = [i for i,line in enumerate(lines, 1)
                   if (match := re.search(r"\b(?:theorem|lemma|def|structure|abbrev|inductive)\s+"
                                          r"([^\s:({\[]+)", line)) and
                   match.group(1).split(".")[-1] == short]
    require(len(matches) == 1, "Cannot identify one declaration: " + name)
    return matches[0]

def atomic_write(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, temporary = tempfile.mkstemp(prefix=path.name + ".e553-", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(body)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--acceptance", type=Path, required=True)
    parser.add_argument("--expected-acceptance-sha", required=True)
    parser.add_argument("--expected-proof-sha", required=True)
    parser.add_argument("--expected-main-sha", required=True)
    parser.add_argument("--expected-run-id", required=True)
    parser.add_argument("--verifier", type=Path, required=True)
    parser.add_argument("--expected-verifier-sha", required=True)
    parser.add_argument("--provider-helper", type=Path, required=True)
    parser.add_argument("--expected-provider-helper-sha", required=True)
    parser.add_argument("--independent-review", type=Path, required=True)
    parser.add_argument("--expected-independent-review-sha", required=True)
    parser.add_argument("--expected-applier-sha", required=True)
    parser.add_argument("--explanation", type=Path, required=True)
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args()
    repo = args.repo.resolve()
    require(sys.flags.optimize == 0, "The blueprint assertion checks require an unoptimized Python interpreter")
    external_before = {}
    def external_read(path):
        path = path.absolute()
        if path not in external_before:
            external_before[path] = regular_bytes(path)
        return external_before[path]
    self_raw = external_read(Path(__file__).resolve())
    require(sha(self_raw) == args.expected_applier_sha,
            "The reviewed applier changed")
    packet_bytes = {}
    for name, digest in PINS.items():
        packet_bytes[name] = external_read(HERE / name)
        require(sha(packet_bytes[name]) == digest, "Reviewed packet changed: " + name)
    # Execute only the checked source; cached bytecode is not a geometry authority.
    geometry_env = {"__name__": "reviewed_stage_frozen_edge", "__file__": str(HERE / "stage_frozen_edge.py")}
    exec(compile(packet_bytes["stage_frozen_edge.py"], geometry_env["__file__"], "exec"), geometry_env)
    require((geometry_env["TARGET"],geometry_env["OLD"],geometry_env["NEW"]) == (TARGET,OLD,NEW),
            "Geometry helper action scope changed")
    prepare_geometry = geometry_env["prepare"]
    head = immutable(repo, git_text(repo, "rev-parse", "HEAD"))
    proof = immutable(repo, args.expected_proof_sha)
    main_sha = immutable(repo, args.expected_main_sha)
    require(git(repo, "merge-base", "--is-ancestor", main_sha, head, check=False).returncode == 0,
            "Current HEAD does not contain the supplied latest main")
    require(not git_text(repo, "status", "--porcelain", "--untracked-files=no"),
            "Tracked working tree must be clean")
    acceptance_raw = external_read(args.acceptance)
    require(sha(acceptance_raw) == args.expected_acceptance_sha, "Acceptance receipt changed")
    accepted = json.loads(acceptance_raw)
    require(accepted.get("schema") == SCHEMA and accepted.get("status") == "PASS",
            "A genuine independently accepted expanded receipt is required")
    require(accepted["proofSourceCommit"] == proof and str(accepted["runId"]) == args.expected_run_id,
            "Acceptance refers to a different source or run")
    verifier_raw = external_read(args.verifier)
    provider_raw = external_read(args.provider_helper)
    independent_review_raw = external_read(args.independent_review)
    require(sha(verifier_raw) == args.expected_verifier_sha == accepted["acceptorSha256"],
            "Reviewed independent verifier mismatch")
    require(sha(provider_raw) == args.expected_provider_helper_sha ==
            accepted["providerArchiveHelperSha256"], "Reviewed provider/ZIP authenticator mismatch")
    require(sha(independent_review_raw) == args.expected_independent_review_sha and
            args.expected_verifier_sha.encode() in independent_review_raw and
            args.expected_provider_helper_sha.encode() in independent_review_raw,
            "Independent code review does not bind both exact reviewed implementations")
    counts = accepted["validationCounts"]
    required_counts = {"ownedStrictFresh":10, "ownedArtifactPartsRehashed":60, "auditOrigins":9,
                       "auditedRequiredPublicHeads":28, "auditedRequiredTheorems":25,
                       "auditedRequiredDefinitions":3}
    require(all(counts.get(k) == v for k,v in required_counts.items()), "Expanded validation inventory mismatch")
    expected_heads = json.loads(packet_bytes["public-inventory.json"])
    require(accepted["audit"]["requiredPublicHeads"] == expected_heads, "Public owner/kind inventory mismatch")
    summary = accepted["audit"]["summary"]
    require(len(summary["origins"]) == 9 and summary["required_public"] == 28 and
            summary["required_theorems"] == 25 and summary["required_definitions"] == 3 and
            summary["required_inductives"] == 0, "Exhaustive origin audit mismatch")
    require(set(summary["allowed_recursive_axioms"]) == {"propext","Classical.choice","Quot.sound"},
            "Unexpected recursive axiom allowance")
    require({row["module"] for row in summary["origins"]} ==
            {row["module"] for row in expected_heads.values()}, "Actual origin owner inventory differs")
    plan = json.loads(packet_bytes["patch-plan.json"])
    require(accepted["sourceHashes"] == plan["sourceHashes"] and len(accepted["sourceHashes"]) == 10,
            "Accepted sources differ from the full-contract source review")
    expected_strict = {name.removesuffix(".lean").replace("/", "."):digest
                       for name,digest in plan["sourceHashes"].items()}
    strict = accepted["strictChecks"]
    require(isinstance(strict, list) and len(strict) == 10 and
            {row["module"] for row in strict} == set(expected_strict),
            "Fresh strict receipt module inventory differs")
    for row in strict:
        require(row["sourceSha256"] == expected_strict[row["module"]] and
                type(row["exitCode"]) is int and row["exitCode"] == 0 and
                row["warningAsError"] is True and row["sameRun"] is True,
                "Target is not the exact same-run strict source: " + row["module"])
    boundary = {}
    for mapping in (accepted["projectSourceSha256"], accepted["rootConfigSha256"], accepted["sourceHashes"]):
        for name, digest in mapping.items():
            safe_path(name)
            require(re.fullmatch(r"[0-9a-f]{64}", digest or ""), "Invalid accepted fingerprint")
            require(name not in boundary or boundary[name] == digest, "Conflicting accepted source maps")
            boundary[name] = digest
    for ref in (proof, head):
        for name, body in git_blobs(repo, ref, boundary).items():
            require(sha(body) == boundary[name], "Accepted immutable source boundary changed: " + name)
    for name, digest in boundary.items():
        require(file_snapshot(repo / name)["sha256"] == digest,
                "Accepted working source boundary changed: " + name)
    index_path = Path(git_text(repo, "rev-parse", "--path-format=absolute", "--git-path", "index"))
    index_before = file_snapshot(index_path)
    require(git(repo, "diff", "--cached", "--quiet", head, check=False).returncode == 0,
            "Git index differs from the clean integration head")
    tracked_before = tracked_snapshot(repo, head)
    require(git_text(repo, "rev-parse", "HEAD") == head and file_snapshot(index_path) == index_before,
            "HEAD or index changed while snapshotting tracked inputs")
    print("Verified expanded acceptance and complete immutable/current source boundary.", flush=True)

    original = {}
    def read(name):
        safe_path(name)
        if name not in original:
            require(name in tracked_before, "Missing tracked builder input: " + name)
            original[name] = regular_bytes(repo / name)
            require(sha(original[name]) == tracked_before[name]["sha256"],
                    "Tracked input changed before read: " + name)
        return original[name]
    def obj(name):
        return json.loads(read(name))
    before = json.loads(packet_bytes["before.json"])
    proposal = json.loads(packet_bytes["nodes.after-validation.json"])
    proposal = {n["id"]:n for n in proposal}
    require(set(proposal) == set(IDS), "Unexpected proposed action")
    source_reviews = json.loads(packet_bytes["source-audit.after-validation.json"])
    milestones, catalogue, manifest, audit, references = [
        obj(name) for name in (MILESTONES,CATALOGUE,MANIFEST,AUDIT,REFERENCES)]
    current = {n["id"]:n for n in milestones["nodes"]}
    before_nodes = {n["id"]:n for n in before["nodes"]}
    for key in IDS:
        require(action_digest(current[key]) == action_digest(before_nodes[key]), "Owned action contract changed: " + key)
        require(references["nodes"][key] == before["mathReferenceRecords"][key], "Owned mathematical reference changed")
        require(source_reviews[key]["nodeSha256"] == action_digest(proposal[key]), "Staged review contract mismatch")
        allowed = {"status","files","evidence","conditionalOn"} | ({"needs"} if key == TARGET else set())
        require({k:v for k,v in current[key].items() if k not in allowed} ==
                {k:v for k,v in proposal[key].items() if k not in allowed},
                "Proposal changes a statement, assumption, witness or title")
    needs = list(current[TARGET]["needs"])
    require(needs.count(OLD) == 1 and NEW not in needs, "Trine dependency drift")
    needs[needs.index(OLD)] = NEW
    require(proposal[TARGET]["needs"] == needs, "Extra trine dependency change")
    require(proposal[ORDINARY]["needs"] == current[ORDINARY]["needs"], "Ordinary dependencies changed")
    theorem_hypotheses = copy.deepcopy(plan["theoremHypotheses"])
    final_nodes = copy.deepcopy(proposal)
    for key in IDS:
        all_inputs = list(plan["conditionalInputs"][key])
        conditions = copy.deepcopy(proposal[key]["conditionalOn"])
        require([condition["node"] for condition in conditions] == all_inputs and
                conditions == theorem_hypotheses[key], "Reviewed material hypotheses changed")
        require(set(all_inputs) <= set(proposal[key]["needs"]), "Condition outside actual dependencies")
        for dep in set(proposal[key]["needs"]) - set(all_inputs):
            require(current[dep]["status"] == "proved", "Previously proved direct input regressed: " + dep)
        remaining = [condition for condition in conditions
                     if current[condition["node"]]["status"] != "proved"]
        require(remaining, "All prerequisites proved: separate full-status review required")
        final_nodes[key]["conditionalOn"] = remaining
        final_nodes[key]["evidence"] += " Readable scope and proof review: evidence/native-coherent-local-fullness.md."
    explanation = external_read(args.explanation)
    require(b"PENDING" not in explanation and proof.encode() in explanation and args.expected_run_id.encode() in explanation,
            "Readable evidence is incomplete or bound to a different proof")
    new_milestones = copy.deepcopy(milestones)
    new_milestones["nodes"] = [final_nodes.get(n["id"], n) for n in new_milestones["nodes"]]
    new_catalogue = copy.deepcopy(catalogue)
    for n in new_catalogue["nodes"]:
        if n["id"] in IDS:
            require(n == current[n["id"]], "Catalogue/active action disagreement")
    new_catalogue["nodes"] = [final_nodes.get(n["id"], n) for n in new_catalogue["nodes"]]
    note_patch = json.loads(packet_bytes["math-reference-notes.json"])
    require(set(note_patch["notes"]) == set(IDS), "Extra mathematical reference patch")
    new_references = copy.deepcopy(references)
    for key in IDS:
        note = note_patch["notes"][key]
        require(note.startswith("Conditional:"), "Stale reference status")
        new_references["nodes"][key]["note"] = note

    reason = ("Owner-authorized paper-facing formalization with commit, push and merge: replace only the trine "
              "local-fullness incoming erased-index edge by coherent class addition, retaining the actual spatial "
              "native-index witness. Preserve every node and unrelated edge path; ordinary dependencies stay unchanged.")
    geometry, layout_receipt = prepare_geometry(repo, reason)
    require(set(layout_receipt["beforeSha256"]) ==
            {"frozen.json","frozen_layout.json","frozen.lock.json","layout_areas.json"},
            "Geometry before-input inventory differs")
    for name,digest in layout_receipt["beforeSha256"].items():
        require(sha(read("blueprint/" + name)) == digest,
                "Geometry input changed between preparation and snapshot: " + name)
    review = packet_bytes["contract-review.md"]
    require(b"localFullness" in review and b"base" in review, "Missing full-contract source review")
    date = dt.datetime.now(ZoneInfo("Europe/Berlin")).date().isoformat()
    names = {"evidence":PREFIX+".json", "acceptance":PREFIX+"-acceptance.json",
             "review":PREFIX+"-review.md", "history":PREFIX+"-before.json",
             "layout":PREFIX+"-layout-transition.json", "explanation":PREFIX+".md",
             "verifier":PREFIX+"/accept_native_local_fullness_hosted.py",
             "providerHelper":PREFIX+"/recovery_provider_archive.py",
             "independentReview":PREFIX+"/independent-code-review.md"}
    history = {"date":date,"baseMain":main_sha,"integrationHead":head,
               "nodes":[current[k] for k in IDS],
               "activeContracts":{k:audit["activeContracts"][k] for k in IDS},
               "mathReferenceRecords":{k:references["nodes"][k] for k in IDS},
               "frozenLock":obj("blueprint/frozen.lock.json")}
    coordination = read(COORDINATION).decode()
    paragraphs = [p for p in coordination.split("\n\n") if "session " + chr(96) + "e553" + chr(96) in p]
    require(len(paragraphs) == 1 and all(k in paragraphs[0] for k in IDS) and
            "codex/coherent-native-local-fullness-20261206-e553" in paragraphs[0],
            "Cannot identify one owned coordination paragraph")
    own_before = paragraphs[0]
    own_after = packet_bytes["coordination.after-validation.txt"].decode().strip()
    require("claims RELEASED" in own_after and all(k in own_after for k in IDS), "Invalid release paragraph")
    own_after += f" Accepted immutable proof {proof}; hosted run {args.expected_run_id}."
    new_coordination = coordination.replace(own_before, own_after, 1)
    require(new_coordination.replace(own_after, own_before, 1) == coordination, "Unrelated coordination changed")
    history["coordinationParagraph"] = own_before
    source_checks = {}
    for key in IDS:
        checks = copy.deepcopy(source_reviews[key]["sourceChecks"])
        for check in checks:
            name = check["path"]
            require(name in boundary, "Source review lies outside accepted closure: " + name)
            require(check["sourceSha256"] == boundary[name],
                    "Reviewed source fingerprint differs from accepted closure: " + name)
            body = read(name)
            require(sha(body) == boundary[name], "Reviewed source changed")
            check["sourceSha256"] = boundary[name]
            check["line"] = declaration_line(body, check["declaration"])
            if name in audit["sourceSha256"]:
                require(audit["sourceSha256"][name] == boundary[name], "Unrelated source-audit hash drift")
        source_checks[key] = checks

    integration = {
        "date":date,"baseMain":main_sha,"proofSourceCommit":proof,"actions":list(IDS),
        "statusChanges":{k:"open -> conditional" for k in IDS},
        "conditionalOn":{k:final_nodes[k]["conditionalOn"] for k in IDS},
        "theoremHypotheses":theorem_hypotheses,
        "evidence":names["evidence"].removeprefix("blueprint/"),
        "independentAcceptance":names["acceptance"].removeprefix("blueprint/"),
        "independentAcceptanceSha256":sha(acceptance_raw),
        "compilerRun":str(accepted["runId"]),"providerArtifactSha256":accepted["artifactSha256"],
        "sourceSha256":accepted["sourceHashes"],"validationCounts":counts,
        "sourceReview":names["review"].removeprefix("blueprint/"),"sourceReviewSha256":sha(review),
        "readableEvidence":names["explanation"].removeprefix("blueprint/"),"readableEvidenceSha256":sha(explanation),
        "independentVerifier":names["verifier"].removeprefix("blueprint/"),
        "independentVerifierSha256":sha(verifier_raw),
        "providerArchiveHelper":names["providerHelper"].removeprefix("blueprint/"),
        "providerArchiveHelperSha256":sha(provider_raw),
        "independentCodeReview":names["independentReview"].removeprefix("blueprint/"),
        "independentCodeReviewSha256":sha(independent_review_raw),
        "layoutTransition":names["layout"].removeprefix("blueprint/"),
        "dependencyCorrection":{"target":TARGET,"remove":OLD,"add":NEW,
                                "ordinaryDependenciesUnchanged":True,
                                "recoveredIndexActionAndCollarConsumerPreserved":True},
        "mathReferenceNotes":{"path":REFERENCES,"actions":list(IDS),"contextAndCitationIdsUnchanged":True},
        "reconstruction":{"previousApplierSha256":"08ececfdf58e22f4c61c60d22b08e109a8d02bb64bb754ac19f306544ed528f6",
                          "previousApplierLost":True,"currentApplierSha256":sha(self_raw),
                          "geometryHelperSha256":PINS["stage_frozen_edge.py"],
                          "exactRecoveredPacket":{k:v for k,v in PINS.items() if k in ("before.json","nodes.after-validation.json")},
                          "reviewedSourceAuditSha256":PINS["source-audit.after-validation.json"],
                          "reviewedPacketHashes":PINS}
    }
    evidence = {**copy.deepcopy(integration),"schema":"jain-first.native-coherent-local-fullness.v2-recovered",
                "state":"accepted","publicationAllowed":True,"sourceChecks":source_checks,
                "validationScope":accepted["validationScope"],"actualOriginAudit":accepted["audit"],
                "providerRunUrl":"https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/"+str(accepted["runId"]),
                "acceptorSha256":accepted["acceptorSha256"],
                "providerArchiveHelperSha256":accepted["providerArchiveHelperSha256"]}
    own_files = {names["evidence"]:encode(evidence),names["acceptance"]:acceptance_raw,names["review"]:review,
                 names["history"]:encode(history),names["layout"]:encode(layout_receipt),
                 names["explanation"]:explanation,names["verifier"]:verifier_raw,
                 names["providerHelper"]:provider_raw,names["independentReview"]:independent_review_raw}
    new_audit = copy.deepcopy(audit)
    require(KEY not in new_audit and KEY not in manifest and
            KEY not in catalogue.get("sourceEvidence", {}), "Own integration already exists")
    integration["evidenceSha256"] = sha(own_files[names["evidence"]])
    new_audit[KEY] = integration
    for key in IDS:
        previous = new_audit["activeContracts"][key]
        require(previous["nodeSha256"] == action_digest(current[key]), "Existing source audit drift")
        refreshed = copy.deepcopy(previous)
        refreshed["nodeSha256"] = action_digest(final_nodes[key])
        refreshed["reviewBasis"] = list(dict.fromkeys([*previous["reviewBasis"],KEY]))
        refreshed["sourceChecks"] = source_checks[key]
        new_audit["activeContracts"][key] = refreshed
    for checks in source_checks.values():
        for check in checks:
            new_audit["sourceSha256"][check["path"]] = check["sourceSha256"]
    for name, digest in accepted["sourceHashes"].items():
        require(name not in new_audit["sourceSha256"] or new_audit["sourceSha256"][name] == digest,
                "Existing proof fingerprint would be replaced")
        new_audit["sourceSha256"][name] = digest
    for name, body in own_files.items():
        require(name not in audit["sourceSha256"] and not os.path.lexists(repo/name),
                "Evidence destination already exists")
        new_audit["sourceSha256"][name] = sha(body)
    new_audit["statusCounts"] = dict(Counter(n["status"] for n in new_milestones["nodes"]))
    new_audit["activeNodeCount"] = len(new_milestones["nodes"])
    new_audit["activeEdgeCount"] = sum(len(n["needs"]) for n in new_milestones["nodes"])
    packet = copy.deepcopy(plan["appendOnlySourceEvidence"]["value"])
    packet["date"] = date
    packet["evidenceSha256"] = integration["evidenceSha256"]
    require({r["path"]:r["sourceSha256"] for r in packet["records"]} == accepted["sourceHashes"],
            "Source-evidence inventory differs")
    new_catalogue.setdefault("sourceEvidence", {})[KEY] = packet
    new_manifest = copy.deepcopy(manifest)
    new_manifest[KEY] = {**copy.deepcopy(integration),"addedActions":[],"retiredActions":[],
                         "arrowsAdded":1,"arrowsRemoved":1,
                         "statementsAssumptionsWitnessesTitlesAndNodeGeometryUnchanged":True,
                         "previousRecords":names["history"].removeprefix("blueprint/")}
    # Full semantic preservation checks for every unrelated record.
    for old_document, new_document in ((milestones,new_milestones),(catalogue,new_catalogue)):
        require([n for n in old_document["nodes"] if n["id"] not in IDS] ==
                [n for n in new_document["nodes"] if n["id"] not in IDS], "Unrelated action changed")
    require({k:v for k,v in audit["activeContracts"].items() if k not in IDS} ==
            {k:v for k,v in new_audit["activeContracts"].items() if k not in IDS}, "Unrelated source review changed")
    restored_refs = copy.deepcopy(new_references)
    for key in IDS:
        restored_refs["nodes"][key] = references["nodes"][key]
    require(restored_refs == references, "Unrelated mathematical reference changed")
    require({k:v for k,v in new_manifest.items() if k != KEY} == manifest, "Unrelated manifest changed")
    require({k:v for k,v in new_catalogue.get("sourceEvidence",{}).items() if k != KEY} ==
            catalogue.get("sourceEvidence",{}), "Unrelated source evidence changed")
    writes = {MILESTONES:encode(new_milestones),CATALOGUE:encode(new_catalogue),
              MANIFEST:encode(new_manifest),AUDIT:encode(new_audit),
              REFERENCES:encode(new_references),COORDINATION:new_coordination.encode(),**own_files,**geometry}
    destinations_before = {}
    for name in (*writes,*BUILD_OUTPUTS):
        safe_path(name)
        require((repo/name).resolve().is_relative_to(repo), "Destination escapes the repository: " + name)
        body = regular_bytes(repo/name, missing_ok=True)
        if name in own_files:
            require(body is None, "A new evidence destination appeared: " + name)
        else:
            require(body == read(name), "Destination changed while preparing: " + name)
        destinations_before[name] = body
    work = Path(tempfile.mkdtemp(prefix="jain-e5530fb44322-metadata-"))
    for name, body in writes.items():
        p = work/"prepared"/name
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(body)
    # Keep exact old generated outputs for manual recovery; their post-build bytes
    # cannot safely be attributed to this process if a concurrent writer raced us.
    for name, body in destinations_before.items():
        if body is not None:
            p = work/"before"/name
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_bytes(body)
    prepared = {"mode":"prepared","head":head,"baseMain":main_sha,"proof":proof,
                "receiptSha256":sha(acceptance_raw),"writes":{n:sha(b) for n,b in writes.items()},
                "conditionalOn":integration["conditionalOn"],"layout":layout_receipt,"work":str(work),
                "trackedInputCount":len(tracked_before),
                "trackedInputSnapshotSha256":sha(encode(tracked_before)),
                "indexSnapshot":index_before,
                "destinationsBefore":{n:(None if b is None else sha(b)) for n,b in destinations_before.items()},
                "rollbackPolicy":"Exact-byte CAS rollback of our known writes only. Changed generated outputs are left untouched on failure, with exact old backups and current fingerprints for manual review."}
    (work/"transaction.json").write_bytes(encode(prepared))
    (work/"tracked-inputs-before.json").write_bytes(encode(tracked_before))
    print(json.dumps(prepared,ensure_ascii=False),flush=True)
    if not args.apply:
        return
    require(git_text(repo,"rev-parse","HEAD") == head, "HEAD moved before transaction")
    require(file_snapshot(index_path) == index_before, "Git index changed before transaction")
    require(not git_text(repo,"status","--porcelain","--untracked-files=no"), "Tracked tree changed before transaction")
    assert_tracked_snapshot(repo, tracked_before)
    for name, body in original.items():
        require(regular_bytes(repo/name) == body, "Concurrent input change: "+name)
    for name, body in destinations_before.items():
        require(regular_bytes(repo/name, missing_ok=True) == body, "Concurrent destination change: "+name)
    for path, body in external_before.items():
        require(regular_bytes(path) == body, "Reviewed external input changed: " + str(path))
    require(git_text(repo,"rev-parse","HEAD") == head and file_snapshot(index_path) == index_before,
            "HEAD or index moved during final pre-write checks")
    written = {}
    try:
        for name, body in writes.items():
            atomic_write(repo/name,body)
            written[name] = body
        # The actual repository builder is mandatory. No layout regeneration flag.
        with (work/"build.log").open("wb") as log:
            result = subprocess.run([sys.executable,"blueprint/build.py"],cwd=repo,stdout=log,stderr=subprocess.STDOUT)
        require(result.returncode == 0, "Actual blueprint builder failed; see "+str(work/"build.log"))
        require(git_text(repo,"rev-parse","HEAD") == head, "HEAD changed during builder")
        require(file_snapshot(index_path) == index_before, "Git index changed during builder")
        assert_tracked_snapshot(repo, tracked_before, excluded=(*writes,*BUILD_OUTPUTS))
        for name, digest in boundary.items():
            require(file_snapshot(repo/name)["sha256"] == digest,
                    "Accepted working source boundary changed during builder: " + name)
        for name, body in original.items():
            if name not in writes and name not in BUILD_OUTPUTS:
                require(regular_bytes(repo/name) == body, "Read input changed during builder: " + name)
        for path, body in external_before.items():
            require(regular_bytes(path) == body, "Reviewed external input changed during builder: " + str(path))
        changed = {n.decode() for n in git(repo,"diff","HEAD","--name-only","-z").stdout.split(b"\0") if n}
        require(changed <= set(writes)|set(BUILD_OUTPUTS), "Unexpected tracked change during builder")
        for name, body in writes.items():
            require(regular_bytes(repo/name) == body, "Builder or concurrent work changed owned inputs")
        output_hashes = {n:file_snapshot(repo/n)["sha256"] for n in BUILD_OUTPUTS}
        require(git_text(repo,"rev-parse","HEAD") == head and file_snapshot(index_path) == index_before,
                "HEAD or index changed during final transaction verification")
        result = {**prepared,"mode":"applied","buildLog":str(work/"build.log"),
                  "outputSha256":output_hashes,"trackedChanged":sorted(changed),
                  "publicationReview":"Root must inspect generated diffs/rendered data before committing or publishing."}
        (work/"result.json").write_bytes(encode(result))
        print(json.dumps({"applied":str(work),"trackedChanged":sorted(changed)},ensure_ascii=False))
    except BaseException:
        conflicts = []
        for name, expected in reversed(list(written.items())):
            p = repo/name
            try:
                current_bytes = regular_bytes(p, missing_ok=True)
            except (OSError, RuntimeError):
                conflicts.append(name)
                continue
            if current_bytes != expected:
                conflicts.append(name)
                continue
            old = destinations_before[name]
            if old is None:
                p.unlink()
            else:
                atomic_write(p,old)
        generated = {}
        for name in BUILD_OUTPUTS:
            before_hash = None if destinations_before[name] is None else sha(destinations_before[name])
            try:
                current_snapshot = file_snapshot(repo/name, missing_ok=True)
                current_hash = None if current_snapshot is None else current_snapshot["sha256"]
                if current_hash != before_hash:
                    generated[name] = {"beforeSha256":before_hash,"current":current_snapshot,
                                       "oldBackup":str(work/"before"/name)}
            except (OSError, RuntimeError) as error:
                generated[name] = {"beforeSha256":before_hash,"currentReadError":str(error),
                                   "oldBackup":str(work/"before"/name)}
        (work/"rollback.json").write_bytes(encode({
            "concurrentConflictsLeftUntouched":conflicts,
            "generatedOutputsLeftForManualReview":generated,
            "generatedOutputsAutomaticallyRestored":False,
            "publicationAllowed":False}))
        raise

if __name__ == "__main__":
    main()

