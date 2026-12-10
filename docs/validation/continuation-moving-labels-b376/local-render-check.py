#!/usr/bin/env python3
"""Render the accepted B376 action locally with its reviewed preservation checks.

This script performs no remote writes and records no hosted execution claim.
The unchanged repository blueprint/build.py is the only renderer invoked.
"""
import argparse
import collections
import hashlib
import importlib.util
import json
import os
import platform
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import xml.etree.ElementTree as ET

REPOSITORY = "gexahedron/unit-vector-flows-lean"
ACTION = "capped-weights--continuation-moving-track-labels"
PROOF = "863f809080d7226119f55e3000227c1b39029333"
PRODUCER = {"repository": REPOSITORY,
    "workflow_source_commit": "7bb4aecb9016d477abb8d6e92aa46e7f5560d845",
    "run_id": 48449671876, "attempt": 1}
NEEDS = ["continuation-data", "continuation-analysis--parameter-data",
    "lower-cylinder-weight", "cylindrical-test-curves--selected-comparison-endpoints"]
CONDITION = {"node": "continuation-analysis--parameter-data",
    "hypothesis": "The original required relative continuation homotopies are supplied with the same retained comparison families Kfirst and Ksecond, their selected base parameters, original positive weight, complete ordered endpoints and moving tracks. The coefficient attachment uses the literal selectedData hQ W Kfirst Ksecond bfirst bsecond T c and its original lowerTrack at each supplied T and c; it does not construct or replace that relative family."}
ROOTS = [
    "JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry",
    "JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView",
    "JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract",
    "JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Audit"]
OWNED = dict(zip((x.replace(".", "/") + ".lean" for x in ROOTS), [
    "8019ed199f8f5f49b4eb74437c059a7916db884a4e8fe40f57f7c04bc18efc57",
    "f2ab5454e3ba4d4613b1cb67be76ff3cab2abcc18cad9a5065b885c62708c672",
    "8b9248244b0c6eb111b0139de2d8b69837e560ea7779d0a8ced96509fd867b09",
    "9be5b32cb5012c37be4a45549dc8821e8ffa99da02300d5deeee9d3c9c4e324a"]))
OUTPUTS = ["blueprint/index.html", "blueprint/dependency_graph.svg",
    "blueprint/archived.html", "blueprint/bundled.html"]
METADATA = ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json"]
RECEIPT = "blueprint/evidence/continuation-moving-labels-b376-review/rendered-integration.json"
LOCKED = ["blueprint/build.py", "blueprint/frozen.json", "blueprint/frozen.lock.json",
    "blueprint/frozen_layout.json", "blueprint/layout_areas.json", "blueprint/template.html",
    "blueprint/math-references.json", "blueprint/atomic/manifest.json",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/lean/ci.py",
    "tools/lean/lean_gate.py", "AGENTS.md"]
BUILDER_SHA256 = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
SCOPE = {"action": ACTION, "resulting_status": "conditional", "needs": NEEDS,
    "conditionalOn": [CONDITION], "constructs_relative_family": False,
    "whole_conjecture_proved": False}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--repo", required=True, type=Path)
parser.add_argument("--binding", required=True, type=Path)
parser.add_argument("--binding-sha256", required=True)
parser.add_argument("--source-sha256", required=True)
args = parser.parse_args()
root = args.repo.resolve(strict=True)
binding_path = args.binding.resolve(strict=True)
script_path = Path(__file__).resolve(strict=True)

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()

def git(*args):
    return subprocess.check_output(["git", *args], cwd=root)

def safe_path(name):
    require(isinstance(name, str) and name and "\n" not in name and "\0" not in name,
        "Invalid repository path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and p.as_posix() == name,
        "Noncanonical repository path")
    return root / name

def read(name):
    p = safe_path(name)
    require(not p.is_symlink() and p.resolve().is_relative_to(root) and p.is_file(),
        "Expected a regular repository file: " + name)
    return p.read_bytes()

def js(raw):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, "Duplicate JSON key")
            out[key] = value
        return out
    def reject(value):
        raise ValueError("Non-finite JSON constant")
    return json.loads(raw, object_pairs_hook=unique, parse_constant=reject)

def pinned(record):
    require(set(record) == {"path", "sha256"} and re.fullmatch(r"[0-9a-f]{64}", record["sha256"] or ""),
        "Pending or invalid public file pin")
    raw = read(record["path"])
    require(sha(raw) == record["sha256"], "Public file hash mismatch: " + record["path"])
    return raw

def file_record(name, mode="100644"):
    p = safe_path(name)
    info = p.lstat()
    if mode == "120000":
        require(stat.S_ISLNK(info.st_mode), "Tracked symlink mode changed")
        data = os.fsencode(os.readlink(p))
        size, stream, blocks = len(data), None, (data,)
    else:
        require(mode in {"100644", "100755"} and stat.S_ISREG(info.st_mode),
            "Tracked file mode changed")
        require(("100755" if info.st_mode & 0o111 else "100644") == mode,
            "Tracked executable mode changed")
        size, stream = info.st_size, p.open("rb")
        blocks = iter(lambda: stream.read(1024 * 1024), b"")
    h = hashlib.sha256()
    blob = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    count = 0
    try:
        for block in blocks:
            count += len(block)
            h.update(block)
            blob.update(block)
    finally:
        if stream is not None:
            stream.close()
    require(count == size, "File changed while hashing")
    return {"bytes": size, "sha256": h.hexdigest(), "git_blob_sha1": blob.hexdigest(), "mode": mode}

def inventory():
    skipped = {r[2:].decode() for r in git("ls-files", "-v", "-z").split(b"\0") if r[:1] == b"S"}
    rows = {}
    for line in git("ls-files", "--stage", "-z").split(b"\0"):
        if not line:
            continue
        header, raw_path = line.split(b"\t", 1)
        mode, oid, stage = header.decode().split()
        name = raw_path.decode()
        require(stage == "0", "Unmerged input")
        if name in OUTPUTS:
            continue
        p = safe_path(name)
        if name in skipped and not p.exists() and not p.is_symlink():
            rows[name] = {"sparse_omitted": True, "git_blob_sha1": oid, "mode": mode}
            continue
        record = file_record(name, mode)
        require(record["git_blob_sha1"] == oid, "Input differs from its Git blob: " + name)
        rows[name] = record
    return rows

def changes(base, head):
    rows = []
    for line in git("diff", "--no-renames", "--name-status", base, head).decode().splitlines():
        status, name = line.split("\t")
        require(status in {"A", "M"}, "Unexpected deletion, type change or rename")
        rows.append((status, name))
    return rows

def proof_inputs(commit):
    rows = {}
    controls = {"lean-toolchain", "lakefile.toml", "lake-manifest.json",
        "tools/lean/ci.py", "tools/lean/lean_gate.py"}
    for line in git("ls-tree", "-r", "-z", commit).split(b"\0"):
        if not line:
            continue
        header, raw_path = line.split(b"\t", 1)
        mode, kind, oid = header.decode().split()
        name = raw_path.decode()
        if (name.endswith(".lean") and (name.startswith("JainFirst/") or name == "JainFirst.lean")) or name in controls:
            require(kind == "blob", "Unexpected proof source tree entry")
            rows[name] = {"git_blob_sha1": oid, "mode": mode}
    require(controls <= rows.keys() and set(OWNED) <= rows.keys(), "Incomplete proof-source inventory")
    return rows

def source_guard(head):
    require(git("rev-parse", "HEAD").decode().strip() == head, "Source HEAD moved")
    subprocess.run(["git", "diff", "--cached", "--quiet", "HEAD"], cwd=root, check=True)

head = git("rev-parse", "HEAD").decode().strip()
source_guard(head)
require(binding_path.is_file() and script_path.is_file(), "Missing local binding or verifier")
binding_raw = binding_path.read_bytes()
require(all(re.fullmatch(r"[0-9a-f]{64}", value or "")
    for value in (args.binding_sha256, args.source_sha256)), "Missing reviewed local source pins")
require(sha(binding_raw) == args.binding_sha256, "Binding hash mismatch")
require(sha(script_path.read_bytes()) == args.source_sha256, "Local verifier source hash mismatch")
b = js(binding_raw)
require(b["schema"] == "continuation-moving-labels-b376-local-render-binding/v1"
    and b["status"] == "ready" and b["repository"] == REPOSITORY
    and b["execution"] == "local-workspace" and b["proof_source_commit"] == PROOF,
    "Pending or wrong local render binding")
require(pinned(b["renderer_source"]) == script_path.read_bytes(),
    "Local verifier is not the exact source pinned in the candidate")
base, candidate = b["integration_base_commit"], b["candidate_commit"]
require(all(isinstance(x, str) and re.fullmatch(r"[0-9a-f]{40}", x) for x in (base, candidate)),
    "Pending integration source pins")
require(head == candidate, "The local checkout is not the exact reviewed candidate")
subprocess.run(["git", "merge-base", "--is-ancestor", base, candidate], cwd=root, check=True)
expected_changes = [("A", p) for p in b["expected_candidate_added_paths"]]
expected_changes += [("M", p) for p in b["expected_candidate_modified_paths"]]
require(sorted(changes(base, candidate)) == sorted(expected_changes),
    "Candidate differs from its complete reviewed changed-file allowlist")
require(all(p not in OUTPUTS for _, p in expected_changes), "Candidate pre-edited generated output")
for path in LOCKED:
    require(git("rev-parse", base + ":" + path) == git("rev-parse", head + ":" + path),
        "Protected builder, layout or control changed: " + path)
require(sha(read("blueprint/build.py")) == BUILDER_SHA256, "Unreviewed normal builder")
PROOF_INPUT_SCOPE = "Every project Lean source already present at proof863f, plus its three locked package/compiler configurations and common ci.py/lean_gate.py controls; a conservative superset of the actual compiled import cone. New peer modules are allowed. Any future changed existing file requires relevance review, never restoration over a peer edit."
require(b["proof_input_scope"] == PROOF_INPUT_SCOPE, "Wrong reviewed source-compatibility scope")
proof_sources, current_sources = proof_inputs(PROOF), proof_inputs(head)
require(all(current_sources.get(p) == row for p, row in proof_sources.items()),
    "An existing proof-source dependency or locked configuration changed")
proof_sources_digest = sha(encoded(proof_sources))
require(b["proof_input_inventory_sha256"] == proof_sources_digest,
    "Source compatibility inventory differs from the independent binding")
for path, digest in OWNED.items():
    require(sha(read(path)) == digest and sha(git("show", PROOF + ":" + path)) == digest,
        "Owned proof bytes differ from accepted source")
require(set(b["candidate_metadata_sha256"]) == set(METADATA), "Wrong candidate metadata scope")
for path, digest in b["candidate_metadata_sha256"].items():
    require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest)
        and sha(read(path)) == digest, "Pending or changed candidate metadata")

audit = js(read(METADATA[2]))
catalogue = js(read(METADATA[1]))
atomic = js(read("blueprint/atomic/manifest.json"))
required_paths = set(audit["sourceSha256"])
required_paths.update(r["path"] for packet in catalogue.get("sourceEvidence", {}).values()
    for r in packet.get("records", []))
required_paths.update("blueprint/" + p for p in atomic["preserved"])
for name in ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/atomic/before-milestones.json", "blueprint/archived.json",
        "blueprint/pruning/catalogue.json"):
    required_paths.update(p for n in js(read(name))["nodes"] for p in n["files"])
required_paths.update([b["acceptance_record"]["path"], b["accepted_report"]["path"],
    b["source_compatibility_review"]["path"]])
required_paths.update(r["path"] for r in b["independent_reviews"].values())
evidence_paths = sorted(p for p in required_paths if p.startswith("blueprint/evidence/"))
for path in evidence_paths:
    safe_path(path)
    require(not any(c in path for c in "*?[]\\!"), "Unsafe sparse literal")
    subprocess.run(["git", "cat-file", "-e", head + ":" + path], cwd=root, check=True)
sparse = subprocess.run(["git", "config", "--bool", "core.sparseCheckout"],
    cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
require(sparse.returncode in {0, 1}, "Could not inspect sparse checkout state")
if sparse.stdout.strip() == b"true":
    subprocess.run(["git", "sparse-checkout", "add", "--stdin"], cwd=root,
        input="".join("/" + p + "\n" for p in evidence_paths).encode(), check=True)
for path in required_paths:
    read(path)

accepted = js(pinned(b["acceptance_record"]))
require(accepted["schema"] == "continuation-moving-labels-b376-publication-acceptance/v1"
    and accepted["status"] == "accepted" and accepted["acceptance"] is True
    and accepted["proof_source_commit"] == PROOF and accepted["producer"] == PRODUCER
    and accepted["scope"] == SCOPE, "No genuine accepted conditional-action record")
artifact = b["accepted_artifact"]
require(set(artifact) == {"id", "name", "bytes", "sha256"}
    and type(artifact["id"]) is int and artifact["id"] > 0
    and artifact["name"] == "lean-checkpoint-1"
    and type(artifact["bytes"]) is int and artifact["bytes"] > 0
    and re.fullmatch(r"[0-9a-f]{64}", artifact["sha256"] or ""),
    "Pending provider artifact identity")
require(accepted["artifact"] == artifact and accepted["report"] == b["accepted_report"],
    "Acceptance does not bind the reviewed original artifact and durable complete report")
report_raw = pinned(b["accepted_report"])
require(len(report_raw) <= 2 * 1024**2, "Complete public report exceeds its receiver bound")
report = js(report_raw)
require(report["schema"] == "jain-b376-native-hosted-report/v1"
    and report["stage"] == "report-only" and report["accepted"] is False
    and report["publication_authorized"] is False and report["action"] == ACTION
    and report["action_status"] == "Open",
    "The report must retain its original report-only, non-accepting semantics")
rp = report["producer"]
require(rp["repository"] == REPOSITORY and rp["proof_commit"] == PROOF
    and rp["proof_tree"] == "d08bf340cd781cc349c67dfc94599eddb42b4925"
    and rp["workflow_commit"] == PRODUCER["workflow_source_commit"]
    and rp["workflow_path"] == ".github/workflows/lean-b376-explicit-cache-check.yml"
    and rp["workflow_sha256"] == "b6265dc93fcecf06c008f1f80343eb14a385b027d84dda21adcd053baf39c696"
    and rp["run_id"] == PRODUCER["run_id"] and rp["run_attempt"] == PRODUCER["attempt"]
    and rp["job_id"] == 148822337384 and rp["artifact_id"] == artifact["id"]
    and rp["artifact_provider_digest"] == "sha256:" + artifact["sha256"],
    "The complete report has different provider or proof provenance")
require(report["transport"]["original_zip_sha256"] == artifact["sha256"]
    and report["transport"]["original_zip_bytes"] == artifact["bytes"]
    and report["receiver"]["source_sha256"] == "aa5ca7f9a59b583a324fa0dc9121a304bad2382d74b55e362587c4add1656e5d",
    "Report ZIP or reviewed receiver identity mismatch")
strict = report["strict"]
require(len(strict["roots"]) == 4 and {r["module"] for r in strict["roots"]} == set(ROOTS),
    "Report root scope mismatch")
for record in strict["roots"]:
    path = record["module"].replace(".", "/") + ".lean"
    require(record["source_sha256"] == OWNED[path] and record["inputs_stable"] is True
        and report["public_source_sha256"][path] == OWNED[path],
        "Report fresh source identity or stability mismatch")
facets = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
wanted_facets = {m.replace(".", "/") + f for m in ROOTS for f in facets}
require(strict["fresh_output_count"] == 24 and set(strict["fresh_outputs"]) == wanted_facets,
    "Report does not contain exactly the four roots' 24 facets")
for record in strict["fresh_outputs"].values():
    require(set(record) == {"sha256", "bytes"} and type(record["bytes"]) is int
        and record["bytes"] > 0 and re.fullmatch(r"[0-9a-f]{64}", record["sha256"]),
        "Invalid report facet identity")
ra = report["audit"]
totals = {"modules": 3, "required_public": 34, "required_theorems": 25,
    "required_definitions": 9, "required_inductives": 0}
require(all(type(ra["total"][k]) is int and ra["total"][k] == n for k, n in totals.items())
    and ra["definition_bodies"] == 9 and ra["mathematical_review"] == "pending",
    "Report full public/body/origin audit scope mismatch")
allowed_axioms = ["propext", "Classical.choice", "Quot.sound"]
distinct = ra["total"]["distinct_axioms"]
require(ra["total"]["allowed_axioms"] == allowed_axioms
    and isinstance(distinct, list) and len(distinct) == len(set(distinct))
    and set(distinct) <= set(allowed_axioms), "Report recursive axiom summary mismatch")
rows = report["mathematical_rows"]
require(isinstance(rows, list) and type(ra["complete_rows"]) is int
    and ra["complete_rows"] == len(rows) > 0
    and ra["complete_rows_sha256"] == sha((json.dumps(rows, sort_keys=True,
        separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")),
    "The durable report does not retain its complete hash-bound mathematical rows")
pinned(b["source_compatibility_review"])
require(set(b["independent_reviews"]) == {"mathematics", "artifact"},
    "Both independent acceptance reviews are required")
require(accepted["independent_reviews"] == b["independent_reviews"], "Review identity mismatch")
for record in b["independent_reviews"].values():
    pinned(record)
require(accepted["fresh_checks"] == {"roots": ROOTS, "output_facets": 24, "all_passed": True},
    "The original four fresh roots did not all pass")
require(accepted["audit"] == {"public_heads": 34, "definition_bodies": 9, "complete": True,
    "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"], "all_axioms_allowed": True},
    "The complete declaration/body/axiom audit is not accepted")

spec = importlib.util.spec_from_file_location("normal_blueprint_builder", root / "blueprint/build.py")
builder = importlib.util.module_from_spec(spec)
spec.loader.exec_module(builder)
for path in METADATA[:2]:
    before, after = js(git("show", base + ":" + path)), js(read(path))
    old = next(n for n in before["nodes"] if n["id"] == ACTION)
    current = next(n for n in after["nodes"] if n["id"] == ACTION)
    require(old["status"] == "open" and current["status"] == "conditional"
        and old["needs"] == current["needs"] == NEEDS
        and current["conditionalOn"] == [CONDITION], "Wrong original action or unresolved input")
    require(builder.reviewed_action_digest(old)
        == "55ae0052dc6f4d3ac6ecc6fd12f738481df5185d069663f10dd35d4506afdde9",
        "Original action changed; requires a new review")
    fields = {"status", "conditionalOn", "files", "evidence"}
    require({k:v for k,v in old.items() if k not in fields}
        == {k:v for k,v in current.items() if k not in fields},
        "Original statement, assumptions or other fields changed")
    require(current["files"] == old["files"] + list(OWNED)
        and isinstance(current["evidence"], str) and current["evidence"].strip(),
        "Wrong source attachment")
    after["nodes"] = [old if n["id"] == ACTION else n for n in after["nodes"]]
    require(before == after, "A peer action or catalogue metadata changed")
live = js(read(METADATA[0]))
nodes = {n["id"]:n for n in live["nodes"]}
require(nodes[CONDITION["node"]]["status"] == "open", "Unresolved input changed; reassess status")
old_audit = js(git("show", base + ":" + METADATA[2]))
extension = "continuationMovingLabelsB376"
require(extension not in old_audit and set(audit) == set(old_audit) | {extension},
    "Unexpected source-audit section change")
for key, value in old_audit.items():
    if key not in {"activeContracts", "sourceSha256", "statusCounts"}:
        require(audit[key] == value, "Peer source-audit field changed: " + key)
require(set(audit["activeContracts"]) == set(old_audit["activeContracts"]), "Audit action scope changed")
for key, value in old_audit["activeContracts"].items():
    if key != ACTION:
        require(audit["activeContracts"][key] == value, "Peer action review changed")
old_review, review = old_audit["activeContracts"][ACTION], audit["activeContracts"][ACTION]
require(set(review) == set(old_review), "Unexpected target review fields")
for key, value in old_review.items():
    if key in {"reviewBasis", "sourceChecks"}:
        require(review[key][:len(value)] == value and len(review[key]) > len(value),
            "Historical review was replaced or no accepted review was appended")
    elif key != "nodeSha256":
        require(review[key] == value, "Historical target review changed")
require(review["nodeSha256"] == builder.reviewed_action_digest(nodes[ACTION]), "Target review digest mismatch")
for path, digest in old_audit["sourceSha256"].items():
    require(audit["sourceSha256"].get(path) == digest, "Historical source fingerprint changed")
require(set(audit["sourceSha256"]) - set(old_audit["sourceSha256"]) <= set(OWNED),
    "Unexpected source-audit fingerprint additions")
require(all(audit["sourceSha256"].get(p) == h for p, h in OWNED.items()), "Owned source pins missing")
counts = dict(collections.Counter(n["status"] for n in live["nodes"]))
require(audit["statusCounts"] == counts, "Status counts are not derived from the actual candidate")
require(audit[extension] == {"acceptance_record": b["acceptance_record"],
    "proof_source_commit": PROOF, "scope": SCOPE}, "Wrong scoped source-audit acceptance link")
for status, name in expected_changes:
    if name.startswith("blueprint/") and name not in METADATA and name != "blueprint/README.md":
        require(status == "A" and name.startswith("blueprint/evidence/continuation-moving-labels-b376"),
            "Unexpected existing blueprint or peer evidence change")
if any(name == "blueprint/README.md" for _, name in expected_changes):
    require(read("blueprint/README.md").startswith(git("show", base + ":blueprint/README.md")),
        "Existing blueprint README prose was rewritten")

require(not safe_path(RECEIPT).exists(), "Render receipt already exists")
source_guard(head)
subprocess.run(["git", "diff", "--quiet", "HEAD"], cwd=root, check=True)
before = inventory()
before_digest = sha(encoded(before))
before_outputs = {p:file_record(p) for p in OUTPUTS}
require(all(r["bytes"] <= 16 * 1024**2 for r in before_outputs.values())
    and sum(r["bytes"] for r in before_outputs.values()) <= 24 * 1024**2,
    "Existing generated files exceed the bounded artifact budget")
command = ["python3", "blueprint/build.py"]
result = subprocess.run(command, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
require(result.returncode == 0 and not result.stderr, "The unchanged normal builder failed")
summary = result.stdout.decode("utf-8")
require(len(result.stdout) <= 16384 and summary.startswith("Built the single frozen blueprint:")
    and summary.count("\n") == 1, "Unexpected normal-builder summary")
source_guard(head)
after = inventory()
require(before == after, "A non-output tracked input changed during rendering")
changed = set(git("diff", "--name-only", "HEAD").decode().splitlines())
require(changed <= set(OUTPUTS), "The normal builder changed undeclared tracked files")
for path in OUTPUTS[2:]:
    require(file_record(path) == before_outputs[path], "Preserved archive output changed")
svg = ET.fromstring(read("blueprint/dependency_graph.svg"))
old_svg = ET.fromstring(git("show", base + ":blueprint/dependency_graph.svg"))
for document in (svg, old_svg):
    targets = [e for e in document.iter()
        if e.get("class") == "node" and e.get("id") == "node-" + ACTION]
    require(len(targets) == 1, "Wrong target SVG identity")
    for element in targets[0].iter():
        for key in ("fill", "stroke", "stroke-width", "{http://www.w3.org/1999/xlink}title"):
            element.attrib.pop(key, None)
require(ET.tostring(svg) == ET.tostring(old_svg),
    "SVG changes extend beyond the target's status styling and tooltip")
outputs = {p:file_record(p) for p in OUTPUTS}
require(all(r["bytes"] <= 16 * 1024**2 for r in outputs.values())
    and sum(r["bytes"] for r in outputs.values()) <= 24 * 1024**2,
    "Generated public outputs exceed the bounded artifact budget")
receipt = {
    "schema": "continuation-moving-labels-b376-local-blueprint-render/v1", "status": "rendered",
    "acceptance": "normal-builder-output-only; proof-acceptance-is-the-separate-pinned-record",
    "repository": REPOSITORY, "integration_base_commit": base,
    "candidate_commit": candidate, "proof_source_commit": PROOF,
    "execution": {"kind": "local-workspace", "python_implementation": platform.python_implementation(),
        "python_version": platform.python_version()},
    "binding_sha256": sha(binding_raw), "renderer_source": b["renderer_source"],
    "reviewed_hosted_template_sha256": "1b99d0a7de6538103aa221863a3f6ce7adcf6b3f0f871beb8d10ff79f504b225",
    "accepted_record": b["acceptance_record"], "scope": SCOPE,
    "command": command, "build_exit_code": 0, "builder_sha256": BUILDER_SHA256,
    "builder_summary": summary.strip(), "source_inventory_sha256_before": before_digest,
    "source_inventory_sha256_after": sha(encoded(after)), "non_output_inputs_unchanged": True,
    "materialized_input_count": sum("sparse_omitted" not in r for r in before.values()),
    "sparse_omitted_count": sum("sparse_omitted" in r for r in before.values()),
    "frozen_layout_unchanged": True, "non_target_svg_unchanged": True,
    "normalized_svg_sha256": sha(ET.tostring(svg)),
    "proof_input_inventory_sha256": proof_sources_digest,
    "proof_input_scope": PROOF_INPUT_SCOPE,
    "existing_proof_source_inputs_unchanged": True,
    "source_compatibility_review": b["source_compatibility_review"],
    "status_counts": counts, "nodes": len(live["nodes"]),
    "edges": sum(len(n["needs"]) for n in live["nodes"]),
    "outputs": outputs, "changed_generated_paths": sorted(changed),
    "remote_write_scope": "none; generated outputs and receipt only in the supplied local checkout"}
receipt_raw = encoded(receipt)
require(len(receipt_raw) <= 32768, "Public render receipt exceeds its bound")
safe_path(RECEIPT).parent.mkdir(parents=True, exist_ok=True)
safe_path(RECEIPT).write_bytes(receipt_raw)
print("B376_LOCAL_BLUEPRINT_RESULT " + json.dumps({
    "candidate_commit": candidate,
    "receipt": {"path": RECEIPT, "sha256": sha(receipt_raw)},
    "outputs": outputs}, sort_keys=True, separators=(",", ":")), flush=True)
