#!/usr/bin/env python3
"""Integrate one independently verified continuation action in a disposable checkout.

This program never commits, pushes, fetches, changes a Git ref, or runs Lean. It
requires a clean exact integration checkout and already independently accepted
seven-root evidence. It changes only the named action and its review/rendering
metadata, runs the repository's ordinary blueprint builder, and exports an
explicit file list for separate human review and compare-and-swap publication.
"""
import argparse
import collections
import copy
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ACTION = "continuation-analysis--universal-onto"
FREDHOLM = "continuation-analysis--fredholm"
PREFIX = "blueprint/evidence/native-continuation-universal"
BUILD_REPORT = "blueprint/evidence/native-continuation-universal-build.json"
CONTRACT_REVIEW = "blueprint/evidence/native-continuation-universal-contract-review.json"
REFEREE = "blueprint/evidence/native-continuation-universal-referee.md"
HISTORY = "blueprint/atomic/history/native-continuation-universal-before.json"
INTEGRATION_REPORT = "blueprint/evidence/native-continuation-universal-integration.json"
BUILD_LOG = PREFIX + "/blueprint-build.log"
CONFIGS = {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}
POLICIES = {"AGENTS.md", "blueprint/README.md", "blueprint/build.py"}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
MODULE_PREFIX = "JainFirst.Pairwise.NativeSelectedContinuationUniversal"
TARGETS = {MODULE_PREFIX + suffix for suffix in
           ("Tests", "Geometry", "Parameters", "Directions", "", "Targets", "Audit")}
FROZEN = {"blueprint/" + name for name in
          ("frozen.json", "frozen_layout.json", "layout_areas.json", "frozen.lock.json")}
METADATA = {
    "README.md", "leftover_plan.md", "blueprint/README.md",
    "blueprint/coordination.md", "blueprint/milestones.json",
    "blueprint/math-references.json", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/manifest.json", "blueprint/evidence/complete-source-audit.json",
    CONTRACT_REVIEW, REFEREE, HISTORY, INTEGRATION_REPORT, BUILD_LOG,
}
RENDERED = {"blueprint/index.html", "blueprint/dependency_graph.svg"}
EXPECTED_HEADS = json.loads(r'''{
  "JainFirst.Pairwise.NativeSelectedContinuationUniversal": {
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.surjective_nativeContinuation_derivative": "theorem",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.surjective_nativeContinuation_fderiv": "theorem"
  },
  "JainFirst.Pairwise.NativeSelectedContinuationUniversalDirections": {
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.exists_HamiltonianDirection_mem_closure_range": "theorem"
  },
  "JainFirst.Pairwise.NativeSelectedContinuationUniversalGeometry": {
    "JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationAmbientHorizontal": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationAmbientReadback": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationAmbientTube": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationAmbientVertical": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationCoefficients": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientHorizontal": "definition",
    "JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientHorizontal_apply": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientReadback": "definition",
    "JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientReadback_apply": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientTube": "definition",
    "JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientVertical": "definition",
    "JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientVertical_apply": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.continuationInteriorRegion": "definition",
    "JainFirst.NativeInterface.V2.SpatialStripTube.continuationPrincipalInFrame_square": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.continuousOn_frame_zero_complex": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.injective_continuationAmbientVertical": "theorem",
    "JainFirst.NativeInterface.V2.SpatialStripTube.isOpen_continuationInteriorRegion": "theorem"
  },
  "JainFirst.Pairwise.NativeSelectedContinuationUniversalParameters": {
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.continuousOn_nativeContinuationWeight": "theorem",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.fderiv_framedResidual_apply": "theorem",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.framedHamiltonianParameter": "definition",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.framedHamiltonianParameterLinear": "definition",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.framedHamiltonianParameter_apply": "theorem",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.framedResidual_hasFDerivAt": "theorem",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.nativeParameter_readout": "theorem",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.sourceCore_subset_nativeComplexStrip": "theorem"
  },
  "JainFirst.Pairwise.NativeSelectedContinuationUniversalTargets": {
    "JainFirst.Pairwise.NativeCylindricalSelectedComparison.surjective_selected_nativeContinuation_derivative": "theorem",
    "JainFirst.Pairwise.NativeCylindricalSelectedComparison.surjective_selected_nativeContinuation_fderiv": "theorem",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.surjective_fixedSphereProduct_nativeContinuation_derivative": "theorem",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.surjective_fixedSphereProduct_nativeContinuation_fderiv": "theorem"
  },
  "JainFirst.Pairwise.NativeSelectedContinuationUniversalTests": {
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.nativeComplex_readout": "theorem",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.nativeContinuationState_interiorTest": "theorem",
    "JainFirst.Pairwise.NativeSelectedContinuationUniversal.surjective_coprod_of_complexTarget": "theorem"
  }
}''')
EXPECTED_ACTION = json.loads(r'''{
  "id": "continuation-analysis--universal-onto",
  "title": "Realize the permitted continuation variations",
  "statement": "The full state-plus-admissible-perturbation derivative of the retained continuation section is surjective at every required zero.",
  "needs": [
    "continuation-analysis--sections",
    "continuation-analysis--fredholm",
    "continuation-data"
  ],
  "witnesses": {
    "continuationData": "continuation-data",
    "continuationWeight": "continuation-analysis--common-weight",
    "continuationSection": "continuation-analysis--sections"
  }
}''')
FREDHOLM_STATEMENT = (
    "At every actual solution for K_b, the derivative in the state variable at fixed b "
    "of its retained original continuation section is Fredholm."
)
FREDHOLM_HYPOTHESIS = (
    "Fredholmness of the same original state derivative L at every required zero, "
    "in the retained section, weight, moving tangent planes, full endpoints and admissible family."
)

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_object)

def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True).encode()

def pretty(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def safe(root, relative):
    require(isinstance(relative, str) and relative and "\\" not in relative and "\0" not in relative,
            "Invalid relative path")
    p = PurePosixPath(relative)
    require(not p.is_absolute() and all(part not in ("", ".", "..") for part in p.parts),
            "Escaping path: " + relative)
    path = root.joinpath(*p.parts)
    require(path.resolve().is_relative_to(root), "Path escapes root: " + relative)
    for ancestor in [path, *path.parents]:
        if ancestor == root:
            break
        require(not ancestor.is_symlink(), "Symlink is not allowed: " + relative)
    return path

def read_json(root, relative):
    return decode(safe(root, relative).read_bytes())

def put(root, relative, raw):
    path = safe(root, relative)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)

def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout.decode().strip()

def snapshot(repo):
    result = {}
    for directory, dirs, names in os.walk(repo):
        dirs[:] = [name for name in dirs if name != ".git"]
        for name in dirs:
            path = Path(directory) / name
            require(not path.is_symlink(), "Unexpected checkout directory symlink: " + str(path))
        for name in names:
            if name == ".git":
                continue
            path = Path(directory) / name
            relative = path.relative_to(repo).as_posix()
            require(not path.is_symlink(), "Unexpected checkout symlink: " + relative)
            require(path.is_file(), "Unexpected non-file: " + relative)
            result[relative] = sha(path.read_bytes())
    return result

def module_path(module):
    require(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", module) is not None,
            "Invalid module name: " + str(module))
    return module.replace(".", "/") + ".lean"

def checked_bytes(root, relative, record):
    raw = safe(root, relative).read_bytes()
    require(len(raw) == record["bytes"] and sha(raw) == record["sha256"],
            "Evidence byte/hash mismatch: " + relative)
    return raw

def verify_evidence(repo, evidence, expected_head):
    report = read_json(evidence, BUILD_REPORT)
    require(report["schema"] == "native-continuation-universal-independent-hosted-build/v1"
            and report["status"] == "independently-reviewed-seven-root-strict-success",
            "Independent seven-root acceptance is absent")
    proof = report["proof_source_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", proof) is not None, "Invalid proof commit")
    require(report["provider"]["repository"] == "gexahedron/unit-vector-flows-lean"
            and report["provider"]["run_conclusion"] == "success", "Producer run was not successful")
    require(str(report["independent_review"]["run_id"]) != str(report["provider"]["run_id"]),
            "Independent review must be separately recorded")
    context = read_json(evidence, "context.json")
    require(context == {
        "schema": "continuation-universal-reviewed-output-context/v1",
        "proof_source_commit": proof,
        "producer_run_id": report["provider"]["run_id"],
        "review_run_id": report["independent_review"]["run_id"],
        "reviewer_head": report["independent_review"]["reviewer_head"],
        "status": report["status"],
    }, "Independent review output context differs")
    require(report["compiler"]["release"] == "v4.36.0" and report["compiler"]["sha256"] == COMPILER,
            "Compiler identity differs")
    require(set(report["configuration_files"]) == CONFIGS, "Root configuration inventory differs")
    for name, digest in report["configuration_files"].items():
        require(sha(safe(repo, name).read_bytes()) == digest, "Integration configuration changed: " + name)
    subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", proof, expected_head], check=True)

    manifest_path = report["full_evidence"]["durable_repository_manifest"]
    require(manifest_path == PREFIX + "/manifest.json", "Unexpected evidence manifest path")
    manifest_raw = safe(evidence, manifest_path).read_bytes()
    require(sha(manifest_raw) == report["full_evidence"]["durable_manifest_sha256"],
            "Durable evidence manifest digest differs")
    manifest = decode(manifest_raw)
    require(manifest["schema"] == "continuation-universal-durable-evidence/v1"
            and manifest["proof_source_commit"] == proof, "Durable manifest identity differs")
    paths = read_json(evidence, "paths.json")
    require(isinstance(paths, list) and len(paths) == len(set(paths))
            and set(paths) == set(manifest["files"]) | {manifest_path, BUILD_REPORT},
            "Durable publishable path inventory differs")
    for path in paths:
        require(path == BUILD_REPORT or path.startswith(PREFIX + "/"),
                "Unrelated path in accepted evidence: " + path)
    for path, record in manifest["files"].items():
        checked_bytes(evidence, path, record)

    rows = report["targets"]
    require(len(rows) == 7 and {row["module"] for row in rows} == TARGETS,
            "Exact seven-root target inventory differs")
    for row in rows:
        path = module_path(row["module"])
        require(row["source"] == path and row["strict"] is True and row["exit_code"] == 0
                and row["inputs_unchanged"] is True, "Root is not accepted strictly: " + path)
        require(sha(safe(repo, path).read_bytes()) == row["source_sha256"],
                "Integration root differs from compiled source: " + path)
        for key, suffix, digest_key in (("receipt_repository_path", ".json", "receipt_sha256"),
                                        ("log_repository_path", ".log", "log_sha256")):
            folder = "receipts" if suffix == ".json" else "logs"
            wanted = PREFIX + "/" + folder + "/" + row["module"] + suffix
            require(row[key] == wanted and sha(safe(evidence, wanted).read_bytes()) == row[digest_key],
                    "Root receipt/log digest differs: " + path)
        receipt = read_json(evidence, row["receipt_repository_path"])
        require(receipt["module"] == row["module"] and receipt["exit_code"] == 0
                and receipt["stable"] is True and receipt["all_six_artifacts"] is True
                and receipt["warningAsError"] is True
                and receipt["sourceReplay"]["kind"] == "fresh-compiler"
                and receipt["sourceReplay"]["strictInvocation"] is True,
                "Root strict receipt is incomplete: " + path)
        require(str(receipt["ciExecution"]["GITHUB_RUN_ID"]) == str(report["provider"]["run_id"]),
                "Root receipt belongs to a different producer")
        require(str(receipt["ciExecution"]["GITHUB_RUN_ATTEMPT"]) == str(report["provider"]["run_attempt"])
                and receipt["ciExecution"]["GITHUB_SHA"] == report["provider"]["workflow_event_commit"]
                and receipt["ciExecution"]["CONSERVATION_CI_WORKFLOW_SHA"] == report["provider"]["workflow_event_commit"]
                and receipt["command"] == row["command"], "Root producer attempt/recipe differs")
        require(len(row["six_part_artifacts"]) == 6, "Root lacks six checked artifact parts")

    audit = report["axiom_audit"]
    require(audit["required_heads"] == EXPECTED_HEADS, "Required 35 exported heads differ")
    declarations = audit["all_originating_declarations"]
    require(len({row["name"] for row in declarations}) == len(declarations),
            "Duplicate originating declaration")
    for row in declarations:
        require(set(row) == {"name", "module", "private", "required_public", "axioms"}
                and row["module"] in EXPECTED_HEADS
                and type(row["private"]) is bool and type(row["required_public"]) is bool
                and set(row["axioms"]) <= STANDARD_AXIOMS, "Unexpected origin/axiom record")
        required = row["name"] in EXPECTED_HEADS[row["module"]]
        require(row["required_public"] == required and (not required or not row["private"]),
                "Required export is missing or private")
    summary = audit["summary"]
    derived = {
        "origins": 6, "required_public": 35, "declarations": len(declarations),
        "private": sum(row["private"] for row in declarations),
        "distinct_axioms": sorted({a for row in declarations for a in row["axioms"]}),
    }
    require(summary == derived, "Exhaustive audit totals differ")
    require(len(audit["origins"]) == 6
            and {row["module"] for row in audit["origins"]} == set(EXPECTED_HEADS),
            "Origin inventory differs")
    for owner, heads in EXPECTED_HEADS.items():
        local = [row for row in declarations if row["module"] == owner]
        require(local and {row["name"] for row in local if row["required_public"]} == set(heads),
                "Missing exact required export: " + owner)
        record = next(row for row in audit["origins"] if row["module"] == owner)
        require(record == {"module": owner, "declarations": len(local),
                           "private": sum(row["private"] for row in local),
                           "required_public": len(heads)}, "Origin totals differ: " + owner)

    compressed = report["foundation"]["durable_project_receipts"]
    require(compressed["path"] == PREFIX + "/project-receipts-and-logs.json.gz",
            "Unexpected foundation path")
    packed = checked_bytes(evidence, compressed["path"], compressed)
    require(0 < compressed["uncompressed_bytes"] <= 256 * 1024 * 1024, "Foundation size is invalid")
    with gzip.GzipFile(fileobj=io.BytesIO(packed)) as stream:
        raw = stream.read(compressed["uncompressed_bytes"] + 1)
        require(len(raw) == compressed["uncompressed_bytes"] and stream.read(1) == b"",
                "Foundation uncompressed size differs")
    require(sha(raw) == compressed["uncompressed_sha256"], "Foundation digest differs")
    foundation = decode(raw)
    require(foundation["schema"] == "continuation-universal-project-receipts-and-logs/v1"
            and foundation["proof_source_commit"] == proof
            and foundation["producer"] == report["provider"], "Foundation proof/producer identity differs")
    modules = foundation["project_modules"]
    nodes = foundation["sources_and_imports"]
    require(len(modules) == len(set(modules)) == compressed["modules"]
            == report["foundation"]["project_modules"]
            == report["foundation"]["recursively_bound_project_receipts"]
            and set(modules) == set(nodes) and TARGETS <= set(modules),
            "Project closure inventory differs")
    records = foundation["files"]
    require(set(records) == {folder + "/" + name + suffix for name in modules
                            for folder, suffix in (("receipts", ".json"), ("logs", ".log"))},
            "Durable recursive receipt/log coverage differs")
    receipts = {}
    for name in modules:
        node = nodes[name]
        relative = module_path(name)
        require(node["source"].endswith("/" + relative), "Project source/module binding differs")
        require(sha(safe(repo, relative).read_bytes()) == node["source_sha256"],
                "Latest-main integration changed a compiled dependency: " + relative)
        for folder, suffix in (("receipts", ".json"), ("logs", ".log")):
            key = folder + "/" + name + suffix
            record = records[key]
            text_bytes = record["text"].encode()
            require(len(text_bytes) == record["bytes"] and sha(text_bytes) == record["sha256"],
                    "Durable recursive record differs: " + key)
        receipt = decode(records["receipts/" + name + ".json"]["text"])
        require(receipt["module"] == name and receipt["exit_code"] == 0
                and receipt["stable"] is True and receipt["all_six_artifacts"] is True
                and receipt["log_sha256"] == records["logs/" + name + ".log"]["sha256"],
                "Durable project receipt is unsuccessful: " + name)
        require(receipt["compilerDistribution"]["lean_binary_sha256"] == COMPILER
                and receipt["compilerDistribution"]["release"] == "v4.36.0",
                "Durable project compiler differs: " + name)
        receipts[name] = receipt
    external = foundation["external_boundary"]
    for name in modules:
        node, receipt = nodes[name], receipts[name]
        logical_repo = node["source"][:-len("/" + module_path(name))]
        wanted = {node["source"]: node["source_sha256"],
                  **{logical_repo + "/" + key: value for key, value in report["configuration_files"].items()}}
        for dep in node["imports"]:
            if dep in nodes:
                wanted[nodes[dep]["source"]] = nodes[dep]["source_sha256"]
                wanted.update(receipts[dep]["artifacts"])
            elif dep in external:
                wanted[external[dep]["source"]] = external[dep]["source_sha256"]
                wanted.update(external[dep]["artifacts"])
            else:
                require(dep.split(".")[0] in {"Init", "Lean", "Std", "Lake"},
                        "Missing non-core direct dependency binding: " + name + " -> " + dep)
        require(receipt["source_and_imports_before"] == receipt["source_and_imports_after"] == wanted,
                "Recursive source/config/import binding differs: " + name)
    return report, paths, foundation

def review_basis(repo, review, old_action, builder):
    require(review["schema"] == "native-continuation-universal-contract-review-v1"
            and review["verdict"]["mathematicalContract"].startswith("PASS:")
            and review["verdict"]["publicationStatusRecommendation"] == "conditional",
            "Independent mathematical contract review is absent")
    for field in ("id", "title", "statement", "needs", "witnesses"):
        require(old_action[field] == EXPECTED_ACTION[field] == review["action"][field],
                "Reviewed action contract changed: " + field)
    require(review["action"]["reviewedStatus"] == "open"
            and review["action"]["reviewedNodeSha256"] == builder.reviewed_action_digest(old_action),
            "The original Open action differs from its reviewed record")
    conditions = review["verdict"]["conditionalOn"]
    require(conditions == [{"node": FREDHOLM, "hypothesis": FREDHOLM_HYPOTHESIS}],
            "Conditional boundary is not exactly same-L Fredholm")
    require(set(review["policySha256"]) == POLICIES, "Reviewed policy inventory differs")
    for path, digest in review["policySha256"].items():
        require(sha(safe(repo, path).read_bytes()) == digest, "Reviewed policy pin is stale: " + path)
    for path, digest in review["sourceSha256"].items():
        require(sha(safe(repo, path).read_bytes()) == digest, "Source review pin is stale: " + path)
    public = review["publicApiReview"]
    require(len(public) == review["sourceDeclaredPublicApiCount"] == 35, "Public source review is incomplete")
    flat = {(owner, name, kind) for owner, heads in EXPECTED_HEADS.items() for name, kind in heads.items()}
    observed = set()
    for row in public:
        owner = row["path"].removesuffix(".lean").replace("/", ".")
        kind = {"def": "definition", "theorem": "theorem"}.get(row["sourceKind"])
        observed.add((owner, row["declaration"], kind))
        lines = safe(repo, row["path"]).read_text().splitlines()
        require(type(row["line"]) is int and 1 <= row["line"] <= len(lines)
                and re.search(r"\b(?:theorem|def)\s+" + re.escape(row["declaration"].split(".")[-1]) + r"\b",
                              lines[row["line"] - 1]) is not None, "Public review line is stale")
    require(observed == flat, "Source-reviewed public head inventory differs")
    return conditions

def main(args):
    repo, evidence, output = (p.resolve() for p in (args.repo, args.evidence_output, args.output))
    require(re.fullmatch(r"[0-9a-f]{40}", args.expected_head) is not None, "Invalid expected integration head")
    require(repo.is_dir() and evidence.is_dir() and not output.exists(), "Invalid input/output directories")
    require(not output.is_relative_to(repo) and not evidence.is_relative_to(repo)
            and not output.is_relative_to(evidence), "Inputs and output must be separate")
    require(git(repo, "rev-parse", "HEAD") == args.expected_head
            and not git(repo, "status", "--porcelain"), "Integration checkout is not clean at the expected head")
    before = snapshot(repo)
    require(FROZEN <= before.keys(), "Frozen graph files are missing")
    report, evidence_paths, foundation = verify_evidence(repo, evidence, args.expected_head)
    milestones = read_json(repo, "blueprint/milestones.json")
    catalogue = read_json(repo, "blueprint/atomic/catalogue.json")
    audit = read_json(repo, "blueprint/evidence/complete-source-audit.json")
    references = read_json(repo, "blueprint/math-references.json")
    manifest = read_json(repo, "blueprint/atomic/manifest.json")
    review = read_json(repo, CONTRACT_REVIEW)
    old_referee = safe(repo, REFEREE).read_text()
    nodes = {node["id"]: node for node in milestones["nodes"]}
    candidates = {node["id"]: node for node in catalogue["nodes"]}
    require(len(nodes) == len(milestones["nodes"]) and len(candidates) == len(catalogue["nodes"]),
            "Duplicate graph action")
    require(ACTION in nodes and FREDHOLM in nodes and nodes[ACTION]["status"] == "open"
            and candidates[ACTION] == nodes[ACTION], "Original owned action is not the same Open record")
    require(nodes[FREDHOLM]["status"] in {"open", "conditional"}
            and nodes[FREDHOLM]["statement"] == FREDHOLM_STATEMENT
            and nodes[FREDHOLM]["witnesses"] == EXPECTED_ACTION["witnesses"],
            "Same-L Fredholm status/scope changed; independent review is required")
    require(nodes["continuation-analysis--sections"]["status"] == "proved"
            and nodes["continuation-data"]["status"] == "proved",
            "An already supplied direct predecessor changed")
    old_nodes, old_candidates = copy.deepcopy(nodes), copy.deepcopy(candidates)
    old_contracts = copy.deepcopy(audit["activeContracts"])
    old_refs = copy.deepcopy(references)
    old_source_evidence = copy.deepcopy(catalogue.get("sourceEvidence", {}))
    old_action = copy.deepcopy(nodes[ACTION])
    before_counts = dict(collections.Counter(node["status"] for node in nodes.values()))
    require(audit["statusCounts"] == before_counts, "Existing source-audit counts are stale")
    require("nativeContinuationUniversal" not in manifest
            and "nativeContinuationUniversal" not in audit
            and "nativeContinuationUniversal" not in old_source_evidence
            and not safe(repo, HISTORY).exists(), "Integration key/history already exists")
    sys.path.insert(0, str(repo / "blueprint"))
    spec = importlib.util.spec_from_file_location("continuation_actual_blueprint_builder", repo / "blueprint/build.py")
    builder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(builder)
    conditions = review_basis(repo, review, old_action, builder)

    coordination = safe(repo, "blueprint/coordination.md").read_text()
    paragraphs = coordination.split("\n\n")
    owned = [p for p in paragraphs if p.startswith("Active Codex continuation universal-surjectivity lane")]
    require(len(owned) == 1 and "215c" in owned[0] and ACTION in owned[0],
            "Own coordination paragraph is absent or ambiguous")
    history = {
        "schema": "native-continuation-universal-before/v1", "date": "2026-12-06",
        "integrationHead": args.expected_head, "proofSourceCommit": report["proof_source_commit"],
        "action": old_action, "catalogueAction": old_candidates[ACTION],
        "sourceReview": old_contracts[ACTION], "mathReference": old_refs["nodes"][ACTION],
        "statusCounts": before_counts, "manifestCounts": copy.deepcopy(manifest["counts"]),
        "coordinationParagraph": owned[0], "proofContractReview": copy.deepcopy(review),
        "referee": old_referee,
        "previousMetadataSha256": {p: before[p] for p in sorted(METADATA & before.keys())},
    }
    history_raw = pretty(history)
    integration = {
        "date": "2026-12-06", "actions": [ACTION], "statusChanges": {ACTION: "open -> conditional"},
        "proofSourceCommit": report["proof_source_commit"], "integrationHead": args.expected_head,
        "previousRecords": "atomic/history/native-continuation-universal-before.json",
        "verification": BUILD_REPORT, "contractReview": CONTRACT_REVIEW, "referee": REFEREE,
        "conditionalOn": copy.deepcopy(conditions), "statementsInputsWitnessesUnchanged": True,
        "addedActions": [], "retiredActions": [], "arrowsAdded": 0, "arrowsRemoved": 0,
        "frozenGraphFilesUnchanged": sorted(FROZEN), "statusCountsBefore": before_counts,
        "allCompiledProjectSourcesMatchIntegration": len(foundation["project_modules"]),
        "rootConfigurationSha256": report["configuration_files"],
        "originAudit": copy.deepcopy(report["axiom_audit"]["summary"]),
    }
    action = nodes[ACTION]
    action["status"] = "conditional"
    action["conditionalOn"] = copy.deepcopy(conditions)
    action["files"] = [module_path(name) for name in sorted(TARGETS)] + [
        "JainFirst/Pairwise/HamiltonianImageContinuationUniversal.lean"]
    action["evidence"] = (
        "The original native continuation derivative is universally onto at the retained zero centre "
        "for every actual native pair (a0,u), conditional only on L.IsFredholm for that same original "
        "state block. The seven NativeSelectedContinuationUniversal sources prove the actual weighted "
        "interior tests, intrinsic coefficient regularity and square identity, continuity of the same "
        "frame, literal Hilbert-parameter derivative, and common-support approximation in the closure "
        "of the actual B range. Concrete consumers retain compact sphere products and both baseline/"
        "selected moving comparisons with the original K.family, full chords, tracks, positive weight "
        "and tangent planes. The section predecessor exports hMap, hState, hParam and hDeriv; no new "
        "test, regularity or target-surjectivity premise remains. Separate native weak-zero recovery, "
        "regular-member selection, geometric index, compactification and gluing are not asserted. "
        "Exact seven-root strict acceptance and exhaustive six-origin/35-public-head standard-axiom "
        "audit: blueprint/evidence/native-continuation-universal-build.json. Independent full-contract "
        "and paper review: native-continuation-universal-contract-review.json and "
        "native-continuation-universal-referee.md."
    )
    for index, node in enumerate(catalogue["nodes"]):
        if node["id"] == ACTION:
            catalogue["nodes"][index] = copy.deepcopy(action)
    after_counts = dict(collections.Counter(node["status"] for node in nodes.values()))
    require(after_counts.get("proved", 0) == before_counts.get("proved", 0)
            and after_counts.get("open", 0) == before_counts.get("open", 0) - 1
            and after_counts.get("conditional", 0) == before_counts.get("conditional", 0) + 1,
            "Unexpected status-count change")
    integration["statusCountsAfter"] = after_counts
    catalogue.setdefault("sourceEvidence", {})["nativeContinuationUniversal"] = {
        "current": True, "evidence": "evidence/native-continuation-universal-build.json",
        "source": "Seven fresh strict roots and independently checked exhaustive actual-origin audit.",
        "scope": "The original compact and selected moving sections, conditional on their exact same-L Fredholm input.",
        "records": [
            {"path": row["source"], "sourceSha256": row["source_sha256"],
             "activeSupport": [] if row["module"].endswith("Audit") else [ACTION],
             "role": "Exhaustive actual-origin/public-head/recursive-axiom audit."
                     if row["module"].endswith("Audit") else "Original-section universal-surjectivity deduction."}
            for row in report["targets"]
        ],
    }
    selected = {
        "surjective_nativeContinuation_fderiv",
        "surjective_fixedSphereProduct_nativeContinuation_fderiv",
        "surjective_selected_nativeContinuation_fderiv",
        "nativeContinuationState_interiorTest", "framedResidual_hasFDerivAt", "nativeParameter_readout",
        "exists_HamiltonianDirection_mem_closure_range",
        "contDiffOn_continuationCoefficients", "continuousOn_frame_zero_complex",
    }
    checks = [
        {"path": row["path"], "declaration": row["declaration"], "line": row["line"],
         "sourceSha256": sha(safe(repo, row["path"]).read_bytes()),
         "materialHypotheses": row["contractReview"]}
        for row in review["publicApiReview"] if row["declaration"].split(".")[-1] in selected
    ]
    require(len(checks) == len(selected), "Action source-review checklist differs")
    audit["activeContracts"][ACTION] = {
        "nodeSha256": builder.reviewed_action_digest(action),
        "reviewBasis": ["nativeContinuationUniversal", CONTRACT_REVIEW, REFEREE],
        "sourceChecks": checks,
    }
    for path in action["files"]:
        digest = sha(safe(repo, path).read_bytes())
        require(path not in audit["sourceSha256"] or audit["sourceSha256"][path] == digest,
                "An existing source-audit pin changed: " + path)
        audit["sourceSha256"][path] = digest
    audit["statusCounts"] = after_counts
    audit["nativeContinuationUniversal"] = copy.deepcopy(integration)
    references["nodes"][ACTION]["note"] = (
        "The exact original-section application is checked in native-continuation-universal-build.json "
        "and its independent contract/referee reviews. Only Fredholmness of the same original state "
        "operator remains conditional; actual tests, frame/coefficients, permitted parameter derivative "
        "and supported-direction approximation are derived for the retained family."
    )
    manifest["preserved"]["atomic/history/native-continuation-universal-before.json"] = sha(history_raw)
    manifest["nativeContinuationUniversal"] = copy.deepcopy(integration)
    outside = [node for node in catalogue["nodes"] if node["id"] not in nodes]
    for key, value in {
        "activeActions": len(nodes), "dependencyArrows": sum(len(n["needs"]) for n in nodes.values()),
        "cataloguedActions": len(catalogue["nodes"]), "preservedOutsideActive": len(outside),
        "preservedProvedActions": sum(n["status"] == "proved" for n in outside),
        "preservedOpenActions": sum(n["status"] == "open" for n in outside),
        "preservedConditionalActions": sum(n["status"] == "conditional" for n in outside),
    }.items():
        manifest["counts"][key] = value

    acceptance = {
        "status": "independently-accepted-exact-seven-root-build",
        "proofSourceCommit": report["proof_source_commit"], "integrationHead": args.expected_head,
        "buildReport": BUILD_REPORT, "buildReportSha256": sha(safe(evidence, BUILD_REPORT).read_bytes()),
        "strictRoots": 7, "originAudit": report["axiom_audit"]["summary"],
        "projectClosureSourcesMatched": len(foundation["project_modules"]),
        "rootConfigurationSha256": report["configuration_files"],
        "sameStateFredholmStatus": nodes[FREDHOLM]["status"],
        "blueprintDisposition": "conditional", "conditionalOn": copy.deepcopy(conditions),
        "scope": "Fresh strict roots, exhaustive origin/export audit, independent artifact/receipt review, and exact integration source/configuration matching; pinned external kernels remain the recorded inherited foundation.",
    }
    review["finalAcceptance"] = acceptance
    review["verificationStatus"]["strictBuild"] = (
        "PASS: all seven exact current roots passed fresh warnings-as-errors compiler invocations; "
        "their receipts, six artifact parts and unchanged inputs were independently checked. See " + BUILD_REPORT)
    review["verificationStatus"]["compiledExhaustiveAudit"] = (
        "PASS: exact six-origin/35-required-public-head audit, with recursive axioms restricted to "
        "propext, Classical.choice and Quot.sound; see the independent build report.")
    review["verificationStatus"]["metadataChangedByThisReview"] = False
    review["verificationStatus"]["separateBlueprintIntegration"] = INTEGRATION_REPORT
    review["independentReviewOfAuthoredComponents"]["verdict"] = (
        "PASS source-level independent mathematical review; the exact current sources also passed "
        "the separate seven-root strict build and exhaustive audit recorded in " + BUILD_REPORT)
    review["auditSourceReview"]["status"] = (
        "PASS: the independently source-reviewed audit program also passed its exact strict execution; "
        "the separate build report records every originating declaration and required export.")
    start = old_referee.index("## Review status\n\n")
    next_section = old_referee.index("The " + chr(96) + "paper_frontier" + chr(96), start)
    summary = report["axiom_audit"]["summary"]
    current_referee = old_referee[:start] + (
        "## Review status\n\n"
        "The source-level mathematical and original-section contract review passes. The exact seven-root "
        "strict build and exhaustive actual-origin audit have now passed independent artifact/receipt "
        "review; the accepted sources also match every project dependency and root configuration in "
        "this integration checkout. The result remains Conditional on Fredholmness of the same original "
        "state block. See [the independent build report](native-continuation-universal-build.json) and "
        "[the guarded integration report](native-continuation-universal-integration.json).\n\n"
    ) + old_referee[next_section:]
    stale = ("Compiler fixes must preserve the contracts reviewed here; fill the acceptance section below\n"
             "from actual completed receipts before publication.")
    require(current_referee.count(stale) == 1, "Referee acceptance template changed")
    current_referee = current_referee.replace(stale,
        "The accepted sources preserve the contracts reviewed here; the completed independent evidence "
        "and integration guards are recorded below.")
    marker = "## Acceptance evidence to complete before publication"
    require(current_referee.count(marker) == 1, "Referee acceptance heading changed")
    current_referee = current_referee.split(marker)[0] + (
        "## Accepted verification evidence\n\n"
        f"- Exact proof source: {report['proof_source_commit']}.\n"
        "- All seven roots passed fresh strict compiler invocations with warnings treated as errors.\n"
        f"- The exhaustive audit enumerates {summary['declarations']} actual-origin declarations "
        f"({summary['private']} private declarations), in six implementation origins, and guards all "
        "35 required exported heads. Only propext, Classical.choice and Quot.sound occur recursively.\n"
        "- The independent build report authenticates the completed hosted artifact, the compiler "
        "recipe, every recursive project receipt and all six new artifact parts.\n"
        f"- All {len(foundation['project_modules'])} compiled project source files and the three root "
        "configurations match the exact integration checkout. Unrelated latest-main additions are permitted.\n"
        "- The ordinary blueprint builder validates the action/source audit, references, dependency graph "
        "and frozen layout. The integration report records its actual result and byte-preservation guards.\n\n"
        "The same-state Fredholm predecessor remains unfinished. Native weak-zero recovery, regular-member "
        "selection, geometric index, compactification, gluing and the full Jain theorem retain their "
        "separate obligations. Historical failed runs remain failed and are not relabelled as successful.\n"
    )
    new_coord = (
        "Completed Codex continuation universal-surjectivity lane (6 Dec, session 215c, PR #40): "
        "exactly continuation-analysis--universal-onto moves Open to Conditional after seven fresh "
        "strict roots, an exhaustive six-origin/35-public-head standard-axiom audit and independent "
        "full-contract/manuscript/evidence review. The literal original derivative is onto at every "
        "actual native solution centre, conditional only on Fredholmness of that same state block. "
        "Compact and both baseline/selected moving comparisons retain the original family, full chords, "
        "weight, planes, tube and parameter. Quadradot retains continuation-analysis--fredholm and "
        "continuation-analysis--native-local-zeros; neither is promoted here. No ordinary/trine, coherent "
        "correction, collar, compactification, vertex/base-matrix, weight, regular selection or homotopy "
        "claim is made. The owned universal-onto claim is released. See blueprint/evidence/"
        "native-continuation-universal-build.json and native-continuation-universal-integration.json. "
        "All concurrent claims and frozen graph positions are preserved."
    )
    paragraphs[paragraphs.index(owned[0])] = new_coord
    for name in ("README.md", "blueprint/README.md", "leftover_plan.md"):
        text = safe(repo, name).read_text()
        old = f"{before_counts['proved']} Formalized, {before_counts['open']} Open and {before_counts['conditional']} Conditional"
        new = f"{after_counts['proved']} Formalized, {after_counts['open']} Open and {after_counts['conditional']} Conditional"
        require(text.count(old) == 1, "Current count summary is absent/ambiguous: " + name)
        put(repo, name, text.replace(old, new).encode())
    review["policySha256"] = {path: sha(safe(repo, path).read_bytes()) for path in sorted(POLICIES)}
    review["verificationStatus"]["policyPins"] = (
        "PASS: all three reviewed policy files matched before integration. Their pins were refreshed "
        "after the exact count-only README edit; the prior review and policy hashes are preserved in "
        "blueprint/atomic/history/native-continuation-universal-before.json. Policy wording is unchanged.")
    put(repo, HISTORY, history_raw)
    for path, value in (
        ("blueprint/milestones.json", milestones), ("blueprint/atomic/catalogue.json", catalogue),
        ("blueprint/evidence/complete-source-audit.json", audit),
        ("blueprint/math-references.json", references), ("blueprint/atomic/manifest.json", manifest),
        (CONTRACT_REVIEW, review),
    ):
        put(repo, path, pretty(value))
    put(repo, REFEREE, current_referee.encode())
    put(repo, "blueprint/coordination.md", "\n\n".join(paragraphs).encode())
    for path in evidence_paths:
        raw = safe(evidence, path).read_bytes()
        destination = safe(repo, path)
        require(not destination.exists() or destination.read_bytes() == raw,
                "Refusing to overwrite distinct accepted evidence: " + path)
        put(repo, path, raw)

    prepared_metadata = {
        path: sha(safe(repo, path).read_bytes())
        for path in sorted(METADATA | set(evidence_paths)) if safe(repo, path).is_file()
    }
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    built = subprocess.run([sys.executable, "blueprint/build.py"], cwd=repo, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    build_log = built.stdout
    require(built.returncode == 0, "Ordinary blueprint builder failed:\n" + build_log.decode(errors="replace"))
    require(b"Built the single frozen blueprint:" in build_log, "Blueprint builder success marker is absent")
    require(all(safe(repo, path).is_file() and sha(safe(repo, path).read_bytes()) == digest
                for path, digest in prepared_metadata.items()),
            "Ordinary builder changed prepared metadata or accepted evidence")
    put(repo, BUILD_LOG, build_log)

    require(git(repo, "rev-parse", "HEAD") == args.expected_head, "Git head changed during integration")
    final_nodes = {n["id"]: n for n in read_json(repo, "blueprint/milestones.json")["nodes"]}
    final_catalogue = read_json(repo, "blueprint/atomic/catalogue.json")
    final_candidates = {n["id"]: n for n in final_catalogue["nodes"]}
    final_audit = read_json(repo, "blueprint/evidence/complete-source-audit.json")
    final_references = read_json(repo, "blueprint/math-references.json")
    require(set(final_nodes) == set(old_nodes) and set(final_candidates) == set(old_candidates),
            "Action identities changed")
    for key in old_nodes:
        if key != ACTION:
            require(final_nodes[key] == old_nodes[key], "Unrelated active action changed: " + key)
    for key in old_candidates:
        if key != ACTION:
            require(final_candidates[key] == old_candidates[key], "Unrelated catalogue action changed: " + key)
    authorized_fields = {"status", "conditionalOn", "files", "evidence"}
    require({k: v for k, v in final_nodes[ACTION].items() if k not in authorized_fields}
            == {k: v for k, v in old_action.items() if k not in authorized_fields},
            "An unauthorized original action field changed")
    require(final_nodes[ACTION] == action, "The builder changed the reviewed action")
    require(final_nodes[ACTION] == final_candidates[ACTION], "Catalogue/active action differ")
    require({k: v for k, v in final_audit["activeContracts"].items() if k != ACTION}
            == {k: v for k, v in old_contracts.items() if k != ACTION}, "Unrelated source review changed")
    require({k: v for k, v in final_catalogue["sourceEvidence"].items() if k != "nativeContinuationUniversal"}
            == old_source_evidence, "Unrelated source-evidence packet changed")
    require(final_references["sources"] == old_refs["sources"]
            and final_references["references"] == old_refs["references"]
            and {k: v for k, v in final_references["nodes"].items() if k != ACTION}
            == {k: v for k, v in old_refs["nodes"].items() if k != ACTION}, "Unrelated mathematical reference changed")
    after = snapshot(repo)
    require(all(after.get(path) == before[path] for path in FROZEN), "Frozen graph/layout bytes changed")
    require(all(after.get(path) == digest for path, digest in before.items() if path.endswith(".lean")),
            "A Lean source changed during integration")
    changed = {path for path in before.keys() | after.keys() if before.get(path) != after.get(path)}
    allowed = METADATA | RENDERED | set(evidence_paths)
    require(changed <= allowed and all(path in after for path in changed),
            "Unrelated, historical-rendered, or deleted file changed: " + repr(sorted(changed - allowed)))
    integration_result = {
        "schema": "native-continuation-universal-guarded-integration/v1",
        "status": "accepted-blueprint-integration-candidate",
        **integration,
        "builder": {"command": [sys.executable, "blueprint/build.py"], "exit_code": 0,
                    "log": BUILD_LOG, "log_sha256": sha(build_log)},
        "frozenSha256": {path: before[path] for path in sorted(FROZEN)},
        "unchangedOtherActiveActions": len(old_nodes) - 1,
        "unchangedOtherCatalogueActions": len(old_candidates) - 1,
        "allLeanSourcesUnchanged": True,
        "unchangedHistoricalRenderedPages": ["blueprint/archived.html", "blueprint/bundled.html"],
        "changedFilesBeforeThisReport": {
            path: {"before_sha256": before.get(path), "sha256": after[path]}
            for path in sorted(changed)
        },
        "acceptanceBoundary": "Independent seven-root proof evidence is retained unchanged; this program only checks its source/configuration applicability and the single-action blueprint integration. No Lean replay, Git commit/push/ref update, or unconditional same-L Fredholm claim occurs.",
    }
    put(repo, INTEGRATION_REPORT, pretty(integration_result))
    final = snapshot(repo)
    changed = {path for path in before.keys() | final.keys() if before.get(path) != final.get(path)}
    require(changed <= allowed and FROZEN.isdisjoint(changed), "Final allowed-file boundary failed")
    output.mkdir(parents=True)
    publish = sorted(changed | set(evidence_paths))
    for path in publish:
        put(output, path, safe(repo, path).read_bytes())
    put(output, "paths.json", pretty(publish))
    put(output, "context.json", pretty({
        "schema": "continuation-universal-integrated-output-context/v1",
        "status": "accepted-blueprint-integration-candidate",
        "integration_head": args.expected_head, "proof_source_commit": report["proof_source_commit"],
        "producer_run_id": report["provider"]["run_id"],
        "review_run_id": report["independent_review"]["run_id"],
        "reviewer_head": report["independent_review"]["reviewer_head"],
        "integration_helper_sha256": sha(Path(__file__).read_bytes()),
        "paths": len(publish), "status_counts": after_counts,
        "integration_report": INTEGRATION_REPORT,
    }))
    print("CONTINUATION_BLUEPRINT_INTEGRATION_SUCCESS " + json.dumps({
        "integration_head": args.expected_head, "action": ACTION, "status": "conditional",
        "changed_paths": len(changed), "publish_paths": len(publish),
        "project_sources_checked": len(foundation["project_modules"]),
        "status_counts": after_counts,
    }, sort_keys=True), flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--evidence-output", type=Path, required=True)
    parser.add_argument("--expected-head", required=True)
    parser.add_argument("--output", type=Path, required=True)
    main(parser.parse_args())

