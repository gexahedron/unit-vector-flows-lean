#!/usr/bin/env python3
"""Offline additional binding of a reported static project closure to one proof census.

The caller must independently authenticate BOTH runs, exact jobs, executed controls
and artifacts before filling --inputs and supplying its digest. A digest alone is
not that authentication. Invoke this only after the unchanged qualified evidence
checker and bounded 23-source census succeed; supply their actual output digests.
No network, Lean, Git mutation, archive extraction, or publication occurs here.
Original Lean headers are not reparsed: their authenticated recorded graph is checked.
No runtime identifiers or artifact/map digests are embedded in this source.
"""
from pathlib import Path
import argparse, contextlib, hashlib, json, re, stat, sys, types, zipfile

REPO = "gexahedron/unit-vector-flows-lean"
PROFILE = "compactness-selection-qualified"
CODE = {
    "common": {"git_blob": "ac761816a9a4167f7b99e4182bbc66177068579b",
               "sha256": "bb2579da7b18a9607591b157ee6dbe03d0dc497a012c8899df792f3ca2b38a44", "bytes": 29299},
    "closure": {"git_blob": "d531b8e4600f357abe95618aa0ca3b9b61256f03",
                "sha256": "6d6e7a7e5a52eafede6f77375486eebb736fbf60d6215e0a88e1d389347a89e1", "bytes": 23098},
}
PATHS = {
    "flat": "selection-compatibility/selection-inherited-source-sha256.json",
    "rich": "selection-compatibility/selection-inherited-sources.json",
    "closure": "selection-compatibility/selection-static-project-header-closure.json",
    "compatibility": "selection-compatibility/selection-static-project-compatibility.json",
    "configuration": "selection-compatibility/selection-locked-configuration.json",
    "proof_git": "selection-compatibility/proof-complete-git-paths.json",
    "main_git": "selection-compatibility/main-complete-git-paths.json",
    "baseline": "snapshot-provenance/baseline-verification.json",
    "execution": "execution-identity.json",
}
PROOF_LIMIT = 512 * 1024**2
BASELINE_LIMIT = 128 * 1024**2

class Refused(ValueError):
    pass

def need(ok, message):
    if not ok:
        raise Refused(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def js(data):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=pairs)

def canonical(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def regular(path):
    need(path.is_file() and not path.is_symlink()
         and not any(p.is_symlink() for p in path.parents), "Non-regular input path")
    return path

def digest_file(path):
    digest = hashlib.sha256()
    with regular(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024**2), b""):
            digest.update(block)
    return digest.hexdigest()

def hex_value(value, length):
    need(isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(length) + "}", value),
         "Invalid hexadecimal identity")

def pin(value, limit):
    need(isinstance(value, dict) and value.keys() == {"bytes", "sha256"},
         "A byte count and independent SHA256 are required")
    need(type(value["bytes"]) is int and 0 < value["bytes"] <= limit, "Invalid byte bound")
    hex_value(value["sha256"], 64)

def pinned_file(path, value, limit):
    pin(value, limit)
    need(regular(path).stat().st_size == value["bytes"]
         and digest_file(path) == value["sha256"], "File differs from independent pin")

def checked_bytes(path, digest, limit):
    hex_value(digest, 64)
    need(regular(path).stat().st_size <= limit, "Input exceeds bound")
    data = path.read_bytes()
    need(sha(data) == digest, "Input digest differs")
    return data

def load_code(path, kind):
    expected = CODE[kind]
    data = checked_bytes(path, expected["sha256"], 128 * 1024)
    need(len(data) == expected["bytes"] and blob(data) == expected["git_blob"],
         "Reviewed source-code identity differs")
    module = types.ModuleType("pinned_" + kind + "_full_map_reader")
    module.__file__ = str(path)
    # Execute the exact bytes just checked, without a second source-file read.
    exec(compile(data, str(path), "exec"), module.__dict__)
    return module

def identity_inputs(inputs, profile):
    need(inputs["schema"] == "trine-selection-full-map-binding-inputs/v1"
         and inputs["repository"] == REPO
         and inputs["authority"] == "independently-authenticated-before-invocation",
         "Wrong external binding-input schema")
    proof, baseline = inputs["proof"], inputs["baseline"]
    need(proof["source_commit"] == profile.PROOF
         and proof["profile"] == PROFILE, "Wrong selected mathematical source/profile")
    for context in (proof, baseline):
        for key in ("run_id", "run_attempt", "job_id", "artifact_id"):
            need(type(context[key]) is int and context[key] > 0, "Invalid external numeric identity")
        need(context["run_status"] == context["job_status"] == "completed"
             and context["job_conclusion"] == "success", "External selected job has not succeeded")
        need(isinstance(context["run_conclusion"], str) and context["run_conclusion"],
             "Actual overall run conclusion is missing")
        hex_value(context["control_commit"], 40)
        hex_value(context["workflow_sha256"], 64)
    need(baseline["run_conclusion"] == "success", "Baseline run has not succeeded")
    need(proof["artifact_name"] ==
         "trine-6e3577-evidence-" + profile.PROOF + "-" + str(proof["run_attempt"]),
         "Proof artifact is not the selected source evidence")
    need(baseline["artifact_name"] ==
         "trine-selection-baseline-" + str(baseline["run_id"]) + "-" + str(baseline["run_attempt"]),
         "Wrong source-only baseline artifact")
    hex_value(baseline["commit"], 40)
    hex_value(baseline["tree"], 40)
    hex_value(baseline["helper_sha256"], 64)
    pin(proof["archive"], PROOF_LIMIT)
    pin(baseline["archive"], BASELINE_LIMIT)
    pin(baseline["inventory"], 128 * 1024)
    need(set(baseline["files"]) == set(PATHS.values()), "Required baseline payload pin set differs")
    for value in baseline["files"].values():
        pin(value, 32 * 1024**2)
    return proof, baseline

def baseline_zip_bounds(path, common):
    with zipfile.ZipFile(path) as archive:
        rows = archive.infolist()
        need(len(rows) <= 256, "Baseline ZIP member bound")
        seen, total, count = set(), 0, 0
        for info in rows:
            name = common.safe_name(info.filename.rstrip("/") if info.is_dir() else info.filename)
            need(name not in seen, "Duplicate baseline ZIP path")
            seen.add(name)
            mode = stat.S_IFMT(info.external_attr >> 16)
            need(mode in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG)),
                 "Baseline ZIP has a symlink or special member")
            need(not info.flag_bits & 1 and info.compress_type in
                 (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "Unsupported baseline ZIP encoding")
            if not info.is_dir():
                count += 1
                total += info.file_size
                need(0 <= info.file_size <= 32 * 1024**2, "Baseline member exceeds bound")
        need(0 < count <= 33 and total <= 97 * 1024**2, "Baseline payload bound")

@contextlib.contextmanager
def evidence(common, path, expected_digest):
    value = common.Evidence.__new__(common.Evidence)
    try:
        common.Evidence.__init__(value, path, expected_digest)
        yield value
    finally:
        if hasattr(value, "zip"):
            value.zip.close()

def baseline_documents(archive, context):
    inventory_bytes = archive.read("inventory.json")
    need(len(inventory_bytes) == context["inventory"]["bytes"]
         and sha(inventory_bytes) == context["inventory"]["sha256"],
         "Baseline inventory differs from independent pin")
    inventory = archive.inventory
    need(inventory["schema"] == "trine-selection-direct-git-baseline-reports/v1"
         and inventory["state"] == "BASELINE_BUILT_STATIC_PROJECT_COMPATIBILITY_OBSERVED_NOT_ACCEPTED"
         and inventory["baselineCommit"] == context["commit"]
         and inventory["baselineTree"] == context["tree"]
         and inventory["proofAcceptance"] is False and inventory["promotionPerformed"] is False,
         "Baseline inventory identity/scope differs")
    documents = {}
    for label, path in PATHS.items():
        expected = context["files"][path]
        need(inventory["files"][path] == expected, "Independent payload pin conflicts with inventory")
        data = archive.read(path)
        need(len(data) == expected["bytes"] and sha(data) == expected["sha256"],
             "Consumed baseline payload differs from independent pin")
        documents[label] = js(data)
    return documents, inventory

def validate_maps(doc, inventory, context, profile):
    closure, compatibility, baseline, execution = (
        doc["closure"], doc["compatibility"], doc["baseline"], doc["execution"])
    need(inventory["proofSourceCommit"] == profile.PROOF, "Baseline source scope differs")
    need(execution["schema"] == "trine-selection-baseline-execution/v1"
         and execution["repository"] == REPO and execution["runId"] == str(context["run_id"])
         and execution["attempt"] == str(context["run_attempt"])
         and execution["controlCommit"] == context["control_commit"]
         and execution["helperSha256"] == context["helper_sha256"]
         and execution["workflowSha256"] == context["workflow_sha256"]
         and execution["baseCommit"] == context["commit"] and execution["baseTree"] == context["tree"]
         and execution["proofSourceCommit"] == profile.PROOF
         and execution["proofSourceTree"] == profile.PROOF_TREE
         and execution["closureHelperPin"] == {
             "gitBlobSha": CODE["closure"]["git_blob"],
             "sha256": CODE["closure"]["sha256"], "bytes": CODE["closure"]["bytes"]},
         "Authenticated baseline execution identity differs")
    need(baseline["baseCommit"] == context["commit"] and baseline["rootTreeSha"] == context["tree"]
         and type(baseline["exitCode"]) is int and baseline["exitCode"] == 0
         and baseline["command"] == "python3 blueprint/build.py"
         and baseline["inputChangesAfterBuild"] == []
         and baseline["completeTrackedByteAndModeInventoryVerified"] is True
         and baseline["allPeerMetadataPreservedByteForByte"] is True,
         "Genuine baseline builder verification is missing")
    for value in (closure, compatibility):
        need(value["sourceCommit"] == profile.PROOF and value["sourceTree"] == profile.PROOF_TREE
             and value["mainCommit"] == context["commit"] and value["mainTree"] == context["tree"]
             and value["roots"] == list(profile.ROOTS),
             "Static source/main/root scope differs")
        need(value["externalPackageFilesRecursivelyInspected"] is False
             and value["actualRecursiveCompilerImportClosureClaimed"] is False,
             "Static observation silently widened its boundary")
    need(closure["schema"] == "trine-selection-static-project-header-closure/v1"
         and compatibility["schema"] == "trine-selection-static-project-compatibility/v1"
         and compatibility["state"] == "SOURCE_ONLY_STATIC_OBSERVATION_NOT_ACCEPTANCE"
         and compatibility["proofAccepted"] is False and compatibility["promotionPerformed"] is False
         and compatibility["finalFreshIntegrationCIRequired"] is True
         and compatibility["initialAndFinalSourceChecksPassed"] is True
         and compatibility["allInheritedBytesGitBlobsAndModesEqualPinnedMain"] is True
         and compatibility["allLockedCompilerPackageConfigBytesAndModesEqual"] is True
         and compatibility["ownedSourcePins"] == profile.OWNED,
         "Static compatibility scope or completed comparisons differ")
    closure_files = {PATHS[label].split("/", 1)[1]
                     for label in ("flat", "rich", "closure", "configuration", "proof_git", "main_git")}
    need(set(compatibility["files"]) == closure_files, "Complete closure payload pin set differs")
    for path, value in compatibility["files"].items():
        full = "selection-compatibility/" + path
        need(inventory["files"][full] == value, "Closure inventory conflicts with authenticated baseline")
    need(compatibility["lockedConfiguration"] == doc["configuration"]
         and set(doc["configuration"]) == set(profile.CONFIG), "Locked configuration inventory differs")
    for path, expected in profile.CONFIG.items():
        need(doc["configuration"][path] == dict(expected, identicalOnPinnedMain=True),
             "Locked source configuration differs")
        for tree in (doc["proof_git"], doc["main_git"]):
            need(tree[path] == {k: expected[k] for k in ("gitBlobSha", "mode")},
                 "Locked configuration Git inventory differs")
    modules = closure["modules"]
    need(isinstance(modules, dict) and modules, "Missing project graph")
    expected_rich, owned, graph, external, implicit = {}, {}, {}, set(), []
    for name, row in modules.items():
        need(profile.project(name) and re.fullmatch(
            r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", name),
            "Invalid project module")
        path = name.replace(".", "/") + ".lean"
        need(row["path"] == path and type(row["owned"]) is bool
             and type(row["implicitInit"]) is bool and type(row["bytes"]) is int
             and row["bytes"] >= 0 and row["mode"] in ("100644", "100755"),
             "Invalid module record")
        hex_value(row["sha256"], 64)
        hex_value(row["gitBlobSha"], 40)
        expected_git = {key: row[key] for key in ("gitBlobSha", "mode")}
        need(doc["proof_git"][path] == expected_git, "Module differs from complete proof Git inventory")
        if row["owned"]:
            owned[path] = {key: row[key] for key in ("gitBlobSha", "mode", "bytes", "sha256")}
        else:
            need(doc["main_git"][path] == expected_git, "Inherited current-main Git identity differs")
            expected_rich[path] = {key: value for key, value in row.items() if key not in ("path", "owned")}
        need(isinstance(row["imports"], list) and all(isinstance(d, str) and re.fullmatch(
            r"[A-Za-z_][A-Za-z0-9_\']*(?:\.[A-Za-z_][A-Za-z0-9_\']*)*", d) for d in row["imports"]),
             "Invalid recorded import list")
        graph[name] = row["imports"]
        if row["implicitInit"]:
            implicit.append(name)
        for dependency in row["imports"]:
            if profile.project(dependency):
                need(dependency in modules, "Recorded project import missing from full graph")
            else:
                dep_path = dependency.replace(".", "/") + ".lean"
                need(dep_path not in doc["proof_git"] and dep_path not in doc["main_git"],
                     "Ambiguous external/project boundary")
                external.add(dependency)
    need(owned == profile.OWNED and doc["rich"] == expected_rich, "Owned/richer inherited census differs")
    expected_flat = {path: row["sha256"] for path, row in expected_rich.items()}
    need(expected_flat and doc["flat"] == expected_flat, "Flat map differs from complete richer map")
    need(closure["imports"] == graph, "Parallel import graph differs")
    reachable, pending = set(), list(profile.ROOTS)
    while pending:
        name = pending.pop()
        if name in reachable:
            continue
        need(name in modules, "Missing declared root")
        reachable.add(name)
        pending.extend(d for d in graph[name] if profile.project(d))
    need(reachable == set(modules), "Graph has missing or unreachable project modules")
    boundary = external | ({"Init"} if implicit else set())
    need(closure["explicitExternalBoundary"] == sorted(external)
         and closure["externalBoundaryIncludingImplicitInit"] == sorted(boundary)
         and closure["implicitInitModules"] == sorted(implicit),
         "Recorded external/implicit-Init boundary differs")
    need(compatibility["traversedProjectModules"] == len(modules)
         and compatibility["ownedProjectModules"] == len(owned)
         and compatibility["inheritedProjectModules"] == len(expected_flat)
         and compatibility["explicitExternalModules"] == len(external)
         and compatibility["boundaryModulesIncludingImplicitInit"] == len(boundary)
         and compatibility["implicitInitModulesRecorded"] == len(implicit),
         "Reported static graph counts differ")
    return expected_flat, {
        "project_modules": len(modules), "owned_modules": len(owned),
        "inherited_modules": len(expected_flat), "explicit_external_modules": len(external),
        "boundary_modules_including_Init": len(boundary), "implicit_Init_modules": len(implicit)}

def prior_reports(report, bounded, context, report_pin, profile):
    need(report["status"] == "evidence-integrity-and-executed-audit-pass"
         and report["profile"] == PROFILE and report["source_commit"] == profile.PROOF
         and report["run_id"] == context["run_id"] and report["run_attempt"] == context["run_attempt"]
         and report["run_conclusion"] == context["run_conclusion"]
         and report["job_conclusion"] == "success"
         and report["artifact_sha256"] == "sha256:" + context["archive"]["sha256"]
         and report["control_commit"] == context["control_commit"]
         and report["control_sha256"] == context["workflow_sha256"],
         "Unchanged qualified checker report is missing or cross-wired")
    fresh = report["fresh_roots"]
    need(isinstance(fresh, list) and len(fresh) == len(profile.ROOTS)
         and set(fresh) == set(profile.ROOTS) and fresh[-1] == profile.ROOTS[-1],
         "Required fresh root scope or Check-last ordering differs")
    need(bounded["schema"] == "trine-qualified-selection-supplemental-source-census/v1"
         and bounded["state"] == "INDEPENDENT_ADDITIONAL_SOURCE_PINS_MATCH_SAME_ARCHIVE"
         and bounded["repository"] == REPO and bounded["source_commit"] == profile.PROOF
         and bounded["run_id"] == context["run_id"] and bounded["run_attempt"] == context["run_attempt"]
         and bounded["job_id"] == context["job_id"] and bounded["artifact_id"] == context["artifact_id"]
         and bounded["archive_sha256"] == "sha256:" + context["archive"]["sha256"]
         and bounded["archive_bytes"] == context["archive"]["bytes"]
         and bounded["unchanged_checker_report"] == report_pin
         and bounded["frozen_common_reader"] == CODE["common"]
         and bounded["original_checker_report_modified"] is False
         and bounded["frozen_2225_source_map_modified"] is False
         and bounded["recursive_completeness_claimed"] is False
         and bounded["new_mathematical_acceptance"] is False,
         "Original bounded receipt is missing, widened or cross-wired")
    need(bounded["bounded_review_scope"]["complete_recursive_closure"] is False
         and bounded["bounded_review_scope"]["frontier_exhausts_all_omissions"] is False
         and bounded["bounded_review_scope"]["checked_additional_paths"] == 23
         and len(bounded["independent_supplemental_pins"]) == 23,
         "The earlier bounded source scope changed")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("proof-archive", "baseline-archive", "inputs", "checker-report",
                 "bounded-receipt", "common-reader", "closure-profile", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in ("inputs-sha256", "checker-report-sha256", "bounded-receipt-sha256"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    need(not args.output.exists() and not args.output.is_symlink()
         and not any(p.is_symlink() for p in args.output.parents), "Output already exists or is a symlink")
    input_bytes = checked_bytes(args.inputs, args.inputs_sha256, 128 * 1024)
    inputs = js(input_bytes)
    common, profile = load_code(args.common_reader, "common"), load_code(args.closure_profile, "closure")
    proof, baseline = identity_inputs(inputs, profile)
    # Authenticate the entire baseline and preselected map BEFORE opening proof ZIP.
    pinned_file(args.baseline_archive, baseline["archive"], BASELINE_LIMIT)
    baseline_zip_bounds(args.baseline_archive, common)
    with evidence(common, args.baseline_archive, baseline["archive"]["sha256"]) as base:
        documents, inventory = baseline_documents(base, baseline)
        inherited, counts = validate_maps(documents, inventory, baseline, profile)
    checker_bytes = checked_bytes(args.checker_report, args.checker_report_sha256, 256 * 1024)
    bounded_bytes = checked_bytes(args.bounded_receipt, args.bounded_receipt_sha256, 128 * 1024)
    report_pin = {"bytes": len(checker_bytes), "sha256": sha(checker_bytes)}
    bounded_pin = {"bytes": len(bounded_bytes), "sha256": sha(bounded_bytes)}
    report, bounded = js(checker_bytes), js(bounded_bytes)
    prior_reports(report, bounded, proof, report_pin, profile)
    pinned_file(args.proof_archive, proof["archive"], PROOF_LIMIT)
    with evidence(common, args.proof_archive, proof["archive"]["sha256"]) as artifact:
        sources = artifact.shards("source-inputs", profile.PROOF)
        for path, digest in inherited.items():
            need(sources.get(path) == digest, "Inherited source census entry missing or conflicting")
        for path, expected in {**profile.OWNED, **profile.CONFIG}.items():
            need(sources.get(path) == expected["sha256"], "Owned/configuration source census differs")
        for path, expected in bounded["independent_supplemental_pins"].items():
            need(sources.get(path) == expected["sha256"],
                 "Bounded earlier source pin differs from the same proof census")
            if path in inherited:
                need(inherited[path] == expected["sha256"],
                     "Overlapping bounded and full inherited source hashes conflict")
        need(report["source_input_count"] == bounded["source_input_count"] == len(sources),
             "Earlier gates refer to another source census")
    # No old report is rewritten; preserve every input identity through the gate.
    need(args.inputs.read_bytes() == input_bytes and args.checker_report.read_bytes() == checker_bytes
         and args.bounded_receipt.read_bytes() == bounded_bytes, "Pinned input/report bytes changed")
    pinned_file(args.proof_archive, proof["archive"], PROOF_LIMIT)
    pinned_file(args.baseline_archive, baseline["archive"], BASELINE_LIMIT)
    receipt = {
        "schema": "trine-selection-full-static-map-source-binding/v1",
        "state": "FULL_RECORDED_STATIC_PROJECT_MAP_MATCHES_SAME_PROOF_SOURCE_CENSUS",
        "repository": REPO, "source_commit": profile.PROOF, "profile": PROFILE,
        "proof_run_id": proof["run_id"], "proof_run_attempt": proof["run_attempt"],
        "proof_job_id": proof["job_id"], "proof_artifact_id": proof["artifact_id"],
        "actual_overall_run_conclusion": proof["run_conclusion"], "selected_job_conclusion": "success",
        "proof_archive": proof["archive"], "baseline_archive": baseline["archive"],
        "baseline_commit": baseline["commit"], "baseline_tree": baseline["tree"],
        "baseline_run_id": baseline["run_id"], "baseline_run_attempt": baseline["run_attempt"],
        "baseline_job_id": baseline["job_id"], "baseline_artifact_id": baseline["artifact_id"],
        "external_input_manifest": {"bytes": len(input_bytes), "sha256": sha(input_bytes)},
        "baseline_inventory": baseline["inventory"], "baseline_payload_pins": baseline["files"],
        "unchanged_checker_report": report_pin, "unchanged_bounded_23_receipt": bounded_pin,
        "code_dependencies": CODE, "static_graph_counts": counts, "proof_source_input_count": len(sources),
        "all_inherited_owned_and_locked_configuration_source_hashes_match": True,
        "original_checker_and_bounded_receipt_bytes_preserved": True,
        "original_2225_map_and_23_pin_receipt_scope_changed": False,
        "baseline_map_selected_independently_before_proof_zip_access": True,
        "raw_Lean_headers_reparsed_here": False,
        "external_package_source_files_recursively_inspected": False,
        "actual_recursive_compiler_import_closure_claimed": False,
        "external_context_authenticated_here": False,
        "scope": "Relation between an independently authenticated fixed historical baseline's recorded static project graph and the same proof artifact source census. Caller authentication and all preceding checker gates are prerequisites.",
        "current_main_compatibility_inferred": False, "final_fresh_publication_CI_required": True,
    }
    data = canonical(receipt)
    need(len(data) <= 32 * 1024, "Compact binding receipt exceeds bound")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("xb") as stream:
        stream.write(data)
    print(json.dumps({"state": receipt["state"], "inherited_project_sources": len(inherited),
                      "receipt_bytes": len(data), "receipt_sha256": sha(data)}, sort_keys=True))

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print("Full static-map binding refused: " + type(error).__name__, file=sys.stderr)
        raise SystemExit(1)
