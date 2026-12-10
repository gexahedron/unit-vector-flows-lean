#!/usr/bin/env python3
"""Independent exact-source local standard-gate review and bounded evidence packet.

No compiler execution, cache writes, source changes, or remote writes.
Run only after the standard local_ci invocation has completed successfully.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import time

REPO = Path("/tmp/e964-arcs-gate")
STATE = REPO / ".lean-ci"
RECORDS = Path("/tmp/jain-e964-state")
DRAFT = Path("/workspace/scratch/e9641a6b7c58/evidence-draft")
RECOVERY = Path("/workspace/library-files/jain-6e96-recovery")
NATIVE = RECOVERY / "runtime/lean-4.36.0-linux"
CACHE = Path("/tmp/e964-arcs-private-cache")
OUT = RECORDS / "arc-local-gate-evidence"
ARCHIVE = RECORDS / "arc-local-gate-evidence.tar.gz"
HEAD = "da17d1ab922da4ea7aeef3fd003013a43df8fc7b"
HELPER_SHA = "d7e598219f90302299960c6f12fb617003a1e83840cdcdcba604d7be14649d9d"
EXPECTED = {
    "JainFirst/Topology/CompactPathArcsBasic.lean": "d6abd08cc350bcde05ca40e6005d976c1989b0ecb05baf29448c0eaba46b9741",
    "JainFirst/Topology/CompactPathArcsLocal.lean": "e37d9b394622892614387c57e1784740a1c73fcd6f29cd1760c0d1ac1e2b6499",
    "JainFirst/Topology/CompactPathArcs.lean": "77e9184b0056cb517e7d6577ff19fa0f12b166140379d86a4950a39b5ede09ff",
    "JainFirst/Topology/CompactPathArcsAudit.lean": "7d399c7f6489259983930f7bdd5c6f5a355bc765ad60380022e10828ab406330",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "ci/lean/contributions/compact-path-arcs-e964.json": "5abd9e6c7074c3bb7cec24226e07b20990e8d640528ca2d68ef6e84191623bbd",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28"
}

def require(value, message):
    if not value:
        raise RuntimeError(message)

def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def log_binding(path, expected, allow_text_normalization=False):
    raw = sha(path)
    if raw == expected:
        return {"sha256": raw, "receipt_encoding": "raw-bytes"}
    require(allow_text_normalization, "Exact log byte hash differs: " + str(path))
    normalized = hashlib.sha256(Path(path).read_text().encode()).hexdigest()
    require(normalized == expected, "Log content differs even after universal-newline normalization")
    return {"sha256": raw, "receipt_sha256": expected,
            "receipt_encoding": "Python-universal-newline-text"}

def main():
    started = time.time()
    helper = DRAFT / "compact_path_arcs_evidence_e964.py"
    require(sha(helper) == HELPER_SHA, "Reviewed pure checker changed")
    spec = importlib.util.spec_from_file_location("arc_receiver", helper)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)

    head = subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
    require(head == HEAD, "Private checkout is not the frozen source commit")
    before = {name: sha(REPO / name) for name in EXPECTED}
    require(before == EXPECTED, "Source/config/controller bytes differ")
    require(sha(NATIVE / "bin/lean") == m.COMPILER_SHA, "Native compiler bytes differ")
    invocation = read(RECORDS / "arc-gate-standard-fresh-invocation.json")
    expected_invocation = ["python3", "tools/lean/local_ci.py", "--repo", str(REPO),
        "--cache-dir", str(CACHE), "build", "--plan", str(STATE / "plan.json"),
        "--fresh", "--jobs", "1", "--memory-mib", "2048"]
    require(invocation["command"] == expected_invocation and invocation["exit_code"] == 0
            and invocation.get("abort") is None and invocation["sources_unchanged"] is True,
            "Actual unchanged local_ci invocation did not pass")
    require(invocation["source_hashes_before"] == invocation["source_hashes_after"] == EXPECTED,
            "Invocation source/controller stability differs")
    outer_log = log_binding(RECORDS / "arc-gate-standard-fresh-console.log",
                            invocation["console_sha256"], True)

    latest = read(STATE / "latest.json")
    run = Path(latest["run"])
    require(run.parent == STATE / "runs" and run.name.isdigit(), "Unexpected actual run directory")
    require(latest["status"] == "strict-roots-passed-review-required", "Latest standard gate is not strict success")
    plan = read(run / "plan.json")
    summary = read(run / "summary.json")
    strict = read(run / "strict-results.json")
    inherited = read(run / "strict-inherited.json")
    control_hashes = {name: sha(run / name) for name in
                      ["plan.json", "summary.json", "strict-results.json", "strict-inherited.json"]}
    require(read(STATE / "plan.json") == plan, "Submitted plan changed")
    require(plan["source_commit"] == HEAD and plan["base"] is None and plan["comparison_base"] is None
            and plan["changed_paths"] == [] and plan["whole_project"] is False
            and plan["action"] == "generic-topology--compact-path-arcs"
            and plan["roots"] == m.PLAN_ROOTS and plan["audits"] == [m.AUDIT]
            and plan["source_sha256"] == m.SOURCES, "Exact local plan differs")
    require(summary["plan"] == plan and summary["exit_code"] == 0
            and summary["status"] == "strict-roots-passed-review-required",
            "Actual standard-driver summary is not strict success")
    identity = summary["identity"]
    require(identity["compiler_sha256"] == m.COMPILER_SHA and identity["configuration"] == m.CONFIG
            and identity["platform"] == "Linux" and identity["architecture"] == "x86_64",
            "Compiler/configuration identity differs")
    require(hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32] == m.ABI,
            "Compiler ABI differs")
    require(strict["audits"] == [m.AUDIT] and [r["module"] for r in strict["records"]] == m.ROOTS
            and strict["acceptance"] == "compiler-results-only-independent-audit-review-required",
            "Strict scope/order/acceptance boundary differs")
    require(inherited["owned_roots"] == m.PLAN_ROOTS and inherited["inputs_stable"] is True
            and inherited["acceptance"] == "dependency-progress-only" and inherited["borrowed"] == {},
            "Standalone topology gate borrowed another project module")

    provenance_path = RECORDS / "arc-gate-imported-artifact-review.json"
    require(sha(provenance_path) == "a92a81344b11d32f8a5a947d3e07f33959cf811a726d2aeb88c138cd9c289d50",
            "Independently reviewed full provenance JSON changed")
    provenance = read(provenance_path)
    require(provenance["status"] == "MATCHED_AUTHENTICATED_DONOR_INPUTS"
            and provenance["module_count"] == 1462
            and provenance["current_recipe_mappings_checked"] == 1462
            and provenance["unique_cache_artifacts_checked"] == 10234
            and provenance["private_outputs_checked"] == 10234
            and provenance["private_output_bytes_checked"] == 1290774740
            and provenance["failures"] == [], "Imported-artifact review is incomplete")
    require(provenance["original_donor_marker_sha256"] ==
            "9754541b82c661de2f9d0bf3d7665b5acdf11cb5e78d0b3fd16b78209cd7687b"
            and provenance["derived_marker_sha256"] ==
            "108c08fda53e8b8952085efb99f168d246afa39531f65960de7cb9294d0cd6e5",
            "Imported-artifact review lost its donor bindings")
    require(sha(RECORDS / "arc-gate-native-preflight.json") == provenance["preflight_receipt_sha256"]
            and sha(RECORDS / "arc-gate-imports.json") == provenance["query_sha256"],
            "Provenance inputs changed")
    preflight = read(RECORDS / "arc-gate-native-preflight.json")
    require(preflight["exit_code"] == 0 and preflight["abort"] is None
            and preflight["sources_unchanged"] is True and "--no-build" in preflight["command"],
            "Native current-recipe no-build admission did not pass")
    preflight_log = log_binding(RECORDS / "arc-gate-native-preflight.log", preflight["log_sha256"], True)
    private_preflight = read(RECORDS / "arc-gate-private-cache-preflight.json")
    require(private_preflight["exit_code"] == 0 and private_preflight["abort"] is None
            and private_preflight["cache_parent_initially_absent"] is True
            and private_preflight["sources_unchanged"] is True
            and private_preflight["private_outputs_verified_unchanged"] == 10234
            and private_preflight["new_native_cache_artifacts_matched"] == 10234
            and private_preflight["verified_private_bytes"] == 1290774740
            and private_preflight["failures"] == []
            and private_preflight["original_provenance_review_sha256"] == sha(provenance_path)
            and private_preflight["environment"]["LAKE_CACHE_DIR"] == str(CACHE / m.ABI)
            and "--no-build" in private_preflight["command"],
            "Approved private-cache native admission/provenance differs")
    private_preflight_log = log_binding(RECORDS / "arc-gate-private-cache-preflight.log",
                                       private_preflight["log_sha256"], True)
    private_rows = {row["path"]: row for row in provenance["private_outputs"]}
    private_inputs = {path: row["sha256"] for path, row in private_rows.items()}
    trace_rows = {
        str(REPO / ".lake/packages" / row["package"] / ".lake/build/lib/lean" /
            Path(*row["module"].split("."))) + ".trace": row
        for row in provenance["mapping_rows"]}
    derived_native_metadata = {}
    require(len(private_inputs) == 10234 and
            all(row["matches_original"] and row["matches_current_cache"] for row in provenance["private_outputs"]),
            "Private imported byte inventory is not exact/unique")

    fresh = str(run / "strict") + "/"
    verified_outputs, earlier, input_hashes, verified_logs = {}, set(), {}, {}
    input_counts = {}
    previous_end = summary["started_unix"]
    for row in strict["records"]:
        module = row["module"]
        require(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True
                and row["compiler_sha256"] == m.COMPILER_SHA
                and row["source_sha256"] == m.SOURCES[module], "Strict root failed or changed: " + module)
        require(row["started_unix"] >= previous_end - 0.001 and row["elapsed_seconds"] >= 0,
                "Fresh compilation chronology differs")
        previous_end = row["started_unix"] + row["elapsed_seconds"]
        stem = module.replace(".", "/")
        tail = ["-DwarningAsError=true", "-j1", "-M2048", "-o", fresh + stem + ".olean",
                "-i", fresh + stem + ".ilean", str(REPO / (stem + ".lean"))]
        require(row["command"] == [str(STATE / "toolchains" / m.ABI / "bin/lean"), *tail]
                and row["compiler_command"] == [str(NATIVE / "bin/lean"), *tail],
                "Actual standard gated compiler invocation differs")
        require(sha(run / "logs" / (module + ".log")) == row["log_sha256"], "Strict log hash differs")
        verified_logs["logs/" + module + ".log"] = row["log_sha256"]
        own_imports, imported_oleans = m.validate_owned_imports(
            module, row["imports_sha256"], verified_outputs, earlier, fresh)
        counts = {"fresh_owned_companions": len(own_imports),
                  "fresh_owned_olean_modules": sorted(imported_oleans),
                  "authenticated_package_companions": 0, "derived_native_metadata_companions": 0,
                  "pinned_distribution_companions": 0}
        for path, digest in row["imports_sha256"].items():
            if path not in input_hashes:
                require(sha(path) == digest, "Actual recorded import bytes changed: " + path)
                input_hashes[path] = digest
            require(input_hashes[path] == digest, "Import hash changed between roots")
            if path in own_imports:
                continue
            if path.startswith(str(REPO / ".lake/packages") + "/"):
                if path in private_inputs:
                    require(private_inputs[path] == digest, "Package import differs from authenticated donor: " + path)
                    counts["authenticated_package_companions"] += 1
                elif path.endswith(".hash") and path[:-5] in private_rows:
                    artifact = private_rows[path[:-5]]
                    native_hash = Path(artifact["cache_path"]).name.split(".", 1)[0]
                    require(Path(path).read_text() == native_hash,
                            "Derived native hash sidecar differs from its authenticated artifact")
                    derived_native_metadata[path] = {
                        "kind": "native-output-hash-sidecar", "sha256": digest,
                        "artifact_path": path[:-5], "artifact_sha256": artifact["sha256"],
                        "authenticated_cache_path": artifact["cache_path"],
                        "native_output_hash": native_hash}
                    counts["derived_native_metadata_companions"] += 1
                elif path.endswith(".trace") and path in trace_rows:
                    trace = trace_rows[path]
                    require(digest == trace["current_trace_sha256"]
                            and read(path)["depHash"] == trace["dep_hash"],
                            "Native recipe trace differs from independently reviewed admission")
                    derived_native_metadata[path] = {
                        "kind": "native-recipe-trace", "sha256": digest,
                        "module": trace["module"], "package": trace["package"],
                        "dependency_hash": trace["dep_hash"],
                        "authenticated_mapping_path": trace["path"],
                        "authenticated_mapping_sha256": trace["sha256"]}
                    counts["derived_native_metadata_companions"] += 1
                else:
                    require(False, "Unaccounted package import without compiled-byte or native-metadata binding: " + path)
            else:
                require(Path(path).resolve().is_relative_to(NATIVE / "lib/lean"),
                        "Unaccounted external import: " + path)
                counts["pinned_distribution_companions"] += 1
        require("strict/" + stem + ".olean" in row["outputs_sha256"]
                and "strict/" + stem + ".ilean" in row["outputs_sha256"], "Fresh outputs missing")
        for relative, digest in row["outputs_sha256"].items():
            require(relative.startswith("strict/") and
                    m.owned_output_module(relative[len("strict/"):]) == module,
                    "Unowned output in strict receipt")
            path = run / relative
            require(path.is_file() and not path.is_symlink() and sha(path) == digest,
                    "Fresh output bytes differ from receipt: " + relative)
            require(relative not in verified_outputs, "Fresh output counted twice")
            verified_outputs[relative] = digest
        input_counts[module] = counts
        earlier.add(module)
    require(previous_end <= summary["finished_unix"] + 0.001, "Fresh records exceed summary interval")
    require(sum(row["kind"] == "native-output-hash-sidecar" for row in derived_native_metadata.values()) == 60
            and sum(row["kind"] == "native-recipe-trace" for row in derived_native_metadata.values()) == 10,
            "Derived native metadata inventory differs")
    actual_outputs = {p.relative_to(run).as_posix() for p in (run / "strict").rglob("*") if p.is_file()}
    require(actual_outputs == set(verified_outputs), "Fresh output inventory differs")
    audit = m.validate_audit((run / "logs" / (m.AUDIT + ".log")).read_text())
    require({name: sha(REPO / name) for name in EXPECTED} == before, "Sources changed during independent review")

    # Preserve the complete owned outputs and readable receipts. External cached
    # package bytes are represented by their full authenticated provenance map;
    # the 1.29GiB import closure is deliberately not copied into this packet.
    require(not OUT.exists() and not ARCHIVE.exists(), "Refusing an existing evidence packet")
    OUT.mkdir()
    retained_bytes = 0
    def retain(source, relative):
        nonlocal retained_bytes
        source = Path(source)
        require(source.is_file() and not source.is_symlink(), "Nonregular retained input: " + str(source))
        retained_bytes += source.stat().st_size
        require(source.stat().st_size <= 16 * 1024**2 and retained_bytes <= 64 * 1024**2,
                "Retained evidence exceeds bounded size")
        target = OUT / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        require(sha(source) == sha(target), "Copied evidence changed: " + relative)
    for name in EXPECTED:
        retain(REPO / name, "source/" + name)
        require(sha(OUT / "source" / name) == EXPECTED[name], "Copied source lost its frozen binding")
    for path in sorted(run.rglob("*")):
        if path.is_file():
            relative = path.relative_to(run).as_posix()
            retain(path, "gate/" + relative)
            expected_digest = verified_outputs.get(relative, verified_logs.get(relative, control_hashes.get(relative)))
            if expected_digest is not None:
                require(sha(OUT / "gate" / relative) == expected_digest,
                        "Copied fresh output/log/receipt changed after review")
    for name in ["arc-gate-standard-fresh-invocation.json", "arc-gate-standard-fresh-console.log",
                 "arc-gate-native-preflight.json", "arc-gate-native-preflight.log",
                 "arc-gate-private-cache-preflight.json", "arc-gate-private-cache-preflight.log",
                 "arc-gate-imported-artifact-review.json", "arc-gate-imports.json",
                 "arc-gate-import-query-record.json", "arc-gate-source-materialization.json",
                 "arc-gate-plan-command.json", "arc-gate-plan.log",
                 "check-arc-imported-provenance.py"]:
        retain(RECORDS / name, "provenance/" + name)
    for name in ["recovery-authenticated-provider-metadata.json", "recovery-provider-metadata-binding.json"]:
        retain(DRAFT / name, "provenance/" + name)
    for name in ["runtime-recovery.json", "derived-checkpoint-receipt.json",
                 "standard-restore-receipt.json", "standard-restore.log"]:
        retain(RECOVERY / name, "provenance/cache-recovery/" + name)
    metadata_zip = RECOVERY / "metadata/identity-cache-aa863-metadata-48454284782-1.zip"
    require(metadata_zip.stat().st_size == 8855720 and sha(metadata_zip) ==
            "bafccbc2515ad9d1d4181875fcab12cc94395e62dcdd3467c46edb508d855e98",
            "Retained donor metadata ZIP differs from authenticated provider")
    retain(metadata_zip, "provenance/authenticated-donor-metadata.zip")
    for path in sorted(derived_native_metadata):
        relative = Path(path).relative_to(REPO / ".lake/packages").as_posix()
        retain(path, "provenance/native-lake-metadata/" + relative)
    retain(helper, "review/compact_path_arcs_evidence_e964.py")
    retain(Path(__file__), "review/review_arc_local_gate_e964.py")
    report = {
        "schema": "compact-path-arcs-independent-local-gate-review/v1",
        "status": "verified",
        "scope": "Exact four frozen sources, unchanged standard local_ci.py --fresh, current native Lake package admission, independently bound imported artifacts, fresh owned outputs and exhaustive actual-origin audit.",
        "acceptance_boundary": "Evidence consistency and successful standard local fresh gate. Mathematical original-contract review is separate; this record is not a hosted CI result and does not prove the entire Jain conjecture.",
        "source_commit": HEAD, "actual_run": str(run), "compiler_sha256": m.COMPILER_SHA,
        "abi": m.ABI, "identity": identity, "source_sha256": before,
        "actual_invocation": invocation["command"], "outer_console": outer_log,
        "preflight_log": preflight_log, "private_cache_preflight_log": private_preflight_log,
        "cache_parent": str(CACHE), "verified_import_paths": len(input_hashes),
        "import_counts": input_counts, "fresh_outputs_sha256": verified_outputs,
        "derived_native_metadata": derived_native_metadata,
        "imported_artifact_review_sha256": sha(provenance_path),
        "audit": audit, "pure_checker_sha256": HELPER_SHA,
        "independent_review_started_unix": started,
        "independent_review_finished_unix": time.time(),
        "reviewer_script_sha256": sha(Path(__file__)),
    }
    write(OUT / "review/verification.json", report)
    inventory = {p.relative_to(OUT).as_posix(): {"sha256": sha(p), "bytes": p.stat().st_size}
                 for p in sorted(OUT.rglob("*")) if p.is_file()}
    total = sum(v["bytes"] for v in inventory.values())
    require(total <= 64 * 1024**2, "Evidence packet exceeds 64MiB bound")
    write(OUT / "manifest.json", {"schema": "compact-path-arcs-local-evidence-packet/v1",
          "source_commit": HEAD, "files": inventory, "bytes": total,
          "manifest_self_excluded": True, "purpose": report["scope"]})
    with tarfile.open(ARCHIVE, "w:gz", compresslevel=6) as target:
        for path in sorted(OUT.rglob("*")):
            if path.is_file():
                target.add(path, arcname=path.relative_to(OUT).as_posix(), recursive=False)
    receipt = {"schema": "compact-path-arcs-local-evidence-archive/v1", "archive": str(ARCHIVE),
               "bytes": ARCHIVE.stat().st_size, "sha256": sha(ARCHIVE),
               "packet_manifest_sha256": sha(OUT / "manifest.json"),
               "verification_sha256": sha(OUT / "review/verification.json"),
               "retained_files_excluding_manifest": len(inventory),
               "unpacked_bytes_excluding_manifest": total, "source_commit": HEAD,
               "actual_run": str(run), "acceptance_boundary": report["acceptance_boundary"]}
    write(RECORDS / "arc-local-gate-evidence-archive.json", receipt)
    print(json.dumps(receipt, indent=2))

if __name__ == "__main__":
    main()
