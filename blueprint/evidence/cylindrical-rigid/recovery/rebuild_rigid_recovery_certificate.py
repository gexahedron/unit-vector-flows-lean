#!/usr/bin/env python3
"""Bind recovered historical Lean acceptances to the preserved/current sources.

This program does not invoke Lean, reconstruct an old certificate, manufacture a
missing receipt, or validate compiled artifact bytes.  A separately recorded
pinned-Lean source-header enumeration is optional input.  The NEW recovery gate
becomes complete only when an independent acceptance binds this generator, that
source enumeration, and the immutable recovery publication plan.

All writes are confined to --output (scratch by default).  Source files, archived
evidence, Git refs, and the original publication plan are read-only inputs.
"""

from __future__ import annotations

import argparse
import collections
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess


BASE = Path(__file__).resolve().parent
DEFAULT_WORKSPACE = Path("/workspace/scratch/e351f6a4b9b5")
EVIDENCE = "blueprint/evidence/cylindrical-rigid"
PUBLISHED_RECOVERY = EVIDENCE + "/recovery"
SOURCE_CHECKPOINT = "481df1b25d8aded0a1f9bfd00cad92abd284899d"
REVIEWED_BASE = "c6ebff43512cdb88be686060103a975560cfbca1"
RECOVERY_ARCHIVE = "dcca9715f0f20170b252f81d71812a34761b285d"
RECONCILED_SOURCE = "9c9628a167b93b7be7ee36a87811f7a0989d9174"
RECONCILED_MAIN = "65103110a281e88513087ecb57f88f1a3c68a298"
COMPILER_SHA256 = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
EMPTY_GIT_BLOB = "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
STD3 = {"propext", "Classical.choice", "Quot.sound"}
PARTS = (".olean.private", ".olean.server", ".ir.sig", ".olean", ".ilean", ".ir")
CONFIGS = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
PRIMARY_SUFFIXES = (
    "Isolation", "IsolationAudit", "Concentration", "Profiles", "ProfilesLiteral",
    "Necks", "Convergence", "Finiteness", "FinitenessLiteral", "Aligned", "Audit",
)
PRIMARY = ["JainFirst.Pairwise.NativeCylindricalRigid" + s for s in PRIMARY_SUFFIXES]
AUXILIARY = [
    "JainFirst.Unconditional.CrossBlock.Mass.BubbleCostSphere",
    "JainFirst.Unconditional.CrossBlock.Mass.Audit",
    "JainFirst.Unconditional.CrossBlock.Compactness.AuditP9",
    "JainFirst.Unconditional.CrossBlock.NodeSummaryAudit",
]
ROOTS = PRIMARY + AUXILIARY
REVIEW_SCOPE = "recovered-historical-acceptance-plus-current-source-reconciliation"


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def blob_sha1(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def canonical(data: object) -> bytes:
    return json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(
        ["git", "-C", str(repo), *args], env=dict(os.environ, GIT_OPTIONAL_LOCKS="0")
    )


def tree_blobs(repo: Path, ref: str) -> dict[str, str]:
    result = {}
    for row in git(repo, "ls-tree", "-rz", "--full-tree", ref).split(b"\0"):
        if row:
            header, path = row.split(b"\t", 1)
            _, kind, sha = header.split()
            if kind == b"blob":
                result[path.decode()] = sha.decode()
    return result


def file_binding(path: Path, published_path: str) -> dict:
    data = path.read_bytes()
    return {"path": published_path, "sha256": sha256(data), "gitBlobSha1": blob_sha1(data), "bytes": len(data)}


def module_path(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def artifact_parts(module: str, receipt: dict) -> dict[str, str]:
    stem = "/" + module.replace(".", "/")
    result = {}
    for path, digest in receipt["artifacts"].items():
        matches = [part for part in PARTS if path.endswith(stem + part)]
        require(len(matches) == 1, "Unexpected artifact path: " + path)
        require(matches[0] not in result, "Duplicate artifact part: " + module)
        result[matches[0]] = digest
    require(set(result) == set(PARTS), "Receipt does not bind six output parts: " + module)
    return result


def audit_rows(data: bytes, prefix: str) -> dict[str, list]:
    result = collections.defaultdict(list)
    for line in data.decode().splitlines():
        require(line.startswith(prefix), "Unexpected non-audit output: " + line[:120])
        tag, body = line.split(" ", 1)
        result[tag.removeprefix(prefix)].append(json.loads(body))
    return dict(result)


def build(args: argparse.Namespace) -> dict:
    repo = args.repo.resolve()
    artifact_root = args.artifact_root.resolve()
    head_before = git(repo, "rev-parse", "HEAD").decode().strip()
    require(head_before == RECONCILED_SOURCE, "Checkout HEAD differs from the reviewed reconciled source commit")
    origin_overrides = {}
    for spec in args.origin_root:
        require("=" in spec, "Source root overrides use ORIGIN=PATH")
        origin, path = spec.split("=", 1)
        require(origin and path and origin not in origin_overrides, "Invalid or repeated source root override")
        origin_overrides[origin] = Path(path).resolve()
    plan_bytes = args.publication_plan.read_bytes()
    plan = json.loads(plan_bytes)
    require(plan["sourceCheckpoint"] == SOURCE_CHECKPOINT, "Source checkpoint changed")
    require(plan["reviewedMain"] == REVIEWED_BASE, "Historical reviewed main changed")
    archive_path = "blueprint/evidence/cylindrical-rigid-upload-recovery"
    require(git(repo, "show", RECOVERY_ARCHIVE + ":" + archive_path + "/plan.json") == plan_bytes,
            "Publication plan is not the exact archived recovery plan")
    source_tree = tree_blobs(repo, SOURCE_CHECKPOINT)
    archive_tree = tree_blobs(repo, RECOVERY_ARCHIVE)
    require(git(repo, "rev-parse", SOURCE_CHECKPOINT + "^{tree}").decode().strip() == plan["sourceCheckpointTree"],
            "Source checkpoint tree differs from plan")
    for ref in (REVIEWED_BASE, RECONCILED_SOURCE, RECONCILED_MAIN):
        require(git(repo, "rev-parse", ref).decode().strip() == ref, "Missing immutable reference " + ref)

    entries = {row["path"]: row for row in plan["entries"]}
    blob_records = {row["sha"]: row for row in plan["blobs"]}
    require(len(entries) == 69 and len(blob_records) == 56, "Unexpected publication inventory")
    known_empty = []
    recovered = []
    unavailable = []
    recovered_bytes = {}
    for path, item in sorted(entries.items()):
        if item["sha"] == EMPTY_GIT_BLOB:
            raw = (artifact_root / path).read_bytes() if (artifact_root / path).exists() else b""
            require(raw == b"", "Known-empty historical log is nonempty: " + path)
            method = "canonical-empty-Git-blob-from-immutable-publication-plan"
            known_empty.append(path)
        else:
            meta = blob_records[item["sha"]]
            if not meta["uploadVerified"]:
                unavailable.append({"path": path, "gitBlobSha1": item["sha"], "bytes": meta["size"],
                                    "exactHistoricalBytesRecovered": False})
                continue
            raw = (artifact_root / path).read_bytes()
            require(len(raw) == meta["size"], "Recovered byte length mismatch: " + path)
            require(archive_tree.get(archive_path + "/objects/" + item["sha"]) == item["sha"],
                    "Recovered blob not bound by immutable recovery archive: " + path)
            method = "exact-nonempty-blob-preserved-in-recovery-archive"
        require(blob_sha1(raw) == item["sha"], "Recovered Git blob mismatch: " + path)
        recovered_bytes[path] = raw
        recovered.append({"originalPublicationPath": path, "gitBlobSha1": item["sha"], "sha256": sha256(raw),
                          "bytes": len(raw), "recoveryMethod": method,
                          "immutableArchiveReference": {
                              "commit": RECOVERY_ARCHIVE,
                              "path": archive_path + ("/plan.json" if item["sha"] == EMPTY_GIT_BLOB
                                                      else "/objects/" + item["sha"]),
                          }})
    require(len(recovered) == 60 and len(known_empty) == 13 and len(unavailable) == 9,
            "Unexpected recovered/missing evidence counts")
    historical_report_copies = {
        "blueprint/evidence/cylindrical-rigid.md": PUBLISHED_RECOVERY + "/historical-report.md",
        "blueprint/evidence/cylindrical-rigid-referee.md": PUBLISHED_RECOVERY + "/historical-referee.md",
    }
    bindings = {row["originalPublicationPath"]: {
        **row, "path": historical_report_copies.get(row["originalPublicationPath"], row["originalPublicationPath"])
    } for row in recovered}

    def historical_json(path: str) -> dict:
        return json.loads(recovered_bytes[path])

    configs = {name: sha256((repo / name).read_bytes()) for name in CONFIGS}
    for name in CONFIGS:
        require(blob_sha1((repo / name).read_bytes()) == source_tree[name], "Configuration changed: " + name)
    pins = historical_json(EVIDENCE + "/dependency-pins.json")
    require(pins["compiler_sha256"] == COMPILER_SHA256, "Historical compiler differs")
    require(pins["manifest_sha256"] == configs["lake-manifest.json"], "Historical manifest differs")
    historical_pins = {x["name"]: x["rev"] for x in pins["packages"]}
    manifest = json.loads((repo / "lake-manifest.json").read_bytes())
    require(len(historical_pins) == 10 and all(x["tracked_worktree_clean"] for x in pins["packages"]),
            "Historical pin record does not contain ten clean packages")
    require({x["name"]: x["rev"] for x in manifest["packages"]} == historical_pins,
            "Current manifest revisions differ from historical pin evidence")

    source_report = None
    source_rows = {}
    source_summary = None
    source_check = {"status": "pending", "sourceManifest": PUBLISHED_RECOVERY + "/source-closure.json",
                    "scope": "source/header/configuration/compiler/pin reconciliation only",
                    "projectProofCompilationPerformed": False,
                    "historicalCompiledOutputsRevalidated": False}
    if args.source_closure.exists() or args.source_summary.exists():
        require(args.source_closure.exists() and args.source_summary.exists(), "Partial source-only report")
        source_report = json.loads(args.source_closure.read_bytes())
        source_summary = json.loads(args.source_summary.read_bytes())
        source_sha = sha256(args.source_closure.read_bytes())
        require(source_summary["sourceManifestSha256"] == source_sha, "Source-only summary hash mismatch")
        require(source_summary["sourceManifestBytes"] == args.source_closure.stat().st_size, "Source-only byte count mismatch")
        for key in ("schema", "scope", "projectHeadBefore", "projectHeadAfter", "originalPublishedSourceCommit",
                    "compiler", "configurationSha256", "packagePins", "counts", "validation",
                    "sphereReverseConsumers", "historicalComparison"):
            require(source_summary[key] == source_report[key], "Source-only summary disagrees: " + key)
        require(source_report["schema"] == "gexahedron.cylindrical-rigid-source-recovery/v1", "Source-only schema changed")
        require(source_report["originalPublishedSourceCommit"] == SOURCE_CHECKPOINT, "Source-only checkpoint mismatch")
        require(source_report["projectHeadBefore"] == source_report["projectHeadAfter"] == RECONCILED_SOURCE,
                "Source-only enumeration was not stable at the reconciled source commit")
        require(source_report["roots"] == {"primary": PRIMARY, "auxiliary": AUXILIARY}, "Source-only roots mismatch")
        require(source_report["configurationSha256"] == configs, "Source-only config hashes mismatch")
        require(source_report["compiler"]["sha256"] == COMPILER_SHA256, "Source-only compiler mismatch")
        current_compiler = args.compiler or Path(source_report["compiler"]["path"])
        require(sha256(current_compiler.read_bytes()) == COMPILER_SHA256,
                "Current compiler bytes differ from preserved strict compiler")
        require({x["name"]: x["revision"] for x in source_report["packagePins"]} == historical_pins
                and all(x["trackedWorktreeClean"] for x in source_report["packagePins"]), "Source-only pins mismatch")
        required_true = ("completeSourceEnumeration", "allImportsResolvedToSources", "allHeadersParsedByPinnedLean",
                         "allProjectSourcesEqualOriginalPublishedGitBlobs", "allExternalSourcesEqualPinnedGitBlobs",
                         "allTenPinsMatchAndTrackedSourcesClean", "sourceHashesStableAcrossCollection",
                         "configurationAndCompilerStable")
        require(all(source_report["validation"][key] is True for key in required_true), "Source-only gate failed")
        require(all(source_report["validation"][key] is False for key in
                    ("projectProofCompilationPerformed", "historicalTransitiveArtifactManifestRecovered",
                     "historicalCompiledOutputsRevalidated")), "Source-only record exceeds its scope")
        require(source_report["columns"] == ["module", "origin", "sourceSha256", "directImportSha256"],
                "Source-only row schema changed")
        source_rows = {row[0]: row for row in source_report["rows"]}
        require(len(source_rows) == len(source_report["rows"]), "Duplicate source-only module rows")
        origin_counts = collections.Counter(row[1] for row in source_rows.values())
        require(dict(origin_counts) == source_report["counts"]["byOrigin"], "Source-only origin totals disagree")
        require(source_report["counts"]["allReachableSourceModules"] == len(source_rows) == 12605,
                "Unexpected complete source-only module count")
        require(source_report["counts"]["nonCore"] == 10180
                and source_report["counts"]["project"] == 1881
                and source_report["counts"]["externalPackages"] == 8299
                and source_report["counts"]["core"] == 2425, "Source-only component counts differ")
        collector = args.source_closure.parent / "collect_source_closure.py"
        parser = args.source_closure.parent / "ImportHeaders.lean"
        require(sha256(collector.read_bytes()) == source_summary["collectorSha256"], "Source collector changed")
        require(sha256(parser.read_bytes()) == source_summary["parserHelperSha256"]
                == source_report["parser"]["helperSha256"], "Source header parser changed")
        source_check = {
            "status": "passed-for-declared-source-only-scope",
            "manifest": file_binding(args.source_closure, PUBLISHED_RECOVERY + "/source-closure.json"),
            "summary": file_binding(args.source_summary, PUBLISHED_RECOVERY + "/source-closure-summary.json"),
            "collector": file_binding(collector, PUBLISHED_RECOVERY + "/collect_source_closure.py"),
            "headerParser": file_binding(parser, PUBLISHED_RECOVERY + "/ImportHeaders.lean"),
            "parserApi": source_report["parser"]["api"],
            "counts": source_report["counts"],
            "compiler": source_report["compiler"],
            "configurationSha256": configs,
            "packagePins": source_report["packagePins"],
            "validation": source_report["validation"],
            "coreBoundary": "The 2,425 core/Lake source files are separately enumerated from the installed distribution. They are additional to the 10,180 noncore source modules. Their lost historical compiled output bytes are not validated.",
            "scope": source_report["scope"],
        }

    checked_sources = {}
    unchecked_external = {}

    def check_source(module: str, expected: str) -> None:
        if module in checked_sources:
            require(checked_sources[module]["sha256"] == expected, "Conflicting historical source hash: " + module)
            return
        rel = module_path(module)
        if module.startswith("JainFirst.") or module == "JainFirst":
            path = repo / rel
            require(sha256(path.read_bytes()) == expected, "Current project source hash differs: " + module)
            require(source_tree.get(rel) == blob_sha1(path.read_bytes()), "Current source differs from published Git blob: " + module)
            origin = "project"
        elif source_report is not None:
            require(module in source_rows, "Receipt source absent from source-only closure: " + module)
            _, origin, actual_sha, _ = source_rows[module]
            require(actual_sha == expected, "Source-only hash differs from historical receipt: " + module)
            path = origin_overrides.get(origin, Path(source_report["origins"][origin]["sourceRoot"])) / rel
            require(sha256(path.read_bytes()) == expected, "Current external source differs: " + module)
        else:
            require(module not in unchecked_external or unchecked_external[module] == expected,
                    "Conflicting external source fingerprints: " + module)
            unchecked_external[module] = expected
            return
        if source_report is not None:
            require(source_rows[module][2] == expected, "Fresh source-only row mismatch: " + module)
        checked_sources[module] = {"module": module, "path": rel, "origin": origin, "sha256": expected}

    def check_inputs(inputs: dict) -> None:
        for key, expected in inputs.items():
            if key.startswith("source:"):
                check_source(key.removeprefix("source:"), expected)
            elif key.startswith("config:"):
                require(configs[key.removeprefix("config:")] == expected, "Receipt config mismatch: " + key)

    strict = {}
    strict_rows = []
    output_hashes = {}
    all_strict_sources = set()
    for module in ROOTS:
        rel = EVIDENCE + "/strict/" + module + ".json"
        log_rel = EVIDENCE + "/strict/" + module + ".log"
        receipt = historical_json(rel)
        require(receipt["module"] == module and receipt["verificationKind"] == "fresh-compiler",
                "Unexpected strict receipt module/kind: " + module)
        require(receipt["exit_code"] == 0 and receipt["stable"] is True
                and receipt["inputs_before"] == receipt["inputs_after"], "Strict receipt was not a stable success: " + module)
        require(receipt["warningAsError"] is True and "-DwarningAsError=true" in receipt["command"],
                "Strict receipt did not enable warnings as errors: " + module)
        require(receipt["compiler_sha256"] == COMPILER_SHA256 and receipt["all_six_artifacts"] is True,
                "Strict receipt compiler/output binding differs: " + module)
        require(sha256(recovered_bytes[log_rel]) == receipt["log_sha256"], "Strict log hash mismatch: " + module)
        check_inputs(receipt["inputs_before"])
        all_strict_sources.update(key.removeprefix("source:") for key in receipt["inputs_before"] if key.startswith("source:"))
        output_hashes[module] = artifact_parts(module, receipt)
        strict[module] = receipt
        strict_rows.append({
            "module": module, "scope": "primary" if module in PRIMARY else "auxiliary",
            "source": module_path(module), "sourceSha256": receipt["inputs_before"]["source:" + module],
            "receipt": bindings[rel], "log": bindings[log_rel],
            "historicalVerificationKind": receipt["verificationKind"], "historicalExitCode": 0,
            "historicalSeconds": receipt["seconds"], "historicalWarningAsError": True,
            "historicalStableInputs": True, "historicalCompilerSha256": COMPILER_SHA256,
            "historicalCommand": receipt["command"],
            "historicalInputSnapshotSha256": sha256(canonical(receipt["inputs_before"])),
            "historicalSixOutputHashes": output_hashes[module],
            "outputBytesRecoveredOrRevalidated": False, "freshProjectProofCompilation": False,
        })

    internal_edges = []
    inherited_artifact_keys = set()
    for module, receipt in strict.items():
        for key, expected in receipt["inputs_before"].items():
            if not key.startswith("artifact:"):
                continue
            value = key.removeprefix("artifact:")
            part = next((p for p in PARTS if value.endswith(p)), None)
            require(part is not None, "Unrecognized direct artifact key: " + key)
            producer = value[:-len(part)]
            if producer in output_hashes:
                require(output_hashes[producer][part] == expected, "Preserved receipt artifact edge mismatch: " + key)
                internal_edges.append({"consumer": module, "producer": producer, "part": part, "sha256": expected})
            else:
                inherited_artifact_keys.add(key)

    inventory_rel = EVIDENCE + "/audit-inventory.json"
    inventory = historical_json(inventory_rel)
    audit_log = EVIDENCE + "/strict/JainFirst.Pairwise.NativeCylindricalRigidAudit.log"
    rows = audit_rows(recovered_bytes[audit_log], "CYLINDRICAL_RIGID_")
    require(rows["AXIOMS"] == inventory["declarations"] and rows["ORIGIN"] == inventory["origins"]
            and rows["SUMMARY"] == [inventory["summary"]], "Recovered inventory does not equal historical audit log")
    declarations = inventory["declarations"]
    required = [row for row in declarations if row["required_public"]]
    require(len(declarations) == 191 and len({row["name"] for row in declarations}) == 191,
            "Unexpected declaration inventory or duplicate names")
    require(sum(row["private"] for row in declarations) == 137, "Private/generated count differs")
    require(len(required) == 28 and sum(row["kind"] == "theorem" for row in required) == 27,
            "Required public inventory differs")
    require([row["name"] for row in required if row["kind"] == "definition"] ==
            ["JainFirst.Pairwise.NativeCylindricalRigid.indexOneQuotient"], "Required quotient definition differs")
    require(all(set(row["axioms"]) <= STD3 for row in declarations), "Audit contains an unexpected axiom")
    require(set().union(*(set(row["axioms"]) for row in declarations)) == STD3, "Audit axiom union differs")
    for origin in inventory["origins"]:
        own = [row for row in declarations if row["module"] == origin["module"]]
        require(len(own) == origin["declarations"] and sum(row["private"] for row in own) == origin["private"]
                and sum(row["required_public"] for row in own) == origin["required_public"], "Origin totals disagree")
    isolation_log = EVIDENCE + "/strict/JainFirst.Pairwise.NativeCylindricalRigidIsolationAudit.log"
    isolation = audit_rows(recovered_bytes[isolation_log], "CYLINDRICAL_RIGID_ISOLATION_")
    require(len(isolation["AXIOMS"]) == 12 and len(isolation["ORIGIN"]) == 1, "Focused audit totals differ")
    require(all(set(row["axioms"]) <= STD3 for row in isolation["AXIOMS"]), "Focused audit has unexpected axioms")
    require({row["name"] for row in isolation["AXIOMS"] if row["required_public"]} ==
            {row["name"] for row in required if row["module"].endswith("RigidIsolation")}, "Focused public heads differ")

    legacy_rel = EVIDENCE + "/legacy-compiler-provenance.json.gz"
    legacy = json.loads(gzip.decompress(recovered_bytes[legacy_rel]))
    require(legacy["count"] == len(legacy["records"]) == 24, "Legacy record count differs")
    legacy_bindings = []
    for item in legacy["records"]:
        reuse = item["reuseReceipt"]
        origin = reuse["origin"]
        require(item["module"] == reuse["module"], "Legacy module mismatch")
        require(reuse["verificationKind"] == "legacy-compiler-path-exact-input-reuse",
                "Legacy kind must not be upgraded")
        require(reuse["compilerHashScope"] == "current-toolchain-at-reuse"
                and reuse["compiler_sha256"] == COMPILER_SHA256, "Legacy current-at-reuse compiler differs")
        require(origin["compilerBinding"]["historicalCompilerSha256"] is None,
                "Legacy historical compiler hash must remain unknown")
        require(reuse["exit_code"] == 0 and reuse["stable"] is True
                and reuse["inputs_before"] == reuse["inputs_after"], "Legacy reuse record is not stable")
        require(sha256(item["producerReceiptText"].encode()) == reuse["source_receipt_sha256"], "Legacy producer hash differs")
        require(sha256(item["compilerOriginReceiptText"].encode()) == origin["receipt_sha256"], "Legacy origin hash differs")
        require(sha256(item["compilerOriginLogText"].encode()) == origin["log_sha256"], "Legacy origin log hash differs")
        require(json.loads(item["producerReceiptText"])["exit_code"] == 0
                and json.loads(item["compilerOriginReceiptText"])["exit_code"] == 0, "Legacy origin was not successful")
        check_inputs(reuse["inputs_before"])
        artifact_parts(item["module"], reuse)
        legacy_bindings.append({"module": item["module"], "verificationKind": reuse["verificationKind"],
                                "producerReceiptSha256": reuse["source_receipt_sha256"],
                                "compilerOriginReceiptSha256": origin["receipt_sha256"],
                                "compilerOriginLogSha256": origin["log_sha256"],
                                "historicalCompilerSha256": None,
                                "compilerHashScope": reuse["compilerHashScope"],
                                "currentAtHistoricalReuseCompilerSha256": reuse["compiler_sha256"]})

    failed = []
    for rel in sorted(path for path in recovered_bytes if path.endswith("/classification.json")):
        classification = historical_json(rel)
        parent = rel.rsplit("/", 1)[0]
        module = classification["module"]
        receipt_rel = parent + "/" + module + ".json"
        log_rel = parent + "/" + module + ".log"
        receipt = historical_json(receipt_rel)
        require(classification["acceptedAsProofEvidence"] is False and classification["exitCode"] == 1,
                "Rejected attempt was given acceptance credit")
        require(receipt["module"] == module and receipt["exit_code"] == 1, "Failed receipt differs from classification")
        require(receipt["inputs_before"]["source:" + module] == classification["sourceSha256"],
                "Failed attempt source binding differs")
        require(sha256(recovered_bytes[log_rel]) == receipt["log_sha256"], "Failed attempt log differs")
        failed.append({"classification": classification, "classificationFile": bindings[rel],
                       "receipt": bindings[receipt_rel], "log": bindings[log_rel]})
    require(len(failed) == 6, "Rejected attempt count differs")
    interruption_paths = [EVIDENCE + "/superseded-queue-interruption.json", EVIDENCE + "/vanished-session-67244.json"]
    require(historical_json(interruption_paths[1])["acceptedEvidenceFromTheseJobs"] is False,
            "Vanished jobs received acceptance credit")
    require(all(row["acceptedAsProofEvidence"] is False for row in
                historical_json(interruption_paths[0])["protectedLongJobsNowOutOfScope"]),
            "Interrupted jobs received acceptance credit")

    cleanup_rel = EVIDENCE + "/upstream-import-cleanup.json"
    cleanup = historical_json(cleanup_rel)
    change = cleanup["change"]
    before = change["beforeSourceText"].encode()
    require(sha256(before) == change["beforeSourceSha256"], "Original Sphere source fingerprint differs")
    require(before.count((change["removedLine"] + "\n").encode()) == 1, "Sphere import replacement is not unique")
    replaced = before.replace((change["removedLine"] + "\n").encode(), (change["addedLine"] + "\n").encode(), 1)
    require(replaced == (repo / change["source"]).read_bytes(), "Sphere source is not exact one-import replacement")
    require(sha256(replaced) == change["afterSourceSha256"], "Sphere post-replacement source hash differs")
    historical_consumers = cleanup["affectedReverseClosure"]
    require(len(historical_consumers) == cleanup["affectedReverseClosureCount"] == 15, "Historical consumer count differs")
    missing_receipts = []
    present_consumers = []
    for module, digest in cleanup["affectedConsumerReceipts"].items():
        path = EVIDENCE + "/strict/" + module + ".json"
        if path in bindings:
            require(bindings[path]["sha256"] == digest, "Recovered affected-consumer receipt hash differs")
            present_consumers.append(module)
        else:
            missing_receipts.append({"module": module, "historicallyRecordedReceiptSha256": digest,
                                     "receiptBodyRecovered": False})
    require(len(present_consumers) == 11 and len(missing_receipts) == 4,
            "Historical consumer evidence boundary changed")
    if source_report is not None:
        require(sorted(source_report["sphereReverseConsumers"]) == sorted(historical_consumers),
                "Fresh source-only reverse-import consumer set differs")

    generator_binding = file_binding(Path(__file__).resolve(), PUBLISHED_RECOVERY + "/rebuild_rigid_recovery_certificate.py")
    plan_binding = file_binding(args.publication_plan, archive_path + "/plan.json")
    independent = {"status": "pending", "expectedScope": REVIEW_SCOPE}
    if args.review is not None:
        review = json.loads(args.review.read_bytes())
        require(review["status"] == "accepted" and review["scope"] == REVIEW_SCOPE, "Independent recovery scope not accepted")
        require(review["generatorSha256"] == generator_binding["sha256"], "Review binds another generator")
        require(review["publicationPlanSha256"] == plan_binding["sha256"], "Review binds another publication plan")
        require(source_report is not None and review["sourceClosureSha256"] == source_check["manifest"]["sha256"],
                "Review binds another source-only closure")
        independent = {"status": "accepted", "scope": REVIEW_SCOPE,
                       "acceptance": file_binding(args.review, PUBLISHED_RECOVERY + "/referee.json")}
        if args.review_prose is not None:
            independent["report"] = file_binding(args.review_prose, PUBLISHED_RECOVERY + "/referee.md")
    current_source_gate = {"status": "pending-source-only-report"}
    if source_report is not None:
        # A reviewed manifest is not permission to accept changed current inputs.
        # Re-read EVERY enumerated source, all ten package revisions/worktrees,
        # and the configuration/compiler/HEAD before producing the new gate.
        for module, origin, expected, _ in source_report["rows"]:
            source_root = repo if origin == "project" else origin_overrides.get(
                origin, Path(source_report["origins"][origin]["sourceRoot"]))
            require(sha256((source_root / module_path(module)).read_bytes()) == expected,
                    "Current source drifted after the reviewed enumeration: " + module)
        for pin in source_report["packagePins"]:
            origin = pin["name"]
            package_root = origin_overrides.get(origin, Path(source_report["origins"][origin]["sourceRoot"]))
            require(git(package_root, "rev-parse", "HEAD").decode().strip() == pin["revision"],
                    "Current package revision drifted: " + origin)
            require(not git(package_root, "status", "--porcelain", "--untracked-files=no"),
                    "Current package tracked sources drifted: " + origin)
        require({name: sha256((repo / name).read_bytes()) for name in CONFIGS} == configs,
                "Configuration drifted during recovery generation")
        require(sha256(current_compiler.read_bytes()) == COMPILER_SHA256,
                "Compiler drifted during recovery generation")
        require(sha256(args.source_closure.read_bytes()) == source_check["manifest"]["sha256"]
                and sha256(args.source_summary.read_bytes()) == source_check["summary"]["sha256"],
                "Source-only evidence drifted during recovery generation")
        require(sha256(collector.read_bytes()) == source_check["collector"]["sha256"]
                and sha256(parser.read_bytes()) == source_check["headerParser"]["sha256"],
                "Source-only helper drifted during recovery generation")
        require(git(repo, "rev-parse", "HEAD").decode().strip() == head_before,
                "Checkout HEAD changed during recovery generation")
        current_source_gate = {
            "status": "passed", "sourceRowsRehashed": len(source_report["rows"]),
            "packageRevisionsAndCleanTrackedWorktreesRechecked": len(source_report["packagePins"]),
            "configurationAndCompilerRehashed": True, "sourceEvidenceAndHelpersStable": True,
            "checkoutHeadBefore": head_before, "checkoutHeadAfter": head_before,
            "freshProjectProofCompilationPerformed": False,
        }
    complete = (source_report is not None and independent["status"] == "accepted"
                and current_source_gate["status"] == "passed" and not unchecked_external)

    lost_certificate = next(row for row in unavailable if row["path"] == "blueprint/evidence/cylindrical-rigid.json")
    lost_manifest = next(row for row in unavailable if row["path"] == EVIDENCE + "/dependency-validation.json")
    original_report = "blueprint/evidence/cylindrical-rigid.md"
    original_referee = "blueprint/evidence/cylindrical-rigid-referee.md"
    require(bindings[original_referee]["sha256"] == plan["refereeSha256"], "Original final referee hash differs")
    paper = "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
    paper_bytes = (repo / paper).read_bytes()
    require(blob_sha1(paper_bytes) == source_tree[paper], "Paper changed from source checkpoint")
    primary_sources = [checked_sources[module] for module in PRIMARY]
    auxiliary_sources = [checked_sources[module] for module in AUXILIARY]
    scope = {
        "action": "cross-block-equation--rigid-finiteness",
        "status": "Conditional",
        "result": "For every ordered pair of distinct complete original chords, the entire full-Fredholm-index-one nonstationary native-strip quotient by longitudinal translation is finite.",
        "paper": {"path": paper, "sha256": sha256(paper_bytes), "gitBlobSha1": blob_sha1(paper_bytes),
                  "scope": "Rigid strips are nonstationary full-index-one strips modulo longitudinal translation; fixed-index energy and compactness/regularity give finite rigid counts. The preserved referee records this match; this is not a review of the entire manuscript."},
        "principalConsumers": ["JainFirst.Pairwise.NativeCylindricalRigid.retainedData_outgoing_indexOneQuotient_finite",
                               "JainFirst.Pairwise.NativeCylindricalRigid.retainedData_incoming_indexOneQuotient_finite"],
        "outgoingScope": "All stages of the original retainedData hQ W p s b.",
        "incomingScope": "The same original retained data before the chosen edge is replaced: edge ∉ s, including s = ∅. Both fibres and cross-fibre strips are included.",
        "retainedWitnesses": "Same original datum, height, edge/stage, Hilbert parameters, full chord paths, supplied selected physical-section family, and positive weight. No witness is reselected.",
        "openAnalyticInputs": [
            {"action": "cross-block-bubbles--relative-chain-energy-index", "predicate": "RelativeChainEnergyIndex", "scope": "the same retained selection and datum"},
            {"action": "cylindrical-test-curves--all-strip-regularity", "predicate": "AllStripsRegular δ", "scope": "the same retained selection and datum"},
        ],
        "selectorMargin": {"predicate": "η ≤ r", "scope": "Explicit margin for the original supplied selection, supplied by joint_selection_cap; not a new analytic action or a fresh selection."},
        "derivedGeometricInputs": ["original zero-Hamiltonian cylindrical datum", "compact confinement window",
                                   "closed Lagrangian factor embeddings", "finite complete chord set",
                                   "original chord transversality", "even factor periods and physical bubble cost"],
        "excludedClaims": ["unconditional Jain conjecture", "index-two boundary", "off-diagonal matrix assembly",
                           "finiteness of all isolated quotient orbits without the separate isolated-to-index-one attachment"],
    }
    return {
        "schema": "gexahedron.cylindrical-rigid-recovered-historical-acceptance/v1",
        "recordKind": "new-recovery-record-not-original-compiler-certificate",
        "claim": "The preserved fifteen historical strict acceptances bind these exact current primary/auxiliary sources and configurations; fresh work reconciles sources, headers, compiler, and pins only. No project theorem is recompiled in this recovery.",
        "validation": {
            "complete": complete,
            "scope": REVIEW_SCOPE,
            "status": "complete-for-new-recovery-scope" if complete else "pending-independent-recovery-review-or-source-reconciliation",
            "recoveredHistoricalStrictAcceptances": 15, "primaryAcceptances": 11, "auxiliaryAcceptances": 4,
            "currentProjectAndRecordedDirectSourceChecksPassed": True,
            "currentExternalDirectSourcesPending": sorted(unchecked_external),
            "originalCertificateRecovered": False, "originalFullTransitiveArtifactManifestRecovered": False,
            "historicalCompiledOutputBytesRecovered": False, "freshProjectProofCompilationPerformed": False,
            "noMissingReceiptBodyInvented": True,
            "completenessBoundary": "Complete, if true, concerns only this new recovered-historical-evidence and current-source reconciliation scope. It is not the lost original validation.complete gate and does not assert new compiler results, a recreated transitive artifact manifest, or current artifact-byte validation.",
        },
        "provenance": {
            "sourceCheckpoint": SOURCE_CHECKPOINT, "sourceCheckpointTree": plan["sourceCheckpointTree"],
            "historicallyReviewedMain": REVIEWED_BASE, "recoveryArchiveCommit": RECOVERY_ARCHIVE,
            "reconciledSourceCommit": RECONCILED_SOURCE, "reconciledMain": RECONCILED_MAIN,
            "historicallyReportedLostLocalFinalCommit": plan["localFinalCommit"],
            "historicallyReportedLostFinalTree": plan["expectedFinalTree"],
            "lostCommitAndTreeAreRecordedIdentifiersNotRecoveredObjects": True,
            "publicationPlan": plan_binding, "generator": generator_binding,
            "originalFinalCertificate": {**lost_certificate, "historicallyRecordedSha256": plan["certificateSha256"],
                                         "thisRecordIsByteIdentical": False},
            "originalDependencyValidation": lost_manifest,
            "preservedFinalMathematicalReport": bindings[original_report],
            "preservedFinalReferee": bindings[original_referee],
            "historicalReportsBoundary": "The original reports are retained byte-exact at the explicit recovery/historical-report.md and recovery/historical-referee.md paths and by their immutable archive-object references. Their original front-page paths may carry new historical notices. Statements about then-current artifact checks and complete original validation are historical statements, not newly replayed recovery checks.",
        },
        "mathematicalScope": scope,
        "primarySources": primary_sources, "auxiliarySources": auxiliary_sources,
        "configurationSha256": configs,
        "historicalStrictEvidence": {
            "count": 15, "roots": strict_rows,
            "allReceiptsHaveSuccessStableInputsWarningAsErrorAndSixOutputBindings": True,
            "recordedDirectSourceModules": len(all_strict_sources),
            "recordedDirectProjectSourceModules": sum(m.startswith("JainFirst.") or m == "JainFirst" for m in all_strict_sources),
            "recordedDirectExternalSourceModules": sum(not (m.startswith("JainFirst.") or m == "JainFirst") for m in all_strict_sources),
            "preservedReceiptToReceiptArtifactEdgesChecked": len(internal_edges),
            "preservedReceiptToReceiptArtifactEdges": internal_edges,
            "otherDistinctDirectArtifactFingerprintKeys": len(inherited_artifact_keys),
            "artifactBoundary": "Output and imported-artifact digests are preserved historical fingerprints. Equality of edges between available receipts is checked; the old output files and complete transitive receipt/output validation manifest are unavailable and are not recreated.",
        },
        "historicalAxiomAudit": {
            "inventory": bindings[inventory_rel], "comprehensiveLog": bindings[audit_log],
            "summary": inventory["summary"], "origins": inventory["origins"],
            "allowedRecursiveAxioms": sorted(STD3), "requiredPublicHeads": required,
            "inventoryExactlyMatchesRecoveredCompilerLog": True,
            "freshAxiomAuditPerformed": False,
            "focusedIsolationAudit": {"log": bindings[isolation_log], "summary": isolation["ORIGIN"][0],
                                      "addedAgainToComprehensiveTotals": False},
        },
        "historicalDependencyEvidence": {
            "pins": bindings[EVIDENCE + "/dependency-pins.json"],
            "historicallyReportedFullClosure": {
                "totalNonCore": 10180, "project": 1881, "external": 8299,
                "verificationKinds": {"freshCompiler": 224, "exactInputSharedReuse": 1812,
                                      "pinnedPublicCache": 8120, "legacyCompilerPathExactInputReuse": 24},
                "evidence": bindings[original_referee],
                "scope": "Counts preserved in the historical final referee. The full original transitive artifact manifest is unavailable; these verification-kind totals are not independently rebuilt in this recovery.",
            },
            "legacyProvenance": {"archive": bindings[legacy_rel], "count": 24,
                                 "embeddedProducerOriginAndLogHashChecksPassed": True, "records": legacy_bindings,
                                 "scope": legacy["scope"], "newArtifactValidation": False},
            "currentlyCheckedSourceBindingsAcrossStrictAndLegacyRecords": sorted(checked_sources.values(), key=lambda row: row["module"]),
        },
        "upstreamImportCleanup": {
            "historicalEvidence": bindings[cleanup_rel],
            "source": change["source"], "beforeSourceSha256": change["beforeSourceSha256"],
            "afterSourceSha256": change["afterSourceSha256"], "removedLine": change["removedLine"],
            "addedLine": change["addedLine"], "currentSourceEqualsExactOneImportReplacement": True,
            "historicallyClaimedAcceptedConsumerCount": 15,
            "historicallyClaimedConsumerSet": historical_consumers,
            "historicallyClaimedConsumerReceiptBodyRecoveredCount": len(present_consumers),
            "historicallyClaimedConsumerReceiptsRecovered": sorted(present_consumers),
            "historicallyClaimedConsumerReceiptBodiesUnavailable": missing_receipts,
            "freshSourceOnlyReverseConsumerCount": len(source_report["sphereReverseConsumers"]) if source_report else None,
            "freshSourceOnlyReverseConsumerSet": source_report["sphereReverseConsumers"] if source_report else None,
            "freshSourceOnlySetEqualsHistoricalSet": source_report is not None,
            "freshConsumerCompilerAcceptances": 0,
            "scopeBoundary": "The historical report claims all fifteen consumers were accepted then. Eleven of those consumer receipt bodies survive among the fifteen strict-root receipts; four non-strict consumer bodies do not. The fresh fifteen-member reverse-import set is a source-only recomputation and does not replace those missing receipt bodies or constitute fifteen fresh compiler passes.",
        },
        "failedAttempts": {"count": 6, "acceptedAsProofEvidence": False, "records": failed},
        "interruptedJobs": {"records": [bindings[p] for p in interruption_paths],
                            "incompleteJobsAcceptedAsProofEvidence": False},
        "recoveredArtifactInventory": {"nonemptyExactBlobs": 47, "canonicalEmptyLogPaths": 13,
                                       "recoveredPaths": 60, "records": recovered,
                                       "pathScope": "Original publication paths identify historical bytes. Immutable archive references preserve those bytes even where current documentation is annotated or regenerated; this inventory does not assert that every current front-page path retains its historical hash."},
        "unrecoveredHistoricalPublicationBlobs": unavailable,
        "currentSourceOnlyReconciliation": source_check,
        "currentSourceStabilityAtCertificateGeneration": current_source_gate,
        "independentRecoveryReview": independent,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=DEFAULT_WORKSPACE / "unit-vector-flows-lean")
    parser.add_argument("--artifact-root", type=Path, default=DEFAULT_WORKSPACE / "build/original-final-artifacts")
    parser.add_argument("--publication-plan", type=Path, default=DEFAULT_WORKSPACE / "build/rigid-recovered-publication-plan.json")
    parser.add_argument("--source-closure", type=Path, default=DEFAULT_WORKSPACE / "build/recovery-source-closure/source-closure.json")
    parser.add_argument("--source-summary", type=Path, default=DEFAULT_WORKSPACE / "build/recovery-source-closure/summary.json")
    parser.add_argument("--compiler", type=Path, help="Relocated copy of the exact source-report compiler, checked by SHA256")
    parser.add_argument("--origin-root", action="append", default=[], metavar="ORIGIN=PATH",
                        help="Relocate a source-report package/core root; recorded source hashes must still match")
    parser.add_argument("--review", type=Path)
    parser.add_argument("--review-prose", type=Path)
    parser.add_argument("--output", type=Path, default=DEFAULT_WORKSPACE / "build/recovered-cylindrical-rigid-certificate.json")
    args = parser.parse_args()
    require(args.review_prose is None or args.review is not None, "Prose review needs a matching acceptance record")
    result = build(args)
    raw = (json.dumps(result, indent=2, ensure_ascii=False) + "\n").encode()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(raw)
    print(json.dumps({"output": str(args.output.resolve()), "sha256": sha256(raw), "bytes": len(raw),
                      "validation": result["validation"],
                      "currentSourceOnlyCounts": result["currentSourceOnlyReconciliation"].get("counts")}, indent=2))


if __name__ == "__main__":
    main()
