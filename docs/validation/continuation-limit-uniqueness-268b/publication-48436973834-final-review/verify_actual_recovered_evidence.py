#!/usr/bin/env python3
"""Independent byte comparison of the published NEW recovery against original evidence.

Reads the original provider ZIP, the original publication diagnostic ZIP and the
immutable candidate Git tree observation. No Lean, Git mutation or network call.
"""
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import sys
import zipfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
MONITOR = Path("/home/agent/jain-268b-publication-monitor")
DIAGNOSTICS = MONITOR / "original-diagnostics"
PREFIX = "docs/validation/continuation-limit-uniqueness-268b/hosted-48425471339-recovered-readable-v1/"
CANDIDATE = "b46a438c5333335578cc5034c867308ba7aa69c2"
PARENT = "a060539ab04050e76395a6c8328c694bc4099e29"
PROOF = "2cd931f3f5cf256e56f3fa093a56f978fc2cfd40"
ACTION = "continuation-maps--breaking-limit-uniqueness"
STD3 = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def main():
    original_zip = ROOT / "original-16346061106.zip"
    diagnostic_zip = MONITOR / "publication-48436973834-1-original.zip"
    require(original_zip.stat().st_size == 6493383 and
            sha(original_zip.read_bytes()) ==
            "555ef2b34d8ddc8343a575c3865795efed30371cf4ad8c10bf80b9dacb8eab66",
            "Original provider ZIP differs")
    require(diagnostic_zip.stat().st_size == 1441756 and
            sha(diagnostic_zip.read_bytes()) ==
            "708b1fab034e4603211083999a78a89bfc350a9bb5a2d0b98ceef371e478c5a7",
            "Original publication diagnostic ZIP differs")
    with zipfile.ZipFile(diagnostic_zip) as z:
        require(len(z.namelist()) == 4 and set(z.namelist()) ==
                {"binding.json", "candidate.json", "target-only-diff.json", "publication.patch"},
                "Unexpected diagnostic artifact domain")
        for name in z.namelist():
            require(z.read(name) == (DIAGNOSTICS / name).read_bytes(),
                    "Extracted diagnostic member differs")
    candidate = read_json(DIAGNOSTICS / "candidate.json")
    differential = read_json(DIAGNOSTICS / "target-only-diff.json")
    require(candidate["candidateCommit"] == CANDIDATE and
            candidate["publicationSourceCommit"] == PARENT and
            candidate["testedSourceCommit"] == PROOF, "Candidate identity differs")
    require(candidate["candidateTree"] == "b63921a39c581a61f6f9efe620e71460f429cf39",
            "Candidate tree differs")
    require(candidate["diffReportSha256"] ==
            sha((DIAGNOSTICS / "target-only-diff.json").read_bytes()) ==
            "4a09ea7b75132732ac3a8687329773e48896aae4468e52012e4b3aa01f3c7218",
            "Differential report digest differs")
    require(differential["result"] == "passed" and
            differential["repositoryBaselineFilesChecked"] == 17936 and
            len(differential["changedExistingFiles"]) == 7 and
            len(differential["allNewFiles"]) == 68 and
            len(differential["additionalPublicationFiles"]) == 67,
            "Actual full differential result differs")
    declared = {row["path"]: row for row in candidate["changedPaths"]}
    require(len(declared) == len(candidate["changedPaths"]) == 75,
            "Candidate path inventory differs")

    # Reconstruct only newly added regular text files from the original patch.
    patch = (DIAGNOSTICS / "publication.patch").read_bytes()
    require(b"GIT binary patch" not in patch, "Diagnostic patch contains encoded binary data")
    chunks = []
    for line in patch.splitlines(keepends=True):
        if line.startswith(b"diff --git "):
            chunks.append([line])
        else:
            require(bool(chunks), "Unexpected text before the first patch section")
            chunks[-1].append(line)
    added = {}
    all_patch_names = []
    for lines in chunks:
        header = lines[0].rstrip(b"\n").decode()
        match = re.fullmatch(r"diff --git a/(\S+) b/(\S+)", header)
        require(match and match[1] == match[2], "Unsupported or renamed patch path")
        name = match[1]
        path = PurePosixPath(name)
        require(not path.is_absolute() and ".." not in path.parts and
                path.as_posix() == name, "Unsafe patch path")
        all_patch_names.append(name)
        if b"new file mode 100644\n" not in lines:
            continue
        payload = []
        hunk = False
        for line in lines[1:]:
            if line.startswith(b"@@ "):
                require(re.fullmatch(rb"@@ -0,0 \+1(?:,\d+)? @@\n", line),
                        "Unexpected added-file hunk")
                require(not hunk, "Multiple added-file hunks")
                hunk = True
            elif hunk:
                if line.startswith(b"+"):
                    payload.append(line[1:])
                elif line == b"\\ No newline at end of file\n":
                    require(payload and payload[-1].endswith(b"\n"),
                            "Misplaced no-newline marker")
                    payload[-1] = payload[-1][:-1]
                else:
                    raise ValueError("Unexpected added-file content line")
        data = b"".join(payload)
        require(name in declared and sha(data) == declared[name]["sha256"] and
                blob(data) == declared[name]["gitBlob"], "Patch bytes differ from candidate inventory")
        require(name not in added, "Duplicate added file")
        data.decode("utf-8")
        require(b"\0" not in data, "Added publication is not readable text")
        added[name] = data
    require(len(all_patch_names) == len(set(all_patch_names)) == 75 and
            set(all_patch_names) == set(declared), "Patch domain differs from candidate")
    require(set(added) == set(differential["allNewFiles"]), "New-file domains differ")
    collection = {name[len(PREFIX):]: data for name, data in added.items()
                  if name.startswith(PREFIX)}
    require(len(collection) == 65, "New collection must contain exactly65 files")

    # This tree was fetched directly from the immutable candidate and its parent
    # directory Contents response independently bound this exact path to the tree.
    tree = read_json(ROOT / "candidate-collection-tree.json")
    require(tree["candidate"] == CANDIDATE and not tree["truncated"] and
            tree["sha"] == "d34dd36f6004faf742ea264b69d21aee8c316b7f",
            "Remote collection subtree binding differs")
    remote = {row["path"]: row for row in tree["tree"] if row["type"] == "blob"}
    require(set(remote) == set(collection), "Remote candidate collection domain differs")
    for name, data in collection.items():
        row = remote[name]
        require(row["mode"] == "100644" and row["size"] == len(data) and
                row["sha"] == blob(data), "Recovered bytes differ from immutable remote Git blob")
        text = data.decode("utf-8")
        require(all(ord(c) >= 32 or c in "\t\r\n" for c in text),
                "A published file contains nonreadable control bytes")

    manifest_data = collection["manifest.json"]
    manifest = json.loads(manifest_data)
    require(sha(manifest_data) == candidate["readableManifestSha256"] ==
            "e5f374ad2f4b7d8a9ac7b78dd6aa0ace4ccc7363ef7dc37cc55981eb5524e237",
            "New readable manifest digest differs")
    require(manifest["collection_identity"] == "NEW-268b-recovery-readable-v1" and
            manifest["target_commit"] == PARENT and
            manifest["file_count_including_manifest"] == 65 and
            set(manifest["files"]) | {"manifest.json"} == set(collection),
            "New collection identity/domain differs")
    for name, entry in manifest["files"].items():
        require(entry == {"bytes": len(collection[name]), "sha256": sha(collection[name])},
                "New collection indexed bytes differ")
    require(sum(map(len, collection.values())) == 2218070,
            "New collection byte total differs")
    require(manifest["binary_or_encoded_payloads_included"] is False and
            manifest["legacy_unavailable_selection"]["status"] == "historical-not-reproduced",
            "Recovery scope is not distinguished from the lost selection")

    with zipfile.ZipFile(original_zip) as original:
        original_manifest_data = original.read("manifest.json")
        original_manifest = json.loads(original_manifest_data)
        require(collection["original-manifest.json"] == original_manifest_data,
                "Preserved original manifest differs")
        retained, omitted = manifest["retained_original_members"], manifest["omitted_original_members"]
        require(len(retained) == 45 and len(omitted) == 49 and
                not set(retained) & set(omitted) and
                set(retained) | set(omitted) == set(original_manifest["files"]),
                "Original member partition differs")
        for name, entry in retained.items():
            require(entry == original_manifest["files"][name] and
                    collection[name] == original.read(name), "Retained original byte changed")
        mechanical = json.loads(collection["mechanical-acceptance.json"])
        facets = mechanical["outputs"]
        require(len(facets) == 48 and set(omitted) ==
                set(facets) | {"portable-bootstrap/checkpoint.json"},
                "Omitted original domain differs")
        for name, entry in omitted.items():
            require(all(entry[k] == v for k, v in original_manifest["files"][name].items()),
                    "Omitted original identity changed")
            require(entry["provider_artifact"] == 16346061106, "Omitted artifact reference differs")
            data = original.read(name)
            if name in facets:
                require(facets[name] == {"bytes": len(data), "sha256": sha(data)},
                        "Fresh original facet identity changed")
        scanner_data = original.read("source/tools/lean/continuation_limit_uniqueness_audit_268b.py")
        require(sha(scanner_data) ==
                "7118184050d7eeb38a0180cc3b22f3b8855e6b8549a15f5acf57c4fc599af304",
                "Original scanner identity differs")
        scanner_path = ROOT / "original-scanner.py"
        scanner_path.write_bytes(scanner_data)
        spec = importlib.util.spec_from_file_location("independent_268b_original_scanner", scanner_path)
        scanner = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = scanner
        spec.loader.exec_module(scanner)
        audit_name = "run/logs/JainFirst.Unconditional.ContinuationLimitUniqueness.Audit.log"
        audit_data = original.read(audit_name)
        rows = scanner.read_rows(audit_data.decode())
        audit = scanner.validate_rows(rows)
        require(rows == json.loads(collection["audit-rows-new.json"]) and
                audit == json.loads(collection["audit-scan-new.json"]) == mechanical["audit"],
                "New audit rendering/scan differs from the exact original transcript")
        require(sha(audit_data) ==
                "92095c4952106d6e5f6000722bd962d09958f460376d092333e15c8701d5dad5" and
                len(audit_data) == 93963, "Original Audit transcript differs")
        contracts = {row["name"]: row["body"] for row in rows["CONTRACT"]}
        for owner in scanner.OWNERS:
            text = "# Actual original Audit output: " + owner + "\n\n"
            text += "New readable rendering of the exact original strict Audit JSON rows.\n"
            fence = chr(96) * 3
            for row in [row for row in rows["PUBLIC"] if row["module"] == owner]:
                text += "\n## " + row["name"] + "\n\n" + fence + "lean\n" + row["type"] + "\n" + fence + "\n"
                if row["name"] in contracts:
                    text += "\nComplete printed body:\n\n" + fence + "lean\n" + contracts[row["name"]] + "\n" + fence + "\n"
            require(collection["actual-types-new/" + owner.rsplit(".", 1)[1] + ".md"] ==
                    text.encode(), "New actual-type view differs or truncates original output")

    require(mechanical["result"] == "accepted" and mechanical["strict_roots"] == 8 and
            mechanical["output_facets"] == 48 and mechanical["borrowed_files"] == 2262 and
            mechanical["lean_invocations"] == 0 and mechanical["git_mutations"] == 0,
            "Mechanical result differs")
    require(audit["required_public"] == 44 and audit["contract_definitions"] == 10 and
            audit["actual_origin_declarations"] == 77 and audit["private_declarations"] == 18 and
            set(audit["observed_axioms"]) == STD3, "Audit scope differs")
    inherited = collection["run/strict-inherited.json"]
    require(len(inherited) == 934700 and sha(inherited) ==
            "0a520fed101f0300d9ef3b5834a60d4a3f59a23550c4c5a721034539c6e83670",
            "Whole inherited inventory differs")
    require(blob(collection["independent-acceptance-new.json"]) ==
            "d3fc1c0bf7344cc7b161bf156ad4eaf03398adf7" and
            blob(collection["collector.py"]) == "3afd626d74a56604f3caa9f57237693f07ca54d7",
            "Reviewer or collector source identity differs")
    independent = json.loads(collection["independent-acceptance-new.json"])
    require(independent["result"] == "accepted" and independent["action"] == ACTION and
            independent["recovery"]["exactOldAcceptanceBytesRecovered"] is False,
            "Reviewer identity/scope differs")
    for name, digest in independent["sourceSha256"].items():
        require(sha(collection["source/" + name]) == digest, "Accepted proof source differs")
    equivalence = json.loads(collection["input-equivalence-new.json"])
    require(equivalence["result"] == "identical" and equivalence["proof_commit"] == PROOF and
            equivalence["target_commit"] == PARENT and equivalence["project_source_count"] == 182 and
            equivalence["recipe_count"] == 9 and len(equivalence["files"]) == 191 and
            len({row["path"] for row in equivalence["files"]}) == 191,
            "Input-equivalence result differs")
    disclosure = json.loads(collection["public-disclosure-scope-new.json"])
    disclosure_rows = {row["path"]: row for row in disclosure["files"]}
    require(set(disclosure_rows) == set(collection) - {"manifest.json", "public-disclosure-scope-new.json"},
            "Disclosure inventory domain differs")
    for name, row in disclosure_rows.items():
        require(row["bytes"] == len(collection[name]) and row["sha256"] == sha(collection[name]),
                "Disclosure inventory bytes differ")

    selected = read_json(ROOT / "candidate-selected-nodes.json")
    require(selected["candidate"] == CANDIDATE, "Selected-node observation differs")
    target, *prerequisites = selected["nodes"]
    history = json.loads(added["blueprint/atomic/history/continuation-limit-uniqueness-268b-before.json"])
    original_action = history["originalAction"]
    require(target["id"] == ACTION and target["status"] == "conditional" and
            target["needs"] == independent["originalNeeds"] and
            all(n["status"] == "open" for n in prerequisites),
            "Actual graph does not preserve the original Conditional boundary")
    for field in ("statement", "assumptions", "needs"):
        require(target[field] == original_action[field], "Original mathematical contract changed")
    require([entry["node"] for entry in target["conditionalOn"]] == target["needs"],
            "Conditional dependencies differ")

    log = (MONITOR / "job-148778236530-original.log").read_bytes()
    require(sha(log) == "0e19dacb49fac7959c25cba0b5b715e854b6c6e5d8447b46a8853c6f8115f207",
            "Original publication job log differs")
    log_text = log.decode()
    require("Built the single frozen blueprint: 791 nodes, 2340 arrows; 235 preserved separately in the archive." in log_text,
            "Actual unchanged normal-builder completion is absent")
    require('"result": "reverified-and-collected"' in log_text and
            '"manifest_sha256": "' + sha(manifest_data) + '"' in log_text and
            '"baselineFilesChecked": 17936' in log_text, "Actual gate markers differ")

    result = {
        "schema": 1,
        "kind": "independent-actual-recovered-evidence-and-gate-acceptance",
        "result": "accepted",
        "action": ACTION,
        "reviewer": "/root/paper_gap_review",
        "testedOriginalProof": PROOF,
        "originalProofRun": 48425471339,
        "originalProofArtifact": 16346061106,
        "originalProofZipSha256": "555ef2b34d8ddc8343a575c3865795efed30371cf4ad8c10bf80b9dacb8eab66",
        "publicationRun": 48436973834,
        "publicationAttempt": 1,
        "publicationController": "639b1a915fe6e797680eaad2eaf1d41db9084f0d",
        "publicationSourceCommit": PARENT,
        "candidateCommit": CANDIDATE,
        "candidateTree": candidate["candidateTree"],
        "diagnosticArtifact": 16350357517,
        "diagnosticZipBytes": 1441756,
        "diagnosticZipSha256": "708b1fab034e4603211083999a78a89bfc350a9bb5a2d0b98ceef371e478c5a7",
        "diagnosticMembers": 4,
        "candidateReportSha256": sha((DIAGNOSTICS / "candidate.json").read_bytes()),
        "targetOnlyDiffSha256": candidate["diffReportSha256"],
        "originalJobLogSha256": sha(log),
        "newCollection": {
            "identity": manifest["collection_identity"],
            "path": PREFIX.rstrip("/"),
            "gitTree": tree["sha"],
            "manifestSha256": sha(manifest_data),
            "files": len(collection),
            "bytes": sum(map(len, collection.values())),
            "allFilesBoundToActualImmutableGitBlobAndMode": True,
            "retainedOriginalMembersComparedByteForByte": 45,
            "outerOriginalManifestComparedByteForByte": True,
            "omittedBinaryFacets": 48,
            "omittedLargeBaselineInventory": 1,
            "allOmissionHashesBoundToOriginalArtifact": True,
            "completeInheritedInventoryBytes": len(inherited),
            "completeInheritedInventorySha256": sha(inherited),
            "allSevenNewTypeViewsMatchOriginalFullRows": True,
            "old69FileSelectionReconstructionClaimed": False,
        },
        "audit": audit,
        "strictOriginalRoots": 8,
        "strictOriginalFacets": 48,
        "sourceSha256": independent["sourceSha256"],
        "freshRecoveryLeanInvocations": 0,
        "inputEquivalence": {"projectSources": 182, "recipes": 9, "result": "identical"},
        "normalBuilder": {"result": "passed", "nodes": 791, "arrows": 2340, "preservedArchived": 235},
        "differential": {
            "result": "passed",
            "baselineTrackedFilesChecked": 17936,
            "changedExistingBlueprintFiles": 7,
            "newHistoryFiles": 1,
            "newReadableDocumentationFiles": 67,
            "totalCandidateChangedPaths": 75,
            "frozenAndGeometryChecksPassed": True,
            "geometrySha256": differential["geometrySha256"],
        },
        "mathematicalAcceptance": {
            "result": "accepted-original-uniqueness-implication",
            "basis": "Prior independent review of all actual types, definition bodies and origins; this recovery independently confirms the exact original transcript and accepted sources were preserved.",
            "fullOriginalStatement": target["statement"],
            "fullOriginalAssumptions": target["assumptions"],
            "literalCentralComponent": True,
            "fullOuterAndMiddleChords": True,
            "onlyOriginalNonstationaryAutonomousFactorQuotiented": True,
            "centralZeroEnergyAllowed": True,
            "allNineOrderedInteriorNegativePositiveComparisons": True,
            "originalInteriorCompactifiedMapConvergence": True,
            "originalBrokenSmoothReadingsAndTotalEnergyConvergence": True,
            "actualSuppliedFamilyAndMemberRetained": True,
            "nineFamilyAttachment": "Universal actual-family theorem with source-reviewed original-family attachment; no separately compiled nine-constructor eliminator claimed.",
            "paperAmendmentRequired": False,
        },
        "blueprintStatus": "conditional",
        "originalPrerequisites": [{"id": n["id"], "status": n["status"]} for n in prerequisites],
        "remainingMathematics": independent["remainingBoundary"][:3],
        "acceptedFindings": [
            "Freshly authenticated both original provider artifacts and all four original publication diagnostic members.",
            "Reconstructed all68 new text files from the original publication patch and matched every candidate record; bound all65 collection files to the independently fetched immutable Git subtree, including exact mode100644.",
            "Compared every retained original readable member directly to the freshly downloaded original proof ZIP and checked all indexed new bytes, omission identities and disclosure hashes.",
            "Independently replayed the original scanner on the exact original Audit log and checked every new raw-row/scan/type-view rendering against that same original transcript.",
            "Read actual receiver, unchanged normal-builder and full differential completion from original hosted outputs and checked their exact candidate/source bindings.",
            "Independently fetched the actual target and two prerequisite nodes: Conditional with original statement/assumptions/needs unchanged, and both producers still Open.",
        ],
        "pendingFindings": [],
        "separateFinalDiffReview": {
            "reviewer": "/root/publication_diff",
            "result": "passed-as-reported-by-the-assigned-independent-reviewer",
            "candidate": CANDIDATE,
            "scope": "Complete actual remote Git/blob/mode diff, exact contract/prerequisites, rendered preservation and all eight accepted proof-source hashes; its own formal report is preserved separately.",
        },
        "mergeBoundary": "No recovered-evidence or gate-output blocker remains for the immutable b46a438c candidate. Any later source or non-owned metadata mutation needs its own exact delta review. This report does not itself merge or approve a different tree.",
    }
    output = ROOT / "actual-recovered-evidence-acceptance.json"
    output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({"result": "accepted", "report": str(output),
                      "sha256": sha(output.read_bytes()), "collectionFiles": 65,
                      "originalRetainedByteComparisons": 45, "newLeanInvocations": 0}))


if __name__ == "__main__":
    main()
