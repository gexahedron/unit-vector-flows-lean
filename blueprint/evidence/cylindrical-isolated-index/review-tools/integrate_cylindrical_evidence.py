#!/usr/bin/env python3
"""Prepare, then optionally apply, the cylindrical evidence-only attachment.

This script is OUTSIDE the repository and does not compile Lean, fetch, commit,
change statuses/dependencies, run blueprint/build.py, or regenerate any layout.
Its default mode writes a review bundle outside the checkout. Only --apply can
write the enumerated repository files, after all acceptance/preservation guards.

The accepted certificate follows the proposal in evidence-integration-draft.md:
  status: accepted | accepted-full-strict-acceptance | accepted-exact-source
  date: a supplied ISO date (no acceptance time is generated here)
  source.proofCommit: immutable 40-character commit
  source.integratedMain: the same pinned commit as --latest-main
  source.ownedSourceSha256: exactly OWNED_FILES below
  verification.expectedStrictRoots: exactly the 13 corresponding module names
  verification.strictReceipts: module -> actual receipt, or
      module -> {path: PATH, sha256: SHA256} (relative to the input certificate)
      module -> {receipt: ACTUAL_RECEIPT}
  verification.freshRootCount: 13
  audit: the actual final 12-origin/51-head/46-theorem/5-definition audit,
      with observedDeclarations, observedPrivateDeclarations, observedAxioms,
      inventory, inventorySha256 populated from its successful execution.

Receipts must have the declared build helper's actual schema. The local branch
uses before/after; the explicit hosted branch preserves its original
source_and_imports_before/after, CI identities and sourceReplay certificate.
Neither branch invents missing input inventories or compiler observations.
The final closure, descendant-replay, hosted provenance and mathematical reviews
remain the coordinator's acceptance responsibility. This program does not turn
source inspection or a receipt filename into compiler or closure acceptance.
It copies the accepted certificate/referee BYTES unchanged; computed metadata
facts go into a separate integration receipt and narrowly scoped follow-up keys.
If the final certificate uses a different representation, adapt only the clearly
separated read_acceptance adapter after inspecting the real accepted certificate.

Example AFTER final proof/audit acceptance and latest-main reconciliation:
  python build/integrate_cylindrical_evidence.py \
      --repo /absolute/path/to/unit-vector-flows-lean \
      --latest-main FULL_CURRENT_ORIGIN_MAIN_COMMIT \
      --certificate /absolute/path/to/accepted-certificate.json \
      --accept-final SHA256_OF_THAT_CERTIFICATE \
      --referee /absolute/path/to/final-referee.md \
      --referee-sha256 SHA256_OF_THAT_REFEREE \
      --output-dir /absolute/path/outside/repo/review-bundle

Inspect review-bundle/changes.patch, plan.json and files/. Then rerun with a NEW
outside output directory and --apply. All inputs are checked again. The script
deliberately refuses stale metadata, existing packet destinations and an existing
output directory rather than replacing another lane's work or old evidence.
The only occupied-destination exception is our own pending referee at the exact
OWN_PENDING_REFEREE_SHA256 bytes in OWN_PENDING_REFEREE_COMMIT below. Those
historical bytes are preserved completely in the new narrow before-history;
any other content at that path is refused, including another updated referee.
Root must separately run the ordinary blueprint/build.py and inspect its output.

Current text incorporates latest main 2a12efc75aff1bd23c95fc8769e910e6371d4fb6:
the common cap, diagonal regularity, all-strip member selection and construction
of comparison families at the actual retained members are Formalized upstream.
The upstream energy-index identity now holds for every literal retained member
and every original section selection, and selected rigid finiteness is Formalized.
The two final retained isolated-finiteness heads derive that identity internally;
their original AllStripsRegular and selector-margin inputs remain explicit.
Downstream comparison analysis and identification with independently selected
ordinary-stage complexes remain separate. Intermediate recovery-based APIs keep
their original explicit energy-index hypotheses. The corrected paper/PDF, math
references and merged comparison/base-index/energy-index evidence are protected
read-only inputs. Actual current-main statuses are preserved without assigning
the historical Conditional/Open baseline. The reviewed Aligned source hash gates
the stronger final-head prose; an old336 packet cannot authorize that attachment.
No selected-packet corollary not yet in the accepted 13-source inventory is cited.
"""

from __future__ import annotations

import argparse
import copy
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from collections import Counter
from typing import Any


TARGETS = ("cross-block-equation--rigid-finiteness", "end-blocks")
PACKET_KEY = "cylindricalIsolatedIndex"
OWNED_FILES = (
    "JainFirst/Floer/ConfinedMapEnergy.lean",
    "JainFirst/Pairwise/NativeCylindricalZeroEnergyReference.lean",
    "JainFirst/Pairwise/NativeCylindricalZeroGeometry.lean",
    "JainFirst/Pairwise/NativeCylindricalZeroGeometryCoefficients.lean",
    "JainFirst/Pairwise/NativeCylindricalZeroEnergy.lean",
    "JainFirst/Pairwise/NativeCylindricalZeroRegularity.lean",
    "JainFirst/Pairwise/NativeCylindricalZeroRecovery.lean",
    "JainFirst/Pairwise/NativeCylindricalIsolatedIndexSlice.lean",
    "JainFirst/Pairwise/NativeCylindricalIsolatedIndex.lean",
    "JainFirst/Pairwise/NativeCylindricalIsolatedFiniteness.lean",
    "JainFirst/Pairwise/NativeCylindricalZeroSelected.lean",
    "JainFirst/Pairwise/NativeCylindricalIsolatedFinitenessAligned.lean",
    "JainFirst/Pairwise/NativeCylindricalIsolatedIndexAudit.lean",
)
DIRECT_FILES = (
    "JainFirst/Pairwise/NativeCylindricalZeroSelected.lean",
    "JainFirst/Pairwise/NativeCylindricalIsolatedFinitenessAligned.lean",
    "JainFirst/Pairwise/NativeCylindricalIsolatedIndexAudit.lean",
)
TRANSPOSE_FILE = "JainFirst/Pairwise/NativeCylindricalDiagonalCounts.lean"
ALIGNED_FILE = "JainFirst/Pairwise/NativeCylindricalIsolatedFinitenessAligned.lean"
REVIEWED_ALIGNED_EI_SHA256 = "12c76c07591a86d3fb37dccf22461c78ee1e429d8cd60b24c91abd4954fb89ed"
PAPER_FILE = "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
PAPER_PDF = "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf"
MATH_REFERENCES = "blueprint/math-references.json"
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
SOURCE_AUDIT = "blueprint/evidence/complete-source-audit.json"
MANIFEST = "blueprint/atomic/manifest.json"
README = "blueprint/README.md"
COORDINATION = "blueprint/coordination.md"
METADATA_FILES = (MILESTONES, CATALOGUE, SOURCE_AUDIT, MANIFEST, README, COORDINATION)
FROZEN_FILES = (
    "blueprint/frozen_layout.json",
    "blueprint/layout_areas.json",
    "blueprint/frozen.lock.json",
)
OTHER_GUARDS = (
    "blueprint/atomic/decisions.json",
    "blueprint/atomic/coverage.json",
    "README.md",
    PAPER_FILE,
    PAPER_PDF,
    MATH_REFERENCES,
)
UPSTREAM_EVIDENCE_ROOTS = (
    "blueprint/evidence/selected-cylindrical-comparisons.json",
    "blueprint/evidence/selected-cylindrical-comparisons.md",
    "blueprint/evidence/selected-cylindrical-comparisons.referee.md",
    "blueprint/evidence/selected-cylindrical-comparisons",
    "blueprint/atomic/history/selected-cylindrical-comparisons-before.json",
    "blueprint/evidence/native-base-stage-shared-relative-index.json",
    "blueprint/evidence/cylindrical-chain-energy-index-referee.md",
    "blueprint/atomic/history/cylindrical-chain-energy-index-before.json",
)
CERTIFICATE_REL = "evidence/cylindrical-isolated-index.json"
REFEREE_REL = "evidence/cylindrical-isolated-index-referee.md"
INTEGRATION_REL = "evidence/cylindrical-isolated-index-integration.json"
OWN_PENDING_REFEREE_COMMIT = "c79ad9269dc5d5778aa4d46356610a11cb35c988"
OWN_PENDING_REFEREE_SHA256 = "827bd60fb9c76a5fef92adc17290c524c09231a0eef723efc5ba53f902b8fbd0"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_CONTRACT = {
    "implementationOrigins": 12,
    "requiredPublicHeads": 51,
    "requiredTheorems": 46,
    "requiredDefinitions": 5,
}
UPSTREAM_FORMALIZED = (
    "cylindrical-test-curves--stationary-regularity",
    "cylindrical-test-curves--cross-regularity",
    "cylindrical-test-curves--end-family-weight-cap",
    "cylindrical-test-curves--diagonal-regularity",
    "cylindrical-test-curves--all-strip-regularity",
)
UPSTREAM_COMPARISON_CONSTRUCTION = "cylindrical-test-curves--selected-comparison-endpoints"
UPSTREAM_ENERGY_INDEX = "cross-block-bubbles--relative-chain-energy-index"

EVIDENCE_APPEND = {
    TARGETS[0]: (
        "Later cylindrical recovery attachment: NativeCylindricalZero.selectedLocalRecovery "
        "recovers every zero in a genuine open neighbourhood of each nonstationary centre's "
        "same certified weighted section as a smooth finite-energy original native strip, "
        "with literal map C.S.map b. selected_index_one_of_isolated supplies the converse "
        "to the earlier index-one isolation theorem. NativeCylindricalIsolated."
        "isolated_set_eq_indexOneQuotient identifies the whole original isolated and "
        "full-index-one carriers under the retained regularity and selector margin. "
        "Consequently retainedData_outgoing_isolatedStrip_finite and "
        "retainedData_incoming_isolatedStrip_finite prove finiteness of the entire "
        "IsolatedStrip input output for distinct full original chords of the same "
        "retained member, with the original all-strip regularity input and eta <= r. "
        "Both final theorems derive RelativeChainEnergyIndex from the upstream theorem "
        "for that exact retained member and original section selection; no energy-index "
        "premise is supplied. Incoming retains exactly edge notin s, including "
        "the empty stage. The actual original lower/upper Lagrangian embeddings discharge "
        "recovery geometrically. No local recovery, energy cutoff, finite realized-class "
        "set or separately supplied isolated-fibre finiteness hypothesis remains. This is "
        "a downstream carrier attachment to the unchanged full-index-one action, already "
        "Formalized by the separate upstream same-selected-member rigid-finiteness "
        "assembly. Its current status, statement, prerequisites and evidence are "
        "preserved. The separate upstream "
        "common-cap, diagonal-regularity and all-strip member-selection contributions are "
        "now Formalized. The two final arbitrary-member theorems still state their "
        "original regularity and selector-margin hypotheses explicitly; intermediate "
        "recovery-based APIs retain their original explicit energy-index premise. "
        "The finiteness corollaries cover distinct "
        "chords within a diagonal block; finiteness for an identical full-chord self-pair, "
        "full weighted matrix assembly and the index-two boundary are not asserted. "
        "Exact accepted source, strict receipts, exhaustive origin/export/kind/recursive-"
        "axiom audit and independent review: evidence/cylindrical-isolated-index.json and "
        "evidence/cylindrical-isolated-index-referee.md."
    ),
    TARGETS[1]: (
        "Later cylindrical isolated/index attachment: for the original zero-H cylindrical "
        "datum with its actual Lagrangian embeddings and the same physical-family "
        "selection, selected_isolated_iff_index_one and isolated_set_eq_indexOneQuotient "
        "identify all isolated native orbits with the full-index-one carrier, under the "
        "same AllStripsRegular, positive weight and eta <= r witnesses. This discharges "
        "the previously recorded cylindrical rigid-index identification conditional on "
        "that original regularity input, without selecting a new datum or changing the "
        "quotient. The retained finiteness corollaries for distinct full chords "
        "derive the energy-index identity for that exact original selection internally, "
        "while retaining the original regularity and selector-margin inputs. The separate "
        "retained-family diagonal split-transfer, stationary/cross constructions, common "
        "weight-cap assembly, selected diagonal regularity and all-strip member selection "
        "are already Formalized upstream; their evidence and exact selected witnesses "
        "remain preserved. The comparison-family construction at each supplied retained "
        "member, including the selected member, is also Formalized in the separate "
        "selected-cylindrical-comparisons contribution. The upstream retained-member "
        "chain energy-index identity and same-selected-member rigid-finiteness assembly "
        "are also Formalized. This packet's final arbitrary-member theorems continue "
        "to take the original AllStripsRegular and selector-margin inputs explicitly. "
        "Downstream analysis of those comparison families, their identification with "
        "independently selected ordinary-stage complexes, and assembly of the actual "
        "selected weighted complex remain separate obligations; existing "
        "common-evaluation restriction equalities do not make those selections identical. "
        "The finiteness corollaries cover distinct full chords within a diagonal block. "
        "They do not provide finiteness when the full input and output chords are "
        "identical, and no full diagonal-block identity or complete matrix is claimed "
        "here. The paper's increasing-s count convention uses the existing "
        "increasingIsolatedMatrix_eq_transpose adapter with the same native carrier and "
        "weight. See evidence/cylindrical-isolated-index.json and "
        "evidence/cylindrical-isolated-index-referee.md."
    ),
}

OLD_README_PREFIX = "The reviewed manuscript defines rigid strips by full index one"
README_REPLACEMENT = (
    "The earlier rigid-finiteness packet concerns the complete full-index-one quotient. "
    "Its native-zero recovery and isolated-to-index-one handoff are supplied by the later "
    "contribution below, under the same retained analytic inputs. The historical compiler "
    "and recovery evidence for that earlier packet remains separate."
)
README_SECTION = """## Cylindrical completed zeros and isolated counts

The cylindrical native-zero recovery contribution proves that every zero near a nonstationary centre of the original certified completed section is a smooth finite-energy original native strip with exactly the same physical map. The original physical phase then shows that an isolated orbit has full Fredholm index one. Together with the earlier reverse implication, this identifies the complete original isolated and index-one carriers. For distinct full chords, the retained outgoing application at every stage and incoming application under exactly `edge ∉ s` give finiteness of the whole isolated fibre under the original all-strip regularity, weight and selector margin. Both final theorems derive energy-index from the upstream identity for that exact retained member and original section selection. No energy-index, recovery or isolated-finiteness premise is separately supplied.

The thirteen additive implementation/audit sources have exact strict acceptance recorded in [the verification evidence](evidence/cylindrical-isolated-index.json). The exhaustive audit checks twelve actual implementation origins and requires 51 exported heads: 46 theorems and five definitions. Its complete observed inventory and recursive-axiom result are recorded in that certificate; only `propext`, `Classical.choice` and `Quot.sound` are allowed. [Independent source and paper review](evidence/cylindrical-isolated-index-referee.md).

The paper's negative-to-positive arrows correspond to native `Strip A positive negative`. Existing transpose adapters preserve the identical carrier and coefficient weight, so no additional paper edit is needed for this attachment. The retained stationary/cross constructions, common weight cap, diagonal regularity, all-strip member selection, construction of comparison families at the actual retained members, chain energy-index identity and same-selected-member rigid finiteness are Formalized in their separate upstream contributions. The selected-comparison contribution's paper correction and rebuilt PDF are preserved. The two final arbitrary-member theorems retain their original regularity and selector-margin hypotheses; intermediate recovery-based APIs keep their original explicit energy-index inputs. Finiteness for an identical full-chord self-pair, downstream analysis of the comparison families, their identification with independently selected ordinary-stage complexes, the full weighted matrix and its index-two boundary are outside this contribution. This evidence-only integration preserves the actual current-main action statuses, dependencies and frozen layout."""

COMPLETED_CLAIM = (
    "Completed Codex cylindrical native-zero/index bridge (6 Dec, session `8cfe`, "
    "isolated branch `codex/cylindrical-native-zero-20261206-8cfe`): the thirteen additive "
    "implementation/audit sources passed exact-source strict checks and the exhaustive "
    "twelve-origin audit, with 51 required public heads (46 theorems and five definitions), "
    "and independent source/paper review. Every nearby zero of each nonstationary "
    "centre's original certified completed section is recovered as a smooth finite-energy native strip with its "
    "literal map. The same physical phase proves isolated implies full index one, and "
    "the complete original isolated/index-one carriers agree. For distinct full chords, "
    "the retained outgoing theorem applies at every stage and the incoming theorem under "
    "exactly edge notin s. Both final heads derive the energy-index identity from the "
    "upstream theorem for the exact original selection, while retaining "
    "AllStripsRegular and eta <= r. Recovery is derived from the actual original "
    "Lagrangian embeddings. This evidence-only attachment updates supporting evidence "
    "for cross-block-equation--rigid-finiteness and end-blocks; it changes no action "
    "statement, status, assumption, dependency or frozen position. Identical full-chord "
    "self-pair finiteness, downstream comparison analysis and identification with "
    "independently selected ordinary-stage complexes, full weighted assembly "
    "and index-two compactification remain separate. The newer upstream regular-member "
    "selection, comparison-family construction, chain energy-index identity and "
    "same-selected-member rigid-finiteness assembly, their paper correction and every "
    "other contributor's records are preserved. Exact machine "
    "inventory and acceptance boundary: [verification](evidence/cylindrical-isolated-index.json), "
    "[source/paper review](evidence/cylindrical-isolated-index-referee.md), and "
    "[integration scope](evidence/cylindrical-isolated-index-integration.json)."
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def is_hash(value: Any, length: int = 64) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(length) + "}", value) is not None


def json_bytes(value: Any) -> bytes:
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def canonical_json_digest(value: Any) -> str:
    return sha256(json.dumps(value, ensure_ascii=False, sort_keys=True).encode())


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)


def committed_bytes(repo: Path, commit: str, path: str) -> bytes:
    return git(repo, "show", f"{commit}:{path}")


def module_of(path: str) -> str:
    require(path.endswith(".lean"), f"Not a Lean source path: {path}")
    return path[:-5].replace("/", ".")


def node_digest(node: dict[str, Any]) -> str:
    # EXACT blueprint/build.py reviewed_action_digest canonicalization.
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    record = {key: value for key, value in node.items() if key not in generated}
    return sha256(json.dumps(record, ensure_ascii=False, sort_keys=True).encode())


def indexed_nodes(document: dict[str, Any]) -> dict[str, dict[str, Any]]:
    result = {node["id"]: node for node in document["nodes"]}
    require(len(result) == len(document["nodes"]), "Duplicate node identifiers")
    return result


def graph_inventory(document: dict[str, Any]) -> dict[str, Any]:
    nodes = document["nodes"]
    return {
        "activeActions": len(nodes),
        "dependencyArrows": sum(len(node["needs"]) for node in nodes),
        "statusCounts": dict(sorted(Counter(node["status"] for node in nodes).items())),
    }


def append_unique(values: list[Any], additions: list[Any] | tuple[Any, ...]) -> None:
    for value in additions:
        if value not in values:
            values.append(copy.deepcopy(value))


def declaration_line(source: bytes, declaration: str) -> int:
    short_name = declaration.rsplit(".", 1)[-1]
    pattern = re.compile(
        r"^\s*(?:(?:public|private|protected|noncomputable)\s+)*(?:theorem|def)\s+"
        + re.escape(short_name) + r"(?=\s|:|\(|$)"
    )
    matches = [index for index, line in enumerate(source.decode().splitlines(), 1)
               if pattern.search(line)]
    require(len(matches) == 1, f"Need exactly one declaration header for {declaration}: {matches}")
    return matches[0]


def read_acceptance(args: argparse.Namespace, repo: Path) -> dict[str, Any]:
    """The only certificate-schema adapter; never supplies missing machine values."""
    certificate_path = args.certificate.resolve()
    certificate_bytes = certificate_path.read_bytes()
    certificate_hash = sha256(certificate_bytes)
    require(is_hash(args.accept_final), "--accept-final must be the accepted certificate SHA-256")
    require(certificate_hash == args.accept_final, "Accepted certificate hash does not match --accept-final")
    certificate = json.loads(certificate_bytes)
    require(certificate.get("status") in {
        "accepted", "accepted-full-strict-acceptance", "accepted-exact-source"
    }, "Certificate is not explicitly finally accepted; pending/progress packets cannot integrate")
    date = certificate.get("date")
    require(isinstance(date, str) and re.fullmatch(r"\d{4}-\d{2}-\d{2}", date) is not None,
            "Supply the actual accepted certificate date")
    source = certificate["source"]
    proof_commit = source["proofCommit"]
    require(is_hash(proof_commit, 40), "source.proofCommit must be an immutable full Git commit")
    require(source["integratedMain"] == args.latest_main, "Certificate integratedMain is not --latest-main")
    owned = source["ownedSourceSha256"]
    require(set(owned) == set(OWNED_FILES), "Certificate must bind exactly the 13 owned source paths")
    require(owned[ALIGNED_FILE] == REVIEWED_ALIGNED_EI_SHA256,
            "Accepted Aligned source is not the reviewed energy-index-discharge version; "
            "old336 evidence cannot authorize the stronger final-head prose")
    source_bytes = {}
    for path in OWNED_FILES:
        require(is_hash(owned[path]), f"Missing source hash: {path}")
        current = (repo / path).read_bytes()
        require(sha256(current) == owned[path], f"Worktree source differs from accepted certificate: {path}")
        require(sha256(committed_bytes(repo, proof_commit, path)) == owned[path],
                f"Proof checkpoint source differs from accepted certificate: {path}")
        source_bytes[path] = current

    verification = certificate["verification"]
    hosted_receipts = verification.get("receiptFormat") == "cylindrical-native-zero-hosted/v1"
    if hosted_receipts:
        hosted = verification["hosted"]
        require(hosted["logicalRepository"] == "/workspace/scratch/33b22a72589c/unit-vector-flows-lean",
                "Unexpected original hosted source root")
        require(all(is_hash(hosted[key], 40) for key in ("helperCommit", "githubSha", "workflowSha")),
                "Hosted helper, merge-event and workflow identities must be recorded separately")
    expected_roots = [module_of(path) for path in OWNED_FILES]
    actual_roots = verification["expectedStrictRoots"]
    require(isinstance(actual_roots, list) and len(actual_roots) == 13
            and set(actual_roots) == set(expected_roots), "Expected strict roots must be exactly the owned 13")
    require(type(verification.get("freshRootCount")) is int and verification["freshRootCount"] == 13,
            "Certificate does not record all 13 accepted strict roots")
    receipt_entries = verification["strictReceipts"]
    require(isinstance(receipt_entries, dict) and set(receipt_entries) == set(expected_roots),
            "strictReceipts must contain one actual receipt for each owned module")
    receipt_hashes = {}
    for path in OWNED_FILES:
        module = module_of(path)
        entry = receipt_entries[module]
        require(isinstance(entry, dict), f"Receipt entry is not an object: {module}")
        if "path" in entry and "sha256" in entry:
            receipt_path = Path(entry["path"])
            if not receipt_path.is_absolute():
                receipt_path = certificate_path.parent / receipt_path
            raw = receipt_path.read_bytes()
            require(is_hash(entry["sha256"]) and sha256(raw) == entry["sha256"],
                    f"Receipt file hash mismatch: {module}")
            receipt = json.loads(raw)
            receipt_hashes[module] = entry["sha256"]
        elif "receipt" in entry:
            receipt = entry["receipt"]
            # This digest explicitly binds an embedded JSON value, not original file bytes.
            receipt_hashes[module] = {"embeddedCanonicalJsonSha256": canonical_json_digest(receipt)}
        else:
            receipt = entry
            receipt_hashes[module] = {"embeddedCanonicalJsonSha256": canonical_json_digest(receipt)}
        require(receipt["module"] == module, f"Receipt module differs: {module}")
        require(type(receipt["exit_code"]) is int and receipt["exit_code"] == 0,
                f"No successful strict receipt for {module}")
        require(receipt.get("warningAsError") is True
                or "-DwarningAsError=true" in receipt.get("command", []),
                f"Warning-as-error acceptance absent for {module}")
        if hosted_receipts:
            require("path" in entry and "sha256" in entry,
                    f"Hosted receipt must reference its original authenticated bytes: {module}")
            require(receipt.get("stable") is True and receipt.get("all_six_artifacts") is True
                    and receipt.get("warningAsError") is True,
                    f"Hosted strict input/output status is incomplete: {module}")
            before, after = receipt["source_and_imports_before"], receipt["source_and_imports_after"]
            require(before == after, f"Unstable original hosted input maps: {module}")
            require(before[hosted["logicalRepository"] + "/" + path] == owned[path],
                    f"Hosted receipt is for different source bytes: {module}")
            require(receipt["compilerDistribution"]["lean_binary_sha256"] == verification["compilerSha256"],
                    f"Hosted compiler binding differs: {module}")
            execution = receipt["ciExecution"]
            require(str(execution["GITHUB_RUN_ID"]) == str(hosted["runId"])
                    and str(execution["GITHUB_RUN_ATTEMPT"]) == str(hosted["runAttempt"])
                    and execution["GITHUB_SHA"] == hosted["githubSha"]
                    and execution["CONSERVATION_CI_WORKFLOW_SHA"] == hosted["workflowSha"],
                    f"Hosted receipt belongs to a different run/workflow: {module}")
            replay = receipt["sourceReplay"]
            require(replay["kind"] == "fresh-compiler" and replay["strictInvocation"] is True
                    and replay["before"] == replay["after"] and replay["after"]["module"] == module
                    and is_hash(replay["after"]["sha256"]),
                    f"Hosted receipt lacks its original strict recursive-source certificate: {module}")
            stem = hosted["logicalRepository"] + "/.lake/build/lib/lean/" + path[:-5]
            require(set(receipt["artifacts"]) == {stem + suffix for suffix in
                    (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")},
                    f"Hosted six-part paths differ from the original module: {module}")
        else:
            require(receipt["before"] == receipt["after"], f"Unstable inputs in receipt: {module}")
            require(receipt["before"]["source_sha256"] == owned[path],
                    f"Accepted receipt is for different source bytes: {module}")
        require(isinstance(receipt["artifacts"], dict) and len(receipt["artifacts"]) == 6
                and all(is_hash(value) for value in receipt["artifacts"].values()),
                f"Incomplete six-part artifact inventory: {module}")

    audit = certificate["audit"]
    for key, expected in AUDIT_CONTRACT.items():
        require(type(audit.get(key)) is int and audit[key] == expected, f"Audit contract changed: {key}")
    require(type(audit.get("observedDeclarations")) is int and audit["observedDeclarations"] >= 51,
            "Missing actual originating declaration count")
    require(type(audit.get("observedPrivateDeclarations")) is int
            and 0 <= audit["observedPrivateDeclarations"] <= audit["observedDeclarations"],
            "Missing actual private/generated declaration count")
    axioms = audit.get("observedAxioms")
    require(isinstance(axioms, list) and all(isinstance(item, str) for item in axioms)
            and set(axioms) <= STANDARD_AXIOMS, "Actual audit axioms are missing or exceed Std3")
    require(bool(audit.get("inventory")) and is_hash(audit.get("inventorySha256")),
            "Actual exhaustive inventory and its digest are required")
    referee_bytes = args.referee.resolve().read_bytes()
    require(is_hash(args.referee_sha256) and sha256(referee_bytes) == args.referee_sha256,
            "Referee hash differs from the explicitly reviewed final referee")
    recorded_referee_hash = certificate.get("review", {}).get("sourceRefereeSha256")
    require(recorded_referee_hash is None or recorded_referee_hash == args.referee_sha256,
            "Certificate and explicitly reviewed referee hashes differ")
    require(sha256((repo / PAPER_FILE).read_bytes()) == source["paperSourceSha256"],
            "Reviewed paper source changed")
    return {
        "certificate": certificate, "certificateBytes": certificate_bytes,
        "certificateSha256": certificate_hash, "refereeBytes": referee_bytes,
        "refereeSha256": args.referee_sha256, "sources": source_bytes,
        "receiptReferences": receipt_hashes,
    }


def checks_for_node(node_id: str, source_bytes: dict[str, bytes], hashes: dict[str, str]) -> list[dict[str, Any]]:
    zero = "JainFirst/Pairwise/NativeCylindricalZeroSelected.lean"
    aligned = "JainFirst/Pairwise/NativeCylindricalIsolatedFinitenessAligned.lean"
    zn = "JainFirst.Pairwise.NativeCylindricalZero."
    an = "JainFirst.Pairwise.NativeCylindricalIsolated."
    specifications = [
        (zero, zn + "selectedLocalRecovery",
         "Original zero-H datum, actual lower/upper Lagrangian embeddings, the same physical-family selection and positive delta. Every nonstationary centre and every certified section are retained.",
         "All zeros on one genuine open original neighbourhood recover as native strips with literal map C.S.map b; no supplied energy or native recovery premise."),
        (zero, zn + "selected_index_one_of_isolated",
         "Same zero-H/Lagrangian data and positive delta; original LevelRegular, nonstationary centre and isolated native orbit. No relative energy-index or eta <= r premise.",
         "The original selected full Fredholm index is one."),
        (aligned, an + "isolated_set_eq_indexOneQuotient",
         "Original zero-H datum, actual Lagrangian embeddings, original AllStripsRegular at delta and selector eta <= r. No premise that the full chords are distinct.",
         "Equality of the complete original isolated and full-index-one quotient carriers, including identical full-chord pairs; equality alone supplies no finiteness for those self-pairs."),
    ]
    if node_id == TARGETS[0]:
        specifications.extend([
            (aligned, an + "retainedData_outgoing_isolatedStrip_finite",
             "Same literal retained outgoing member, section selection, original AllStripsRegular, eta <= r and distinct complete chords. Every stage. RelativeChainEnergyIndex is derived for this exact selection, not supplied.",
             "Finiteness of the entire IsolatedStrip fibre, with same-selection energy-index and geometric recovery derived; no energy-index, local-recovery, compactness or finite-carrier premise."),
            (aligned, an + "retainedData_incoming_isolatedStrip_finite",
             "Same literal retained incoming member, section selection and original regularity/selector witnesses, distinct complete chords, plus exactly edge notin s, including the empty stage. RelativeChainEnergyIndex is derived for this exact selection.",
             "Finiteness of the entire original incoming isolated fibre with energy-index and local recovery derived from the original data."),
        ])
    else:
        specifications.append((
            TRANSPOSE_FILE,
            "JainFirst.Pairwise.NativeCylindricalDiagonal.increasingIsolatedMatrix_eq_transpose",
            "The same native isolated carrier and identical coefficient weight, under the existing whole-carrier Fintype inputs. This is an existing source reference, not new compiler acceptance or self-pair finiteness.",
            "The paper's increasing-s matrix is the transpose; no map reversal, class negation or weight inversion."
        ))
    return [{
        "path": path, "declaration": name,
        "line": declaration_line(source_bytes[path], name),
        "sourceSha256": hashes[path], "materialHypotheses": hypotheses, "reading": reading,
    } for path, name, hypotheses, reading in specifications]


def unique_paragraph(text: str, predicate: Any, description: str) -> str:
    paragraphs = text.split("\n\n")
    matches = [paragraph for paragraph in paragraphs if predicate(paragraph)]
    require(len(matches) == 1, f"Need exactly one {description}; found {len(matches)}")
    return matches[0]


def own_pending_referee_baseline(repo: Path) -> bytes | None:
    """Permit replacement of exactly our tracked historical pending draft only."""
    path = "blueprint/" + REFEREE_REL
    destination = repo / path
    if not destination.exists():
        return None
    require(destination.is_file() and not destination.is_symlink(),
            "The existing referee must be the regular, tracked own pending draft")
    current = destination.read_bytes()
    require(sha256(current) == OWN_PENDING_REFEREE_SHA256,
            "Existing referee differs from the exact own pending-draft hash; refusing replacement")
    require(committed_bytes(repo, OWN_PENDING_REFEREE_COMMIT, path) == current,
            "Own pending referee does not match its pinned historical Git object")
    require(git(repo, "ls-files", "--", path).decode().strip() == path,
            "Occupied referee path is not the tracked own pending draft")
    return current


def protected_upstream_evidence_paths(repo: Path, commit: str) -> tuple[str, ...]:
    """Guard the exact newly merged evidence/history without rewriting any of it."""
    paths = tuple(git(repo, "ls-tree", "-r", "--name-only", commit, "--",
                      *UPSTREAM_EVIDENCE_ROOTS).decode().splitlines())
    for root in UPSTREAM_EVIDENCE_ROOTS:
        require(any(path == root or path.startswith(root + "/") for path in paths),
                f"Required current-main evidence/history input is missing: {root}")
    return paths


def construct_outputs(args: argparse.Namespace, repo: Path, acceptance: dict[str, Any]) -> tuple[dict[str, bytes], dict[str, Any], dict[str, bytes]]:
    # Always start from the root-supplied latest-main Git object, never stale branch metadata.
    upstream_evidence_paths = protected_upstream_evidence_paths(repo, args.latest_main)
    baseline = {path: committed_bytes(repo, args.latest_main, path)
                for path in METADATA_FILES + FROZEN_FILES + OTHER_GUARDS + upstream_evidence_paths}
    # This file is tracked on our proof branch, not in the latest-main metadata.
    # Retain exact provenance and bytes instead of treating it as a new file or
    # allowing arbitrary occupied evidence paths to be overwritten.
    pending_referee = own_pending_referee_baseline(repo)
    if pending_referee is not None:
        baseline["blueprint/" + REFEREE_REL] = pending_referee
    original = {path: json.loads(baseline[path])
                for path in (MILESTONES, CATALOGUE, SOURCE_AUDIT, MANIFEST)}
    changed = copy.deepcopy(original)
    nodes = indexed_nodes(changed[MILESTONES])
    old_nodes = indexed_nodes(original[MILESTONES])
    catalogue_nodes = indexed_nodes(changed[CATALOGUE])
    old_catalogue_nodes = indexed_nodes(original[CATALOGUE])
    audit = changed[SOURCE_AUDIT]
    old_audit = original[SOURCE_AUDIT]
    manifest = changed[MANIFEST]
    # Current target statuses are read from latest main and preserved below.
    # In particular, never restore the historical Conditional/Open baseline.
    for node_id in UPSTREAM_FORMALIZED:
        require(nodes[node_id]["status"] == "proved",
                f"Latest-main status contradicts the reviewed prose: {node_id}")
    require(nodes[UPSTREAM_COMPARISON_CONSTRUCTION]["status"] == "proved",
            "Latest-main comparison-family construction does not match the reviewed prose")
    require(nodes[UPSTREAM_ENERGY_INDEX]["status"] == "proved",
            "Latest-main retained-member energy-index identity does not match the reviewed prose")
    require(nodes[TARGETS[0]]["status"] == "proved",
            "Latest-main selected rigid finiteness does not match the reviewed Formalized contribution")
    require(PACKET_KEY not in audit and PACKET_KEY not in manifest
            and PACKET_KEY not in changed[CATALOGUE]["sourceEvidence"],
            "This packet key already exists; preserve it and review any follow-up separately")
    for node_id in TARGETS:
        require(old_nodes[node_id] == old_catalogue_nodes[node_id], f"Existing catalogue mirror differs: {node_id}")
        require(old_audit["activeContracts"][node_id]["nodeSha256"] == node_digest(old_nodes[node_id]),
                f"Existing source-audit binding is stale: {node_id}")
        require(isinstance(nodes[node_id]["evidence"], str) and nodes[node_id]["evidence"],
                f"Expected historical evidence paragraph is missing: {node_id}")
        require("Later cylindrical recovery attachment:" not in nodes[node_id]["evidence"]
                and "Later cylindrical isolated/index attachment:" not in nodes[node_id]["evidence"],
                "Attachment already present; do not duplicate it")

    certificate = acceptance["certificate"]
    owned = certificate["source"]["ownedSourceSha256"]
    proof_commit = certificate["source"]["proofCommit"]
    source_bytes = dict(acceptance["sources"])
    # The transpose is already independently source-audited on current main.
    # Do not silently bless changed bytes or claim a fresh owned-root compilation.
    transpose_hash = old_audit["sourceSha256"].get(TRANSPOSE_FILE)
    require(is_hash(transpose_hash), "Existing transpose source needs its own accepted source binding")
    source_bytes[TRANSPOSE_FILE] = (repo / TRANSPOSE_FILE).read_bytes()
    require(sha256(source_bytes[TRANSPOSE_FILE]) == transpose_hash
            and sha256(committed_bytes(repo, args.latest_main, TRANSPOSE_FILE)) == transpose_hash,
            "Existing transpose source differs from current-main accepted evidence")
    explicit_transpose = certificate["source"].get("existingSourceSha256", {}).get(TRANSPOSE_FILE)
    require(explicit_transpose is None or explicit_transpose == transpose_hash,
            "Certificate's existing transpose binding disagrees with latest main")
    all_hashes = {**owned, TRANSPOSE_FILE: transpose_hash}
    for node_id in TARGETS:
        node = nodes[node_id]
        node["evidence"] += "\n\n" + EVIDENCE_APPEND[node_id]
        append_unique(node["files"], DIRECT_FILES)
        catalogue_nodes[node_id].clear()
        catalogue_nodes[node_id].update(copy.deepcopy(node))
        contract = audit["activeContracts"][node_id]
        contract["nodeSha256"] = node_digest(node)
        append_unique(contract["reviewBasis"], [CERTIFICATE_REL, REFEREE_REL])
        append_unique(contract["sourceChecks"], checks_for_node(node_id, source_bytes, all_hashes))
    audit["sourceSha256"].update(all_hashes)
    require(REFEREE_REL not in audit["reviewFiles"], "A prior referee record already occupies this path")
    audit["reviewFiles"][REFEREE_REL] = acceptance["refereeSha256"]

    readme = baseline[README].decode()
    old_readme = unique_paragraph(readme, lambda text: text.startswith(OLD_README_PREFIX), "historical README converse paragraph")
    require("## Cylindrical completed zeros and isolated counts" not in readme, "README contribution already exists")
    updated_readme = readme.replace(old_readme, README_REPLACEMENT + "\n\n" + README_SECTION, 1)
    coordination = baseline[COORDINATION].decode()
    old_claim = unique_paragraph(
        coordination,
        lambda text: text.startswith("Active Codex cylindrical native-zero/index bridge")
        and "session `8cfe`" in text and ": CLAIMED " in text,
        "active session 8cfe coordination claim",
    )
    updated_coordination = coordination.replace(old_claim, COMPLETED_CLAIM, 1)
    history_rel = ("atomic/history/cylindrical-isolated-index-before-"
                   + args.latest_main[:12] + "-" + acceptance["certificateSha256"][:12] + ".json")
    history = {
        "schema": "gexahedron.cylindrical-isolated-index-before/v1",
        "date": certificate["date"], "integratedMain": args.latest_main,
        "proofCommit": proof_commit, "acceptedCertificateSha256": acceptance["certificateSha256"],
        "nodes": {node_id: old_nodes[node_id] for node_id in TARGETS},
        "activeContracts": {node_id: old_audit["activeContracts"][node_id] for node_id in TARGETS},
        "previousOwnedAndTransposeSourceBindings": {
            path: old_audit["sourceSha256"].get(path) for path in all_hashes
        },
        "readme": {"path": README, "replacedParagraph": old_readme},
        "coordination": {"path": COORDINATION, "replacedClaim": old_claim},
        "baselineFileSha256": {path: sha256(value) for path, value in baseline.items()},
    }
    if pending_referee is not None:
        history["preservedOwnPendingReferee"] = {
            "path": "blueprint/" + REFEREE_REL,
            "pinnedDraftCommit": OWN_PENDING_REFEREE_COMMIT,
            "sha256": OWN_PENDING_REFEREE_SHA256,
            "textUtf8": pending_referee.decode("utf-8"),
            "scope": "Exact historical pending source-review draft; preservation does not convert it into compiler or audit acceptance.",
        }
    history_bytes = json_bytes(history)
    inventory_before = graph_inventory(original[MILESTONES])
    inventory_after = graph_inventory(changed[MILESTONES])
    frozen = {path: sha256(baseline[path]) for path in FROZEN_FILES}
    observed_audit = {key: copy.deepcopy(certificate["audit"][key]) for key in (
        *AUDIT_CONTRACT, "observedDeclarations", "observedPrivateDeclarations", "observedAxioms",
        "inventory", "inventorySha256",
    )}
    packet = {
        "date": certificate["date"], "integratedMain": args.latest_main, "proofCommit": proof_commit,
        "actions": list(TARGETS), "statusChanges": {}, "addedActions": [], "retiredActions": [],
        "arrowsAdded": 0, "arrowsRemoved": 0,
        "previousRecords": history_rel, "previousRecordsSha256": sha256(history_bytes),
        "verification": CERTIFICATE_REL, "verificationSha256": acceptance["certificateSha256"],
        "referee": REFEREE_REL, "refereeSha256": acceptance["refereeSha256"],
        "integration": INTEGRATION_REL,
        "sourceSha256": copy.deepcopy(owned),
        "existingTransposeSourceReference": {"path": TRANSPOSE_FILE, "sourceSha256": transpose_hash,
            "newOwnedCompilationClaim": False},
        "strictRootInventory": copy.deepcopy(certificate["verification"]["expectedStrictRoots"]),
        "strictReceiptBindings": acceptance["receiptReferences"],
        "observedOriginAudit": observed_audit,
        "graphBefore": inventory_before, "graphAfter": inventory_after,
        "beforeNodeDigests": {node_id: node_digest(old_nodes[node_id]) for node_id in TARGETS},
        "afterNodeDigests": {node_id: node_digest(nodes[node_id]) for node_id in TARGETS},
        "frozenGeometryBefore": frozen, "frozenGeometryAfter": dict(frozen),
        "statementsAssumptionsStatusesNeedsConditionalOnAndSelectedWitnessesUnchanged": True,
        "allOtherCurrentMainNodeAndContractRecordsPreserved": True,
        "globalSummaryCountsUnchanged": True,
        "scope": "Same-certified-section all-zero recovery and complete isolated/index-one carrier identification; distinct-full-chord isolated finiteness with the original arbitrary-member regularity/selector hypotheses. Both final retained heads derive energy-index for the exact original selection from the upstream universal retained-member theorem; intermediate recovery-based APIs retain their explicit energy-index input. No full-chord self-pair finiteness, downstream comparison analysis or identification with independently selected ordinary-stage complexes, full matrix or index-two boundary assertion. The separate comparison-family construction, chain energy-index identity and same-selected-member rigid finiteness are already Formalized upstream.",
        "reviewedAlignedEnergyIndexSourceSha256": REVIEWED_ALIGNED_EI_SHA256,
        "upstreamRegularityContributionsPreserved": list(UPSTREAM_FORMALIZED),
        "upstreamComparisonFamilyConstructionPreserved": UPSTREAM_COMPARISON_CONSTRUCTION,
        "upstreamEnergyIndexContributionPreserved": UPSTREAM_ENERGY_INDEX,
        "upstreamSelectedRigidFinitenessStatusPreserved": old_nodes[TARGETS[0]]["status"],
        "preservedUpstreamContextSha256": {
            path: sha256(baseline[path]) for path in
            (PAPER_FILE, PAPER_PDF, MATH_REFERENCES) + upstream_evidence_paths
        },
        "rendererBoundary": "This metadata integration script does not run blueprint/build.py or certify renderer regeneration; root performs the ordinary rebuild separately.",
    }
    if pending_referee is not None:
        packet["ownPendingRefereeReplacement"] = {
            "path": "blueprint/" + REFEREE_REL,
            "pinnedDraftCommit": OWN_PENDING_REFEREE_COMMIT,
            "beforeSha256": OWN_PENDING_REFEREE_SHA256,
            "afterSha256": acceptance["refereeSha256"],
            "entireHistoricalTextPreservedIn": history_rel,
        }
    audit[PACKET_KEY] = copy.deepcopy(packet)
    manifest[PACKET_KEY] = copy.deepcopy(packet)
    changed[CATALOGUE]["sourceEvidence"][PACKET_KEY] = {
        "current": True, "evidence": CERTIFICATE_REL,
        "evidenceSha256": acceptance["certificateSha256"],
        "source": "Final accepted exact-source strict receipts, exhaustive actual-origin/public-kind/Std3 audit and independent source/paper review.",
        "scope": packet["scope"],
        "records": [{
            "path": path, "sourceSha256": owned[path],
            "activeSupport": [] if path == OWNED_FILES[-1] else list(TARGETS),
            "role": ("exhaustive origin/export/kind/recursive-axiom audit" if path == OWNED_FILES[-1]
                     else "supporting native recovery/carrier attachment; no action promotion"),
        } for path in OWNED_FILES],
    }

    # Exact preservation checks, independent of hard-coded historical graph counts.
    require(inventory_before == inventory_after, "Graph/status inventory changed")
    require(changed[MILESTONES]["meta"] == original[MILESTONES]["meta"], "Global milestone metadata changed")
    require(list(nodes) == list(old_nodes), "Node order or identities changed")
    require(list(catalogue_nodes) == list(old_catalogue_nodes), "Catalogue order or identities changed")
    for node_id in nodes:
        if node_id in TARGETS:
            require({key: value for key, value in nodes[node_id].items() if key not in {"files", "evidence"}}
                    == {key: value for key, value in old_nodes[node_id].items() if key not in {"files", "evidence"}},
                    f"A protected target-node field changed: {node_id}")
            require(nodes[node_id] == catalogue_nodes[node_id], f"New catalogue mirror differs: {node_id}")
        else:
            require(nodes[node_id] == old_nodes[node_id], f"Unrelated node changed: {node_id}")
    for node_id in catalogue_nodes:
        if node_id not in TARGETS:
            require(catalogue_nodes[node_id] == old_catalogue_nodes[node_id], f"Unrelated catalogue record changed: {node_id}")
    require(nodes["cross-block-equation"] == old_nodes["cross-block-equation"], "Forbidden cross-block-equation edit")
    for key in original[CATALOGUE]["sourceEvidence"]:
        require(changed[CATALOGUE]["sourceEvidence"][key] == original[CATALOGUE]["sourceEvidence"][key],
                f"Existing source-evidence packet changed: {key}")
    for node_id, contract in old_audit["activeContracts"].items():
        if node_id not in TARGETS:
            require(audit["activeContracts"][node_id] == contract, f"Unrelated activeContract changed: {node_id}")
    for path, digest in old_audit["sourceSha256"].items():
        if path not in all_hashes:
            require(audit["sourceSha256"][path] == digest, f"Unrelated source binding changed: {path}")
    for path, digest in old_audit["reviewFiles"].items():
        require(audit["reviewFiles"][path] == digest, f"Existing review hash changed: {path}")
    for key, value in old_audit.items():
        if key not in {"activeContracts", "sourceSha256", "reviewFiles"}:
            require(audit[key] == value, f"Existing audit field/packet changed: {key}")
    for key, value in original[MANIFEST].items():
        require(manifest[key] == value, f"Existing manifest field/packet changed: {key}")
    require(updated_readme.replace(README_REPLACEMENT + "\n\n" + README_SECTION, old_readme, 1) == readme,
            "README edit escaped its single paragraph/adjacent new section")
    require(updated_coordination.replace(COMPLETED_CLAIM, old_claim, 1) == coordination,
            "Coordination edit escaped our own claim")

    outputs = {path: json_bytes(value) for path, value in changed.items()}
    outputs.update({
        README: updated_readme.encode(), COORDINATION: updated_coordination.encode(),
        "blueprint/" + CERTIFICATE_REL: acceptance["certificateBytes"],
        "blueprint/" + REFEREE_REL: acceptance["refereeBytes"],
        "blueprint/" + history_rel: history_bytes,
    })
    integration = {
        "schema": "gexahedron.cylindrical-isolated-index-metadata-integration/v1",
        **copy.deepcopy(packet),
        "inputMetadataSha256": {path: sha256(baseline[path]) for path in METADATA_FILES},
        "outputMetadataSha256": {path: sha256(outputs[path]) for path in METADATA_FILES},
        "mutatedExistingPaths": list(METADATA_FILES) +
            (["blueprint/" + REFEREE_REL] if pending_referee is not None else []),
        "newEvidencePaths": ["blueprint/" + value for value in
                             (CERTIFICATE_REL, REFEREE_REL, INTEGRATION_REL, history_rel)
                             if not (value == REFEREE_REL and pending_referee is not None)],
        "preservationChecks": "All checks in construct_outputs passed on the actual pinned metadata; no compiler or rendering result is manufactured here.",
    }
    outputs["blueprint/" + INTEGRATION_REL] = json_bytes(integration)
    return outputs, integration, baseline


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--latest-main", required=True, help="Full immutable current-main commit; no fetch is performed")
    parser.add_argument("--main-ref", default="refs/remotes/origin/main", help="Locally fetched tracking ref that must equal --latest-main")
    parser.add_argument("--certificate", required=True, type=Path)
    parser.add_argument("--accept-final", required=True, metavar="CERTIFICATE_SHA256", help="Root's explicit full proof/audit acceptance bound to exact certificate bytes")
    parser.add_argument("--referee", required=True, type=Path)
    parser.add_argument("--referee-sha256", required=True, help="Exact independently reviewed final referee bytes")
    parser.add_argument("--output-dir", required=True, type=Path, help="New review bundle directory outside the repository")
    parser.add_argument("--apply", action="store_true", help="After preparing the review bundle, apply only the enumerated guarded metadata/evidence changes")
    args = parser.parse_args()
    repo = args.repo.resolve()
    output_dir = args.output_dir.resolve()
    require(git(repo, "rev-parse", "--show-toplevel").decode().strip() == str(repo), "--repo must be the Git root")
    require(is_hash(args.latest_main, 40), "--latest-main must be a full immutable commit")
    require(git(repo, "rev-parse", args.main_ref).decode().strip() == args.latest_main,
            "Tracking main differs from --latest-main; root must reconcile the newest main first")
    require(not output_dir.is_relative_to(repo), "Review output must be outside the repository")
    require(not output_dir.exists(), "Use a new outside output directory; previous review bundles are immutable")
    head = git(repo, "rev-parse", "HEAD").decode().strip()
    acceptance = read_acceptance(args, repo)
    outputs, integration, baseline = construct_outputs(args, repo, acceptance)
    for path in outputs:
        candidate = repo / path
        require(candidate.resolve().is_relative_to(repo), f"Output path escapes repository: {path}")
        require(not candidate.is_symlink(), f"Refusing a symlink output: {path}")
        if path not in METADATA_FILES:
            if path == "blueprint/" + REFEREE_REL and path in baseline:
                require(sha256(baseline[path]) == OWN_PENDING_REFEREE_SHA256,
                        "Occupied referee is not the exact pinned own draft")
            else:
                require(not candidate.exists(), f"New evidence/history destination already exists: {path}")

    patch = "".join("".join(difflib.unified_diff(
        baseline.get(path, b"").decode().splitlines(keepends=True),
        data.decode().splitlines(keepends=True),
        fromfile="a/" + path if path in baseline else "/dev/null", tofile="b/" + path,
    )) for path, data in outputs.items())
    plan = {
        "mode": "apply-requested" if args.apply else "prepared-only",
        "checkoutHead": head, "latestMain": args.latest_main,
        "certificateSha256": acceptance["certificateSha256"],
        "refereeSha256": acceptance["refereeSha256"],
        "files": [{"path": path, "beforeSha256": sha256(baseline[path]) if path in baseline else None,
                   "afterSha256": sha256(data)} for path, data in outputs.items()],
        "graphBefore": integration["graphBefore"], "graphAfter": integration["graphAfter"],
        "frozenGeometry": integration["frozenGeometryBefore"],
        "noRendererOrCompilerInvoked": True,
        "nextStep": "Root separately runs ordinary blueprint/build.py and performs final integration review.",
    }
    output_dir.mkdir(parents=True)
    for path, data in outputs.items():
        destination = output_dir / "files" / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
    (output_dir / "changes.patch").write_text(patch)
    (output_dir / "plan.json").write_bytes(json_bytes(plan))
    if not args.apply:
        print(f"Prepared {len(outputs)} files outside the checkout: {output_dir}")
        print("No repository writes, compiler invocation, status/dependency change or renderer regeneration.")
        return 0

    # Revalidate immediately before ANY checkout mutation. In particular, do not
    # overwrite pre-merge branch copies with the reviewed current-main snapshots.
    require(git(repo, "rev-parse", "HEAD").decode().strip() == head, "HEAD changed during preparation")
    require(git(repo, "rev-parse", args.main_ref).decode().strip() == args.latest_main,
            "Tracking main advanced during preparation")
    git(repo, "merge-base", "--is-ancestor", args.latest_main, "HEAD")
    git(repo, "merge-base", "--is-ancestor", acceptance["certificate"]["source"]["proofCommit"], "HEAD")
    for path, expected in baseline.items():
        require((repo / path).read_bytes() == expected, f"Pinned metadata/own-draft baseline not present unchanged in checkout: {path}")
    for path, expected in acceptance["sources"].items():
        require((repo / path).read_bytes() == expected, f"Accepted source changed during preparation: {path}")
    require(sha256((repo / TRANSPOSE_FILE).read_bytes()) == integration["existingTransposeSourceReference"]["sourceSha256"],
            "Existing transpose source changed during preparation")
    for path in outputs:
        if path not in baseline:
            require(not (repo / path).exists(), f"Evidence destination appeared during preparation: {path}")

    written: list[str] = []
    try:
        for path, data in outputs.items():
            destination = repo / path
            expected_before = baseline.get(path)
            require(destination.read_bytes() == expected_before if expected_before is not None else not destination.exists(),
                    f"Concurrent edit before writing {path}")
            destination.parent.mkdir(parents=True, exist_ok=True)
            temporary = destination.with_name(destination.name + ".cylindrical-integration-tmp")
            require(not temporary.exists(), f"Temporary output already exists: {temporary}")
            try:
                with temporary.open("xb") as stream:
                    stream.write(data)
                os.replace(temporary, destination)
            finally:
                temporary.unlink(missing_ok=True)
            written.append(path)
        for path in baseline:
            if path in outputs:
                continue
            require((repo / path).read_bytes() == baseline[path], f"Protected file changed during apply: {path}")
    except Exception:
        # Restore only files still equal to our own writes; never undo another
        # process's later content. Any concurrent drift is explicitly reported.
        unrestored = []
        for path in reversed(written):
            destination = repo / path
            if not destination.exists() or destination.read_bytes() != outputs[path]:
                unrestored.append(path)
            elif path in baseline:
                destination.write_bytes(baseline[path])
            else:
                destination.unlink()
        if unrestored:
            print("Concurrent output drift; not overwritten during rollback: " + ", ".join(unrestored), file=sys.stderr)
        raise
    (output_dir / "applied.json").write_bytes(json_bytes({
        "appliedPaths": written, "checkoutHead": head, "latestMain": args.latest_main,
        "compilerRun": False, "rendererRun": False,
    }))
    print(f"Applied {len(written)} strictly scoped metadata/evidence files. Review bundle: {output_dir}")
    print("Root still must run ordinary blueprint/build.py and independently review the integration.")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as error:
        print(f"Integration refused: {error}", file=sys.stderr)
        raise SystemExit(2)
