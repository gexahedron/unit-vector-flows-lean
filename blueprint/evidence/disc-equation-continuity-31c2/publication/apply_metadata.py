#!/usr/bin/env python3
"""Publish one already accepted action, with unchanged builder and peer bytes.

This script performs no Lean execution and no Git mutation. It is intentionally
pinned to the accepted proof merge and the separately preserved evidence packet.
The independent publication reviewer must accept the resulting worktree before
the hosting workflow may commit it. Re-running this script on the same seed is
safe: the three input JSON files must be either the base or the exact intended
result, and no other pending edit is permitted.
"""

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from collections import Counter

sys.dont_write_bytecode = True

BASE = "afc5284228b0c3911280656a87c79dc78b24cc40"
BASE_TREE = "a83bf9a628decdf52f709f122765aca9c9d1d3c9"
BASE_PARENT = "c1c934802392ac4e943129acb8841a146269128c"
PROOF_MERGE = "2463501c08a95b1ba2d8067b14a89b9724250902"
PROOF_MERGE_TREE = "e2c9fe4029ea90e0978586935d5f702169454ca3"
PROOF_MERGE_PARENT = "6027a23af790a24510a5e0bfbfcabf9258b9dd51"
SOURCE = "0fd6fcdf8cf404ab1b45fd589e537448ea84df43"
INTEGRATION = "8120a2aab65eb74d79555573b972817d1ce5447e"
CHECKED_BASE = "91b15b1071cda809af2291ec25274899fa6ec472"
EVIDENCE = "e454d936940a58ede719c27e2918c3e54f6b5c7d"
BOOTSTRAP = "4d714506a02280ddc4781c5985d03ccebde88ad8"
BOOTSTRAP_TREE = "95ff6d3a31a46504acc18f969335404a260f08b2"
OBSOLETE_SETUP = "c92c87d03c15a28fb2a09603912e38cf18073442"
ACTION = "face-pregluing--disc-equation-continuity"
KEY = "discEquationContinuityAccepted31c2"
OWN = "blueprint/evidence/disc-equation-continuity-31c2/"
TEMP_WORKFLOW = ".github/workflows/disc-equation-publication-31c2.yml"
RECEIPT = OWN + "publication/preparation-receipt.json"
REVIEW_REPORT = OWN + "publication/independent-publication-review.json"
ACCEPTANCE = OWN + "acceptance.json"
ACCEPTANCE_SHA256 = "c3ad8ab861728bf23ee9bddb0142105e03bb80f1d443b880288c617b547153b3"
BUILDER = "blueprint/build.py"
BUILDER_SHA256 = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
OLD_NODE_SHA256 = "9ee1187d14d0fd692179bcf287f9771870a8a5ae21726f1d791b37bec8f87491"
OUTPUTS = [
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/index.html",
    "blueprint/dependency_graph.svg",
]
COUNTS_BEFORE = {"proved": 600, "open": 186, "conditional": 5}
COUNTS_AFTER = {"proved": 601, "open": 185, "conditional": 5}
SOURCE_PINS = {
    "JainFirst/Unconditional/DiscEquationContinuity/Audit.lean": "ba352be574a5f342f90d217defb20b6a5e936fdca7637392c7f65417aa77ca7d",
    "JainFirst/Unconditional/DiscEquationContinuity/Generic.lean": "b5f25e8959089e9d51d739cdf4a45c5d265775c51d6aa8351017b6b992f4bc6a",
    "JainFirst/Unconditional/DiscEquationContinuity/Main.lean": "fd614567fa81117221a5c4a4c1ac06a6cb852e0ddd9e390893edcb3bbf857702",
    "JainFirst/Unconditional/DiscEquationContinuity/Ordinary.lean": "51a304b580f1084c83e2ff281c30ca2734feb7a17db92f113ae4fc1cdc10751f",
    "JainFirst/Unconditional/DiscEquationContinuity/OrdinaryBackground.lean": "6a8d7f1ed13f5b97a7f27916f541f2115b321def0a369e7753afdeff6186802d",
    "JainFirst/Unconditional/DiscEquationContinuity/OrdinaryModel.lean": "bcbeb06df5de2f9a1bd46c978863f40cc910b8fb42b2a6218bfacd5b144870bb",
    "JainFirst/Unconditional/DiscEquationContinuity/Readers.lean": "b1cced06d66b12c4abd869e1418fc009bc34c346b6105e0f7c449d1dae29b452",
    "JainFirst/Unconditional/DiscEquationContinuity/Trine.lean": "9a279f82ec729f8e46ba11f6d304bfd27ae7c3c611db23e68f193533cf4e690a",
    "JainFirst/Unconditional/DiscEquationContinuity/TrineData.lean": "4f543a33df77554492a36adb04d8223f3868cfd1fac6ae44cf381926ea2d5a25",
    "JainFirst/Unconditional/DiscEquationContinuity/TrineLiteral.lean": "04936ce6e42f6664db4cfd7a7f330cbbffd5d84722c87f4d9c7cdc67ef10a70f"
}
EXPORTED_PINS = [
    {
        "path": ".github/workflows/disc-equation-continuity-check-31c2.yml",
        "gitBlob": "35ce3d8102c976b7368a6e370e7dd969ba51ea87",
        "sha256": "316272209d501b129f9340dfea2357032a735438f05b7149708efc10121f125c"
    },
    {
        "path": "JainFirst/Unconditional/DiscEquationContinuity/Audit.lean",
        "gitBlob": "a838a2023721a3e920f3e1bb0bbd595bb600bd4e",
        "sha256": "ba352be574a5f342f90d217defb20b6a5e936fdca7637392c7f65417aa77ca7d"
    },
    {
        "path": "JainFirst/Unconditional/DiscEquationContinuity/Generic.lean",
        "gitBlob": "96406ade59c01a25eadd2009137a11f835c74708",
        "sha256": "b5f25e8959089e9d51d739cdf4a45c5d265775c51d6aa8351017b6b992f4bc6a"
    },
    {
        "path": "JainFirst/Unconditional/DiscEquationContinuity/Main.lean",
        "gitBlob": "45f6332ef534acb8ab33cf1a6ab5ab7eef6a7be6",
        "sha256": "fd614567fa81117221a5c4a4c1ac06a6cb852e0ddd9e390893edcb3bbf857702"
    },
    {
        "path": "JainFirst/Unconditional/DiscEquationContinuity/Ordinary.lean",
        "gitBlob": "7d1f23471320650494ea6c11f1d5d131f54a8b9e",
        "sha256": "51a304b580f1084c83e2ff281c30ca2734feb7a17db92f113ae4fc1cdc10751f"
    },
    {
        "path": "JainFirst/Unconditional/DiscEquationContinuity/OrdinaryBackground.lean",
        "gitBlob": "c9a53a419041331c215bdd3a5ce098771d22b365",
        "sha256": "6a8d7f1ed13f5b97a7f27916f541f2115b321def0a369e7753afdeff6186802d"
    },
    {
        "path": "JainFirst/Unconditional/DiscEquationContinuity/OrdinaryModel.lean",
        "gitBlob": "af3375b3716322abebe82207935709b27b19f6ee",
        "sha256": "bcbeb06df5de2f9a1bd46c978863f40cc910b8fb42b2a6218bfacd5b144870bb"
    },
    {
        "path": "JainFirst/Unconditional/DiscEquationContinuity/Readers.lean",
        "gitBlob": "9a57e12a99c91b1e673566c9d3732fbebe61d281",
        "sha256": "b1cced06d66b12c4abd869e1418fc009bc34c346b6105e0f7c449d1dae29b452"
    },
    {
        "path": "JainFirst/Unconditional/DiscEquationContinuity/Trine.lean",
        "gitBlob": "f5b95fe82af5df6feb52352bae44390dfcd467b3",
        "sha256": "9a279f82ec729f8e46ba11f6d304bfd27ae7c3c611db23e68f193533cf4e690a"
    },
    {
        "path": "JainFirst/Unconditional/DiscEquationContinuity/TrineData.lean",
        "gitBlob": "2d1b4dfc2545b30227a0018e18a02e87af2ff683",
        "sha256": "4f543a33df77554492a36adb04d8223f3868cfd1fac6ae44cf381926ea2d5a25"
    },
    {
        "path": "JainFirst/Unconditional/DiscEquationContinuity/TrineLiteral.lean",
        "gitBlob": "819c119a5f1b314d75e9811c9975236e135e1d54",
        "sha256": "04936ce6e42f6664db4cfd7a7f330cbbffd5d84722c87f4d9c7cdc67ef10a70f"
    },
    {
        "path": "ci/lean/contributions/disc-equation-continuity-20261208-31c2.json",
        "gitBlob": "6e14218b29bd55830cc5250fc248a10c30deac35",
        "sha256": "02909b32f1b070612276b84b3f5343c84c301bf3fe9d03d28051bc7ecd80f16a"
    },
    {
        "path": "lake-manifest.json",
        "gitBlob": "91cb985e775b02a98ea5f72c4c696893702c6e03",
        "sha256": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10"
    },
    {
        "path": "lakefile.toml",
        "gitBlob": "8ca984471b85e5b56644f7aa12d55f988beb7f58",
        "sha256": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d"
    },
    {
        "path": "lean-toolchain",
        "gitBlob": "00f848359b1cdaf7c12cd6b7acc5b4364752e154",
        "sha256": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a"
    },
    {
        "path": "tools/lean/ci.py",
        "gitBlob": "e54aab6a61d786c96d0ea94301f92240e4296ae5",
        "sha256": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"
    },
    {
        "path": "tools/lean/disc_equation_continuity_evidence_31c2.py",
        "gitBlob": "ca48b073592c7ecc2c9d03a05a8710e0d2ae4fb9",
        "sha256": "5bda3386087c6e4599436498f7f5faea72a60b28e8cfd12dde70cb343b250dfc"
    },
    {
        "path": "tools/lean/lean_gate.py",
        "gitBlob": "6ca3bf0ddf9629f721a4c1c494534d33da641d4b",
        "sha256": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e"
    }
]
MAIN = "JainFirst/Unconditional/DiscEquationContinuity/Main.lean"
READERS = "JainFirst/Unconditional/DiscEquationContinuity/Readers.lean"
GENERIC = "JainFirst/Unconditional/DiscEquationContinuity/Generic.lean"
AUDIT = "JainFirst/Unconditional/DiscEquationContinuity/Audit.lean"
CITATIONS = [MAIN, READERS, GENERIC, AUDIT]
NAMESPACE = "JainFirst.Unconditional.DiscEquationContinuity."
NODE_EVIDENCE = (
    "Proved for the exact original retained W equations and the already named "
    "source and target maps. original_disc_equation_continuity covers every "
    "original ordinary stage (including the empty stage), ordinary and local-S "
    "carrier, fixed attaching node and positive base scale. On one fixed "
    "positive closed source ball inside the actual regions, the state equation "
    "is smooth and its values and actual Frechet derivatives vary continuously "
    "in scale uniformly over the ball in the original target norm; the nonzero "
    "centre residual is retained. The existing selected retained-W producer "
    "supplies the physical domains. All 10 owned roots passed fresh strict checks "
    "at source 0fd6fcdf8cf404ab1b45fd589e537448ea84df43 in run 48199369452/1. "
    "The exhaustive nine-origin audit covers 322 declarations, 158 private "
    "declarations and 44 required public heads with only Quot.sound, "
    "Classical.choice and propext. Independent original-contract and original-"
    "artifact reviews accepted that exact source. Merge 2463501c08a95b1ba2d8067b14a89b9724250902 "
    "preserves the accepted source; evidence commit e454d936940a58ede719c27e2918c3e54f6b5c7d "
    "and this metadata publication are not new Lean executions. See "
    "evidence/disc-equation-continuity-31c2/acceptance.json and "
    "evidence/disc-equation-continuity-31c2/publication/README.md."
)
CHECK_SPECS = [
    (MAIN, "LocalC1Equation", 38, "definition",
     "For the exact DiscScaleFrameFamily: one positive fixed closed source ball "
     "inside the original regions, state smoothness, and uniform continuity of "
     "values and actual state Frechet derivatives on a positive-scale window."),
    (MAIN, "pulledEquation_zero", 50, "original residual readback",
     "The same frame family and original equation; reads back its actual value "
     "at the zero source vector and does not assume or assert a zero residual."),
    (MAIN, "original_disc_equation_continuity", 87, "full original action",
     "The same retained W, original StageWeight, 0 < epsilonL < pi and "
     "W.PhysicalDomains supplied by the selected retained-W producer; all "
     "ordinary stages including empty, full ordinary and local-S carriers, "
     "each fixed node and every positive base scale."),
    (READERS, "pulledEquation", 90, "exact transported equation",
     "The original completed source and original base-scale conformal L4 target "
     "of the given retained frame family, using its named source and target maps."),
    (READERS, "readers_ae", 63, "actual derivative readback",
     "The same frame family, positive scale and completed source vector; the "
     "three actual jet readers agree almost everywhere with the retained jets."),
    (READERS, "valueReader_eq", 76, "actual value readback",
     "The same frame family, scale and source vector; the bounded value reader "
     "is the original physical value at each point of the closed strip."),
    (GENERIC, "UniformStateC1On", 26, "uniform C1 definition",
     "Continuity in the parameter, uniformly over the fixed source ball, of "
     "the equation values and its actual state Frechet derivative in operator norm."),
    (GENERIC, "UniformStateC1On.postcomp_isometry", 46, "target transfer",
     "The existing uniform C1 control and state differentiability, transported "
     "through the fixed linear isometry to the original measured target."),
    (GENERIC, "exists_uniformC1_of_restoredModel", 82, "generic analytic attachment",
     "Smooth physical coefficients on their open domain, continuous actual "
     "background/readers/nonzero offset parameters, the base-domain condition "
     "and the literal equation/model identity; no continuity of the desired "
     "original equation is assumed."),
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def reviewed_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    record = {k: v for k, v in node.items() if k not in generated}
    return digest(json.dumps(record, ensure_ascii=False, sort_keys=True).encode("utf-8"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True)
    parser.add_argument("--seed", required=True)
    parser.add_argument("--receipt", required=True)
    args = parser.parse_args()
    repo = Path(args.repo).resolve()
    require(re.fullmatch(r"[0-9a-f]{40}", args.seed) is not None, "Expected immutable seed SHA")
    seed = args.seed

    def git(*arguments):
        result = subprocess.run(
            ["git", "-C", str(repo), *arguments], check=False,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        require(result.returncode == 0,
                "Git read failed: " + " ".join(arguments) + "\n" +
                result.stderr.decode("utf-8", errors="replace"))
        return result.stdout

    def show(ref, path):
        return git("show", ref + ":" + path)

    def tree(ref):
        result = {}
        for item in git("ls-tree", "-r", "-z", ref).split(b"\0"):
            if not item:
                continue
            metadata, name = item.split(b"\t", 1)
            mode, kind, oid = metadata.decode("ascii").split(" ")
            result[name.decode("utf-8")] = (mode, kind, oid)
        return result

    def commit(ref):
        headers = git("cat-file", "-p", ref).split(b"\n\n", 1)[0].splitlines()
        return (
            next(line[5:].decode("ascii") for line in headers if line.startswith(b"tree ")),
            [line[7:].decode("ascii") for line in headers if line.startswith(b"parent ")],
        )

    def path_bytes(path):
        target = repo / path
        require(not target.is_symlink() and target.is_file(), "Expected regular file: " + path)
        require(target.resolve().is_relative_to(repo), "File escaped checkout: " + path)
        return target.read_bytes()

    def pending():
        changes = {
            p.decode("utf-8")
            for p in git("diff", "--no-ext-diff", "--no-renames", "--name-only", "-z", seed, "--").split(b"\0")
            if p
        }
        untracked = {
            p.decode("utf-8")
            for p in git("ls-files", "--others", "--exclude-standard", "-z").split(b"\0")
            if p
        }
        return changes, untracked

    require(Path(git("rev-parse", "--show-toplevel").decode().strip()).resolve() == repo,
            "--repo must be the checkout root")
    require(git("rev-parse", "HEAD").decode().strip() == seed, "HEAD is not the requested seed")
    receipt_arg = Path(args.receipt)
    receipt_path = receipt_arg if receipt_arg.is_absolute() else repo / receipt_arg
    require(receipt_path.resolve() == (repo / RECEIPT).resolve(), "Unexpected receipt path")
    require(commit(BASE) == (BASE_TREE, [BASE_PARENT]), "Metadata base identity/parent changed")
    require(commit(PROOF_MERGE) == (PROOF_MERGE_TREE, [PROOF_MERGE_PARENT, SOURCE]),
            "Original proof merge identity/parents changed")
    require(commit(BOOTSTRAP) == (BOOTSTRAP_TREE, [BASE, EVIDENCE, OBSOLETE_SETUP]),
            "Publication bootstrap identity/parents changed")
    git("merge-base", "--is-ancestor", BOOTSTRAP, seed)

    base_tree, bootstrap_tree, seed_tree, evidence_tree = (
        tree(BASE), tree(BOOTSTRAP), tree(seed), tree(EVIDENCE)
    )
    for path, item in bootstrap_tree.items():
        require(seed_tree.get(path) == item, "Seed changed a bootstrap file: " + path)
    for path in seed_tree.keys() - bootstrap_tree.keys():
        require(path.startswith(OWN) or path == TEMP_WORKFLOW,
                "Seed added an unowned path: " + path)
    for path in base_tree.keys() | seed_tree.keys():
        if not path.startswith(OWN) and path != TEMP_WORKFLOW:
            require(base_tree.get(path) == seed_tree.get(path),
                    "Seed changed a non-owned base path: " + path)
    accepted_paths = {p for p in evidence_tree if p.startswith(OWN)}
    require(ACCEPTANCE in accepted_paths and len(accepted_paths) > 15,
            "Missing accepted evidence inventory")
    for path in accepted_paths:
        require(seed_tree.get(path) == evidence_tree[path],
                "Accepted evidence was changed or removed: " + path)
    require(TEMP_WORKFLOW in seed_tree, "Expected the guarded temporary publication workflow")
    require(not git("diff", "--cached", "--name-only", "-z"),
            "Publication starts with an unchanged Git index")
    changed_before, untracked_before = pending()
    require(changed_before <= set(OUTPUTS), "Unrelated pending tracked edits")
    require(untracked_before <= {RECEIPT, REVIEW_REPORT}, "Unrelated untracked files")

    acceptance_bytes = path_bytes(ACCEPTANCE)
    require(digest(acceptance_bytes) == ACCEPTANCE_SHA256, "Accepted record fingerprint changed")
    require(acceptance_bytes == show(EVIDENCE, ACCEPTANCE), "Accepted record is not exact evidence")
    acceptance = json.loads(acceptance_bytes)
    execution = acceptance["execution"]
    expected_execution = {
        "source_head": SOURCE, "executed_integration": INTEGRATION,
        "actual_checked_base": CHECKED_BASE,
        "run_id": 48199369452, "run_attempt": 1, "job_id": 147947418736,
        "artifact_id": 16236870084, "run_and_job_conclusion": "success",
        "fresh_compiler_records": 10, "fresh_output_files": 60,
        "stable_inherited_files": 32851,
        "all_required_heads_and_private_generated_declarations_covered": True,
    }
    for key, value in expected_execution.items():
        require(execution.get(key) == value, "Accepted execution field mismatch: " + key)
    require(execution["audit_summary"] == {
        "declarations": 322, "distinct_axioms": ["Quot.sound", "Classical.choice", "propext"],
        "origins": 9, "private": 158, "required_public": 44,
    }, "Accepted exhaustive audit changed")
    require({k.replace(".", "/") + ".lean": v for k, v in execution["source_sha256"].items()}
            == SOURCE_PINS, "Accepted source inventory changed")
    require(acceptance["action"]["id"] == ACTION and
            acceptance["action"]["original_contract_unchanged"] is True and
            acceptance["action"]["original_reviewed_action_digest"] == OLD_NODE_SHA256,
            "Accepted original contract identity changed")
    for item in EXPORTED_PINS:
        path = item["path"]
        require(base_tree[path][2] == item["gitBlob"] and
                seed_tree[path] == base_tree[path] and
                digest(path_bytes(path)) == item["sha256"],
                "Accepted source/control bytes changed: " + path)
    require(digest(path_bytes(BUILDER)) == BUILDER_SHA256 and
            path_bytes(BUILDER) == show(BASE, BUILDER), "The normal builder changed")

    raw_base = {path: show(BASE, path) for path in OUTPUTS[:3]}
    originals = {path: json.loads(raw) for path, raw in raw_base.items()}
    milestones, catalogue, audit = (copy.deepcopy(originals[p]) for p in OUTPUTS[:3])
    nodes = {n["id"]: n for n in milestones["nodes"]}
    require(len(nodes) == len(milestones["nodes"]) == 791, "Unexpected active nodes")
    require(sum(len(n["needs"]) for n in nodes.values()) == 2338, "Unexpected active edges")
    require(dict(Counter(n["status"] for n in nodes.values())) == COUNTS_BEFORE,
            "Unexpected base status counts")
    require(audit["activeNodeCount"] == 791 and audit["activeEdgeCount"] == 2338 and
            audit["statusCounts"] == COUNTS_BEFORE, "Unexpected audit base counts")
    old_node = nodes[ACTION]
    require(old_node["status"] == "open" and reviewed_digest(old_node) == OLD_NODE_SHA256,
            "Original action changed before publication")
    require(audit["activeContracts"][ACTION]["nodeSha256"] == OLD_NODE_SHA256,
            "Original audit binding changed")
    for field, accepted_field in [
        ("statement", "statement"), ("assumptions", "assumptions"),
        ("needs", "ordered_needs"),
    ]:
        require(old_node[field] == acceptance["action"][accepted_field],
                "Original action contract differs from accepted record: " + field)
    require(all(nodes[p]["status"] == "proved" for p in old_node["needs"]),
            "A direct prerequisite is not proved in the exact metadata base")
    catalogue_matches = [n for n in catalogue["nodes"] if n["id"] == ACTION]
    require(len(catalogue_matches) == 1 and catalogue_matches[0] == old_node,
            "Catalogue and active original action differ")
    require(KEY not in audit and KEY not in catalogue["sourceEvidence"],
            "Scoped acceptance key already exists in the immutable base")
    require(not (set(SOURCE_PINS) & set(audit["sourceSha256"])),
            "Unexpected pre-existing equation source pins in immutable base")

    for node in (old_node, catalogue_matches[0]):
        node["status"] = "proved"
        node["files"] = list(CITATIONS)
        node["evidence"] = NODE_EVIDENCE
    new_node_digest = reviewed_digest(old_node)
    checks = []
    for path, name, line, role, hypotheses in CHECK_SPECS:
        source_line = path_bytes(path).decode("utf-8").splitlines()[line - 1]
        require(re.match(r"(?:def|theorem)\s+" + re.escape(name) + r"(?:\s|[(:]|$)", source_line),
                "Actual declaration location changed: " + path + ":" + str(line))
        checks.append({
            "path": path, "declaration": NAMESPACE + name, "line": line,
            "sourceSha256": SOURCE_PINS[path], "materialHypotheses": hypotheses, "role": role,
        })
    contract = audit["activeContracts"][ACTION]
    contract["nodeSha256"] = new_node_digest
    contract["reviewBasis"] = list(contract["reviewBasis"]) + [KEY]
    contract["sourceChecks"] = checks
    audit["sourceSha256"].update(SOURCE_PINS)
    audit["statusCounts"] = dict(COUNTS_AFTER)
    record = {
        "action": ACTION, "statusChange": "open -> proved",
        "proofSourceCommit": SOURCE, "originalCIIntegration": INTEGRATION,
        "actualCheckedBase": CHECKED_BASE, "run": 48199369452, "attempt": 1,
        "artifact": 16236870084, "subsequentSourcePreservingMerge": PROOF_MERGE,
        "evidenceCommit": EVIDENCE,
        "acceptance": "evidence/disc-equation-continuity-31c2/acceptance.json",
        "acceptanceSha256": ACCEPTANCE_SHA256,
        "independentReviews": copy.deepcopy(acceptance["reviews"]),
        "sourceSha256": dict(SOURCE_PINS),
        "freshOwnedRoots": 10, "auditSummary": copy.deepcopy(execution["audit_summary"]),
        "originalContractUnchanged": True,
        "scope": (
            "Publish the already independently accepted complete original same-W "
            "positive-scale disc-equation continuity action. The source-preserving "
            "merge and this metadata delivery are subsequent publication steps; "
            "no new mathematical source or Lean execution."
        ),
        "newLeanRunClaimed": False,
        "nodesAdded": 0, "nodesRemoved": 0, "arrowsAdded": 0, "arrowsRemoved": 0,
    }
    audit[KEY] = record
    catalogue["sourceEvidence"][KEY] = {
        "current": True, "proofSourceCommit": SOURCE,
        "originalCIIntegration": INTEGRATION, "actualCheckedBase": CHECKED_BASE,
        "subsequentSourcePreservingMerge": PROOF_MERGE, "evidenceCommit": EVIDENCE,
        "run": 48199369452, "attempt": 1,
        "acceptance": record["acceptance"], "acceptanceSha256": ACCEPTANCE_SHA256,
        "records": [
            {"path": path, "sourceSha256": sha, "activeSupport": [ACTION]}
            for path, sha in SOURCE_PINS.items()
        ],
    }
    require(dict(Counter(n["status"] for n in milestones["nodes"])) == COUNTS_AFTER,
            "Unexpected resulting status counts")
    before_node = next(n for n in originals[OUTPUTS[0]]["nodes"] if n["id"] == ACTION)
    require({k for k in before_node if before_node[k] != old_node[k]} ==
            {"status", "files", "evidence"}, "Publication changed the action contract")
    expected_values = dict(zip(OUTPUTS[:3], (milestones, catalogue, audit)))
    expected_bytes = {p: json_bytes(value) for p, value in expected_values.items()}
    for path in OUTPUTS[:3]:
        require(path_bytes(path) in (raw_base[path], expected_bytes[path]),
                "Pending metadata does not equal the base or exact intended result: " + path)
    preserved_history = {
        path: path_bytes(path) for path in ("blueprint/archived.html", "blueprint/bundled.html")
    }
    for path, raw in expected_bytes.items():
        (repo / path).write_bytes(raw)

    # Execute the unchanged builder normally: no freeze, relayout, wrapper,
    # intercepted output, relaxed gate, or fabricated renderer result.
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    result = subprocess.run(
        [sys.executable, "-B", BUILDER], cwd=repo, env=env, check=False
    )
    require(result.returncode == 0, "The unchanged blueprint builder failed")
    for path, raw in expected_bytes.items():
        require(path_bytes(path) == raw, "Builder changed input metadata: " + path)
    for path, raw in preserved_history.items():
        require(path_bytes(path) == raw, "Historical rendered page changed: " + path)
    changed_after, untracked_after = pending()
    require(changed_after == set(OUTPUTS),
            "Builder output escaped the exact five allowed paths: " + repr(sorted(changed_after)))
    require(untracked_after <= {RECEIPT, REVIEW_REPORT}, "Builder created unrelated untracked files")
    require(not git("diff", "--cached", "--name-only", "-z"), "The Git index changed")
    require(git("rev-parse", "HEAD").decode().strip() == seed, "Git HEAD changed")
    for item in EXPORTED_PINS:
        require(digest(path_bytes(item["path"])) == item["sha256"],
                "Source/control changed during rendering: " + item["path"])

    receipt = {
        "schema": "disc-equation-continuity-metadata-preparation-v1",
        "status": "prepared", "action": ACTION,
        "acceptedProofSource": SOURCE, "acceptedIntegration": INTEGRATION,
        "actualCheckedBase": CHECKED_BASE, "acceptedEvidence": EVIDENCE,
        "base": BASE, "proofMerge": PROOF_MERGE, "bootstrap": BOOTSTRAP, "seed": seed,
        "builder": BUILDER, "builderSha256": BUILDER_SHA256, "builderExitCode": 0,
        "preservationPassed": True, "newLeanRunClaimed": False,
        "changedPaths": list(OUTPUTS),
        "countsBefore": COUNTS_BEFORE, "countsAfter": COUNTS_AFTER,
        "originalNodeSha256": OLD_NODE_SHA256, "newNodeSha256": new_node_digest,
        "sourceSha256": SOURCE_PINS, "acceptanceSha256": ACCEPTANCE_SHA256,
        "acceptedEvidenceFilesPreserved": len(accepted_paths),
        "activeNodeCount": 791, "activeEdgeCount": 2338,
        "outputSha256": {p: digest(path_bytes(p)) for p in OUTPUTS},
        "historicalRenderedPagesUnchanged": list(preserved_history),
        "independentReviewRequiredBeforeCommit": True,
    }
    require((repo / RECEIPT).resolve().is_relative_to(repo), "Receipt escaped checkout")
    require(not (repo / RECEIPT).is_symlink(), "Receipt is a symlink")
    (repo / RECEIPT).parent.mkdir(parents=True, exist_ok=True)
    (repo / RECEIPT).write_bytes(json_bytes(receipt))
    final_changed, final_untracked = pending()
    require(final_changed == set(OUTPUTS) and final_untracked <= {RECEIPT, REVIEW_REPORT},
            "Unexpected final publication paths")
    print(json.dumps({
        "status": "prepared", "action": ACTION, "base": BASE, "seed": seed,
        "changedPaths": OUTPUTS, "newNodeSha256": new_node_digest,
        "independentReviewRequiredBeforeCommit": True,
    }, ensure_ascii=False))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print("Metadata publication refused: " + str(error), file=sys.stderr)
        raise SystemExit(1)
