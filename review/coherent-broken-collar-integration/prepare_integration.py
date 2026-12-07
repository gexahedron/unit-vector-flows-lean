#!/usr/bin/env python3
"""Stage one reviewed broken-collar metadata transaction; never apply or publish it.

New reconstruction, not the unavailable earlier preparer. This script never runs
Lean, invokes the blueprint builder, writes into the checkout, or creates compiler
acceptance. Preview requires a separately accepted archive result. Stage also
requires an independent action review bound to the exact preview and source pins.
The verify-final mode reads a separately applied and normally rebuilt checkout.
"""
import argparse
import copy
import hashlib
import importlib.util
import json
import os
import pathlib
import re
import subprocess
import sys
from collections import Counter

DATA = json.loads(r'''{
  "action": "collar-coverage--broken-collar",
  "owned": {
    "JainFirst/Pairwise/NativeCoherentBrokenCollar.lean": "850719616e92e9505f51a92a7cf1b10aeaea8840e56a54ff6fefe292a2caab0f",
    "JainFirst/Pairwise/NativeCoherentBrokenCollarAssembly.lean": "552d01202398a033675faf3cf76f88ec4722a6915e3421da0379f316361c7e65",
    "JainFirst/Pairwise/NativeCoherentBrokenCollarAudit.lean": "85485051fb6ef0a1b34508400944f672989145ba6c49978a0af1a0226a176f39",
    "JainFirst/Pairwise/NativeCoherentBrokenCollarInitialSelection.lean": "0461cd1c43b8bc0d5d185f1fb959ebf23aee7e8819e31ca744f20a005dd1ba80",
    "JainFirst/Pairwise/NativeOrdinaryCoherentCollar.lean": "1626d4b04631bc982cba93738748bc7c1944503352744a9633dee247456a4be3",
    "JainFirst/Pairwise/NativeOrdinaryCoherentCollarSelected.lean": "2905a7c841561767380b7e474eefdfccbc4eed692661b044a619fe73d178dd80",
    "JainFirst/Pairwise/NativeTrineCoherentCollar.lean": "022bd0d7f9b01d81e2ac8573e085d3293f6a3023a52c052ac63897f10ed5c761",
    "JainFirst/Pairwise/NativeTrineCoherentCollarSelected.lean": "02f99b57a78e52f94478dccda85eb36e59e11636fd02ec21dfef22e381d4f615"
  },
  "needs": [
    "gluing-uniqueness",
    "gluing-smoothness--trine-spliced-source-identifications",
    "gluing-smoothness--proper-stage-spliced-source-identifications",
    "mixed-regularity--native-quotient-coverage",
    "gluing-uniqueness--local-fullness",
    "gluing-uniqueness--trine-injectivity",
    "gluing-uniqueness--trine-local-fullness",
    "strip-gluing--stage-coherent-smooth-recovery",
    "strip-gluing--stage-coherent-physical-equation",
    "strip-gluing--stage-coherent-finite-energy",
    "gluing-convergence--stage-coherent-total-energy",
    "gluing-convergence--stage-coherent-physical-jets",
    "local-index-gluing--stage-coherent-recovered-index-two",
    "gluing-smoothness--stage-coherent-native-continuity",
    "strip-gluing--stage-coherent-nonstationarity",
    "strip-gluing--trine-coherent-smooth-recovery",
    "strip-gluing--trine-coherent-finite-energy",
    "gluing-convergence--trine-coherent-total-energy",
    "gluing-convergence--trine-coherent-physical-jets",
    "local-index-gluing--trine-coherent-recovered-index-two",
    "gluing-smoothness--trine-coherent-native-continuity",
    "strip-gluing--trine-coherent-nonstationarity",
    "collar-coverage--trine-coherent-compact-escape",
    "mixed-regularity--base-native-quotient-coverage"
  ],
  "hypotheses": {
    "gluing-uniqueness": "On one common later neck for the complete original AllStageBrokenConfigurations carrier, the native quotient ray of the same ordinary coherent family C is injective in neck length, including the empty base stage, with the original full outer chords.",
    "gluing-uniqueness--local-fullness": "For every ordinary member b, the same native quotient ray of C is locally full in the original quotient topology at every sufficiently large neck, using the actual full derivative index two and the exact retained base/proper native quotient charts.",
    "gluing-uniqueness--trine-injectivity": "On one common later neck for the complete original TrineHeightBrokenConfigurations carrier, the original quotient ray of the same retained coherent trine family is injective in neck length.",
    "gluing-uniqueness--trine-local-fullness": "For every original trine broken pair, the native quotient ray of the same retained coherent family is locally full on its common tail, at the retained original weight and native-index cap.",
    "strip-gluing--stage-coherent-smooth-recovery": "Every selected zero of the same ordinary coherent correction family has its smooth native recovery with the entire map equal to the literal original restored-offset tube map, with the original parametrized outer chords and boundary data.",
    "strip-gluing--stage-coherent-physical-equation": "Those exact ordinary native recoveries solve the original physical Floer equation for the same P(s), Hamiltonian, almost complex structure, boundary data and correction map.",
    "strip-gluing--stage-coherent-finite-energy": "The exact ordinary native recoveries of that same coherent family have finite original strip energy, for every stage including the empty base stage.",
    "gluing-convergence--stage-coherent-total-energy": "At a later neck common to the complete ordinary carrier, the original energy of each exact same-C native recovery equals the sum of the energies of its original two components.",
    "gluing-convergence--stage-coherent-physical-jets": "The physical jets of the exact native recoveries of the same ordinary coherent family converge to the original component maps in the action's stated shifted coordinates, with the original weight and representatives retained.",
    "local-index-gluing--stage-coherent-recovered-index-two": "The exact recovered ordinary strips have full derivative index two in the original retained proper-stage sections and the unchanged named normalized base product choices, at the initially retained original weight.",
    "gluing-smoothness--stage-coherent-native-continuity": "For every original ordinary broken pair, the full compactified-square map of the same coherent family's native recovery varies continuously with neck length in the original compact-open topology.",
    "strip-gluing--stage-coherent-nonstationarity": "There is one later neck common to the complete ordinary carrier beyond which all exact native recoveries of the same coherent family are nonstationary.",
    "strip-gluing--trine-coherent-smooth-recovery": "Every original regional zero of the same coherent trine family has its smooth native recovery with full map equal to its literal restored-offset original packet map, retaining full chords, boundaries, offsets and correction.",
    "strip-gluing--trine-coherent-finite-energy": "The exact native recoveries of the same coherent trine family have finite energy for the original local-S datum.",
    "gluing-convergence--trine-coherent-total-energy": "At a later neck common to the complete original trine carrier, each same-C native recovery has energy equal to the sum of its original isolated component energies.",
    "gluing-convergence--trine-coherent-physical-jets": "The physical jets of the exact native recoveries of the same coherent trine family converge to its original component maps in the stated shifted coordinates, retaining the original datum, correction family and weight.",
    "local-index-gluing--trine-coherent-recovered-index-two": "The exact coherent trine native recoveries have original full native index two after applying the genuine native-index theorem at the retained initial before-datum cap and the same original regularity and chain-additivity fields.",
    "gluing-smoothness--trine-coherent-native-continuity": "The full compactified-square physical maps of the same coherent trine family vary continuously along the original neck ray; the native recovered maps are literally those physical maps.",
    "strip-gluing--trine-coherent-nonstationarity": "There is one later neck common to the complete original trine broken-pair carrier beyond which the exact native recoveries of the same coherent family are nonstationary.",
    "collar-coverage--trine-coherent-compact-escape": "For arbitrary compact subsets of the original full-chord native quotients, the exact recoveries of the same coherent trine family lie outside them at one later common neck, beyond the retained nonstationarity threshold.",
    "gluing-smoothness--trine-spliced-source-identifications": "The original trine splice coordinate identifications preserve the same component maps, branch data, full outer chords, offsets and weight in the coherent-family construction.",
    "gluing-smoothness--proper-stage-spliced-source-identifications": "The original proper-stage splice coordinate identifications preserve the same ordinary member, full component maps, full outer chords, offsets and weight.",
    "mixed-regularity--native-quotient-coverage": "The original native translation quotient charts cover every required proper-stage native strip at the retained packet weight and actual regular ordinary member.",
    "mixed-regularity--base-native-quotient-coverage": "The original normalized base product chart covers every required native base-stage strip, including stationary cases, at the retained packet weight and named base product choice."
  },
  "source_checks": [
    {
      "path": "JainFirst/Pairwise/NativeCoherentBrokenCollarInitialSelection.lean",
      "declaration": "JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection.exists_selectedCommonCollars",
      "line": 240,
      "materialHypotheses": "Finite graph/indexing instances; Nonempty E; generic height axes; epsilon in (0, pi). Constructs the entire initial packet, both actual coherent families and a common collar. No supplied packet, cap inequality, regular member, continuity, injectivity, index, openness or collar premise."
    },
    {
      "path": "JainFirst/Pairwise/NativeCoherentBrokenCollarInitialSelection.lean",
      "declaration": "JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection.selectedWeightOrder_with_originalCoherentTrineCollars",
      "line": 91,
      "materialHypotheses": "Generic axes and epsilon in (0, pi); all caps chosen before the sole original physical selector, with its complete output retained by the arbitrary-packet hook."
    },
    {
      "path": "JainFirst/Pairwise/NativeCoherentBrokenCollarAssembly.lean",
      "declaration": "JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly.CommonCollarFamily",
      "line": 51,
      "materialHypotheses": "Both actual coherent families share F, a and delta in their types. The original rate and cap certificates remain in the retained initial T and packet. A common positive neck is shared by the exact ordinary and trine collars."
    },
    {
      "path": "JainFirst/Pairwise/NativeCoherentBrokenCollarAssembly.lean",
      "declaration": "JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly.commonOf",
      "line": 61,
      "materialHypotheses": "Supplied actual collars of those same families; restricts both to the maximum neck with literal native-map equality."
    },
    {
      "path": "JainFirst/Pairwise/NativeOrdinaryCoherentCollar.lean",
      "declaration": "JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily",
      "line": 71,
      "materialHypotheses": "Fixed actual StageCorrectionFamily P hw; complete AllStageBrokenConfigurations, original quotient open image/homeomorphism, full native map readback, class and energy sums."
    },
    {
      "path": "JainFirst/Pairwise/NativeTrineCoherentCollar.lean",
      "declaration": "JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily",
      "line": 59,
      "materialHypotheses": "Fixed actual coherent trine family and original positive delta; complete TrineHeightBrokenConfigurations, original quotient open image/homeomorphism, literal recovery and class/energy sums."
    },
    {
      "path": "JainFirst/Pairwise/NativeOrdinaryCoherentCollarSelected.lean",
      "declaration": "JainFirst.Pairwise.NativeOrdinaryCoherentCollar.exists_collarFamily_of_coherent",
      "line": 87,
      "materialHypotheses": "Actual supplied coherent ordinary K and original retained packet/relative/base/Q/regularity data; derives all geometric collar inputs from the same K."
    },
    {
      "path": "JainFirst/Pairwise/NativeTrineCoherentCollarSelected.lean",
      "declaration": "JainFirst.Pairwise.NativeTrineCoherentCollar.exists_collarFamily_of_originalLocalPacket",
      "line": 65,
      "materialHypotheses": "Actual supplied coherent trine C and original packet/native cap/positive delta/rate; derives continuity, quotient injectivity and class for that C."
    },
    {
      "path": "JainFirst/Pairwise/NativeCoherentBrokenCollar.lean",
      "declaration": "JainFirst.Analysis.NativeCoherentBrokenCollar.reciprocalNeckHomeomorph",
      "line": 31,
      "materialHypotheses": "Positive common neck N; exact reciprocal homeomorphism Ioo 0 (1/N) ≃ Ioi N."
    },
    {
      "path": "JainFirst/Pairwise/NativeCoherentBrokenCollar.lean",
      "declaration": "JainFirst.Analysis.NativeCoherentBrokenCollar.collarOfOpenEmbedding",
      "line": 64,
      "materialHypotheses": "Open embedding of the actual original quotient ray; gives a homeomorphism from the punctured interval onto its range."
    }
  ]
}''')
ACTION = DATA["action"]
OWNED = DATA["owned"]
NEEDS = DATA["needs"]
HYPOTHESES = DATA["hypotheses"]
CHECKS = DATA["source_checks"]
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BUILD_BLOB = "ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7"
CONFIGS = {"lean-toolchain", "lake-manifest.json", "lakefile.toml"}
MANIFEST_PATH = "blueprint/evidence/native-coherent-broken-collars.sources.json"
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
FROZEN = (
    "blueprint/frozen.json", "blueprint/frozen_layout.json",
    "blueprint/frozen.lock.json", "blueprint/layout_areas.json",
)
RENDERED = {"blueprint/index.html", "blueprint/dependency_graph.svg"}
GENERATED_NODE_FIELDS = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
MUTABLE_NODE_FIELDS = {"status", "files", "evidence", "conditionalOn"}
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result

    def invalid(value):
        raise ValueError("Nonfinite JSON value: " + value)

    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def metadata_bytes(value):
    # Preserve the existing insertion order to keep unrelated records out of the diff.
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_regular(path):
    path = pathlib.Path(path)
    require(path.is_file() and not path.is_symlink(), "Expected regular file: " + str(path))
    before = path.stat()
    data = path.read_bytes()
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
            "File changed during read: " + str(path))
    return data


def relative_name(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "Unsafe repository path")
    path = pathlib.PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and str(path) == name and name != ".",
            "Noncanonical repository path: " + name)
    return path


def checkout_path(root, name):
    relative_name(name)
    path = root / name
    require(path.resolve().is_relative_to(root), "Path escapes checkout: " + name)
    return path


def read_repo(root, name):
    return read_regular(checkout_path(root, name))


def action_digest(node):
    record = {k: v for k, v in node.items() if k not in GENERATED_NODE_FIELDS}
    return sha(json.dumps(record, ensure_ascii=False, sort_keys=True).encode())


def object_digest(value):
    return sha(json_bytes(value))


def git(root, *args):
    return subprocess.check_output(
        ["git", "-C", str(root), *args], stderr=subprocess.PIPE
    )


def tracked_tree(root, revision):
    require(HEX40.fullmatch(revision), "Full immutable base commit required")
    result = {}
    for raw in git(root, "ls-tree", "-rz", "--full-tree", revision).split(b"\0"):
        if not raw:
            continue
        header, raw_name = raw.split(b"\t", 1)
        mode, kind, oid = header.decode().split()
        name = raw_name.decode("utf-8")
        relative_name(name)
        require(name not in result, "Duplicate tracked path")
        require(kind == "blob", "Submodule requires a separately reviewed preparer: " + name)
        require(mode in {"100644", "100755", "120000"}, "Unexpected tracked mode")
        result[name] = {"mode": mode, "blob": oid}
    return result


def untracked_files(root):
    return sorted(x.decode("utf-8") for x in
                  git(root, "ls-files", "--others", "--exclude-standard", "-z").split(b"\0") if x)


def actual_blob(root, name, mode):
    path = checkout_path(root, name)
    if mode == "120000":
        require(path.is_symlink(), "Tracked symlink changed type: " + name)
        return git_blob(os.fsencode(os.readlink(path)))
    return git_blob(read_regular(path))


def node_map(document):
    rows = document["nodes"]
    result = {n["id"]: n for n in rows}
    require(len(result) == len(rows), "Duplicate action")
    return result


def without_target(document):
    result = copy.deepcopy(document)
    result["nodes"] = [n for n in result["nodes"] if n["id"] != ACTION]
    return result


def check_frozen(root, data):
    lock = unique_json(read_repo(root, "blueprint/frozen.lock.json"))
    require(set(lock["files"]) == {"frozen.json", "frozen_layout.json", "layout_areas.json"},
            "Unreviewed frozen lock inventory")
    for name, digest in lock["files"].items():
        require(sha(read_repo(root, "blueprint/" + name)) == digest, "Frozen lock mismatch: " + name)
    frozen = unique_json(read_repo(root, "blueprint/frozen.json"))
    structure = {
        "groups": data["meta"]["groups"],
        "nodes": [{k: n[k] for k in ("id", "title", "group", "needs")} for n in data["nodes"]],
    }
    require(structure == frozen, "Current graph differs from frozen structure")
    require(lock["nodes"] == len(data["nodes"]) and
            lock["edges"] == sum(len(n["needs"]) for n in data["nodes"]), "Frozen counts differ")
    return {name: sha(read_repo(root, name)) for name in FROZEN}


def check_registered_sources(root, milestones, catalogue, audit):
    live = node_map(milestones)
    candidates = node_map(catalogue)
    require(set(live) <= set(candidates), "Active action missing from canonical catalogue")
    require(all(candidates[k] == v for k, v in live.items()), "Canonical action mirrors differ")
    contracts = audit["activeContracts"]
    require(set(contracts) == set(live), "Source audit must cover exactly active actions")
    required = set()
    for key, node in live.items():
        review = contracts[key]
        require(review["nodeSha256"] == action_digest(node) and
                review["reviewBasis"] and review["sourceChecks"], "Stale action source review: " + key)
        required.update(node["files"])
        required.update(c["path"] for c in review["sourceChecks"])
    require(required <= set(audit["sourceSha256"]), "Source audit omitted a cited source")
    for name, digest in audit["sourceSha256"].items():
        require(HEX64.fullmatch(digest) and sha(read_repo(root, name)) == digest,
                "Registered source drift; do not overwrite another owner: " + name)
    for packet in catalogue.get("sourceEvidence", {}).values():
        if packet.get("current"):
            seen = set()
            for row in packet.get("records", []):
                name = row["path"]
                require(name not in seen, "Duplicate current library source")
                seen.add(name)
                require(sha(read_repo(root, name)) == row["sourceSha256"],
                        "Current library source drift: " + name)


def check_acceptance(root, proof, receipt_raw, inventory_raw, manifest_raw, tree):
    receipt = unique_json(receipt_raw)
    inventory = unique_json(inventory_raw)
    manifest = unique_json(manifest_raw)
    require(receipt["schema"] == "coherent-broken-collar-independent-acceptance/v2" and
            receipt["status"] == "accepted-exact-scoped-artifact" and
            receipt["source_commit"] == proof, "A real exact-source accepted archive result is required")
    for field in ("helper_commit", "workflow_commit"):
        require(HEX40.fullmatch(receipt[field]), "Missing accepted immutable identity: " + field)
    for field in ("run_id", "run_attempt", "job_id", "artifact_id"):
        require(type(receipt[field]) is int and receipt[field] > 0, "Invalid accepted provider identity")
    for field in ("provider_zip_sha256", "evidence_manifest_sha256", "checker_sha256", "pin_sha256",
                  "provider_records_sha256", "provider_job_log_sha256"):
        require(HEX64.fullmatch(receipt[field]), "Missing accepted evidence hash: " + field)
    targets = {name[:-5].replace("/", ".") for name in OWNED}
    require(len(receipt["strict_targets"]) == 8 and set(receipt["strict_targets"]) == targets and
            receipt["fresh_target_count"] == 8 and receipt["fresh_output_parts"] == 48,
            "Eight actual fresh strict roots with all six outputs are required")
    audit = receipt["actual_origin_audit"]
    require(audit["schema"] == "coherent-broken-collar-actual-origin-audit/v1" and
            len(audit["origins"]) == 7 and
            {r["module"] for r in audit["origins"]} ==
            targets - {"JainFirst.Pairwise.NativeCoherentBrokenCollarAudit"}, "Wrong actual origins")
    for key, count in (("required_public", 52), ("required_theorems", 38),
                       ("required_definitions", 10), ("required_inductives", 4)):
        require(audit[key] == count and sum(r[key] for r in audit["origins"]) == count,
                "Changed public-head audit: " + key)
    require(audit["allowed_recursive_axioms"] == ["Classical.choice", "Quot.sound", "propext"],
            "Unexpected recursive axiom boundary")
    require(receipt["project_source_inventory_name"] == "authenticated-project-closure.json" and
            receipt["project_source_inventory_sha256"] == sha(inventory_raw), "Full inventory is not accepted")
    files = inventory["files"]
    require(inventory["schema"] == "full-source-authentication/v1" and
            inventory["source_commit"] == proof and inventory["mismatches"] == [] and
            HEX40.fullmatch(inventory["provider_tree_sha"]) and
            HEX64.fullmatch(inventory["provider_inventory_sha256"]) and
            inventory["checked_files"] == inventory["matching_files"] == len(files) ==
            receipt["project_receipts"] + 3, "Full consumed project/config inventory differs")
    require(type(receipt["project_receipts"]) is int and receipt["project_receipts"] >= 8 and
            type(receipt["external_sources"]) is int and receipt["external_sources"] > 0 and
            receipt["complete_source_modules"] == receipt["project_receipts"] + receipt["external_sources"],
            "Accepted complete source count differs")
    require(CONFIGS <= set(files) and
            all(n in CONFIGS or (n.endswith(".lean") and
                (n.startswith("JainFirst/") or n == "JainFirst.lean")) for n in files),
            "Unreviewed project/config source inventory")
    for name, row in files.items():
        require(name in tree and tree[name]["mode"] in {"100644", "100755"},
                "Consumed source/config is not a tracked regular file: " + name)
        data = read_repo(root, name)
        require(set(row) == {"github_blob_sha", "sha256", "bytes"} and
                git_blob(data) == row["github_blob_sha"] == tree[name]["blob"] and
                sha(data) == row["sha256"] and len(data) == row["bytes"],
                "Consumed ancestor/config drift; obtain new exact-source acceptance: " + name)
    require(manifest["schema"] == "native-coherent-broken-collar-sources/v1" and
            read_repo(root, MANIFEST_PATH) == manifest_raw, "Canonical contribution source manifest differs")
    own_rows = manifest["owned"]
    require(len(own_rows) == 8 and {r["path"]: r["sha256"] for r in own_rows} == OWNED,
            "Owned source scope is not the reviewed eight roots")
    seen = set()
    for row in own_rows + manifest["upstream"]:
        name = row["path"]
        require(name not in seen, "Duplicate contribution source")
        seen.add(name)
        data = read_repo(root, name)
        require(name in tree and git_blob(data) == row["blob"] == tree[name]["blob"] and
                sha(data) == row["sha256"], "Contribution source drift; no upstream overwrite: " + name)
        if name in files:
            require(files[name]["sha256"] == row["sha256"], "Contribution/full closure disagreement")
    require(set(OWNED) <= set(files) and all(files[n]["sha256"] == h for n, h in OWNED.items()),
            "Actual accepted closure omits an owned root")
    return receipt, inventory, manifest


def evidence_text(proof, receipt, destinations, unfinished):
    status_note = (
        "Application status remains Conditional on every unfinished direct route input listed in "
        "conditionalOn; these are preserved graph prerequisites, not new supplied geometric "
        "conclusions in the Lean end-to-end theorem."
        if unfinished else
        "Every preserved direct route input is Formalized; the independently reviewed application "
        "therefore satisfies the blueprint's prerequisite rule for Formalized status."
    )
    return (
        "Accepted exact-source coherent broken-collar construction at " + proof + ". "
        "The end-to-end exists_selectedCommonCollars theorem makes one original local selection "
        "below all before-datum caps, retains its original packet, positive delta, rate, pairGap, "
        "pairAcceptance, offCenter, physical slices, sliced inverse and coherent trine family, "
        "and obtains an actual regular ordinary member and its coherent family at the same F, a "
        "and delta. The original rate remains in that retained selection and packet; the ordinary "
        "StageCorrectionFamily is not separately indexed by a rate. The named normalized base "
        "product and its relative-index registration are retained literally. Over the complete "
        "original trine and all-stage ordinary carriers, including the empty base, one common "
        "positive later neck gives a homeomorphism from Ioo 0 (1/N) onto an open subset of the "
        "original full-chord native translation quotient. The forward map is the exact native "
        "recovery at R=1/t of those same coherent families, with original class and exact energy "
        "addition. Restrictions to any later common neck retain the same corrections and maps. "
        "No supplied collar, continuity, injectivity, index, class, energy or initial-provenance "
        "conclusion is added to the final existence theorem. Exact compiler acceptance records "
        "eight fresh strict roots and forty-eight output parts, and the exhaustive actual-origin "
        "audit records seven implementation origins and fifty-two required public heads "
        "(thirty-eight theorems, ten definitions and four structures), with only the standard "
        "three recursive axioms. The full consumed project source and configuration inventory "
        "is checked against this checkout; official external caches and inherited project "
        "receipt/output linkage retain the explicit acceptance report's trust boundary. "
        + status_note + " All twenty-four incoming arrows are preserved, including the physical "
        "jet and compact-escape route inputs. This punctured-collar contribution does not promote "
        "sequence coverage, FullConverges equivalence, the original Sobolev realization, overlap "
        "coherence, disc collars, full NativeEndGluingAcceptance, boundary weights, compactification "
        "or the final graph theorem. The original statement, assumptions and selected witnesses "
        "are unchanged. Compiler run " + str(receipt["run_id"]) + ", attempt "
        + str(receipt["run_attempt"]) + "; evidence " + destinations["receipt"].removeprefix("blueprint/")
        + "; independent action review " + destinations["review"].removeprefix("blueprint/")
        + "; original action history " + destinations["history"].removeprefix("blueprint/") + "."
    )


def prepare(args):
    root = args.checkout.resolve(strict=True)
    require(root.is_dir() and HEX40.fullmatch(args.base_commit) and HEX40.fullmatch(args.proof_commit),
            "Existing checkout and full immutable source/base pins required")
    require(git(root, "rev-parse", "HEAD").decode().strip() == args.base_commit,
            "Checkout HEAD differs from the clean committed source-integration base")
    require(not git(root, "status", "--porcelain", "--untracked-files=no").strip(),
            "Use a clean isolated checkout; do not stage over existing tracked edits")
    tree = tracked_tree(root, args.base_commit)
    require(git_blob(read_repo(root, "blueprint/build.py")) == BUILD_BLOB,
            "Actual builder changed; review this preparer against the new builder first")
    milestones_raw, catalogue_raw = read_repo(root, MILESTONES), read_repo(root, CATALOGUE)
    milestones, catalogue = unique_json(milestones_raw), unique_json(catalogue_raw)
    live = node_map(milestones)
    require(ACTION in live and live[ACTION]["status"] == "open",
            "The sole target must still be Open; do not overwrite another integration")
    original = live[ACTION]
    require(unique_json(read_regular(args.node)) == original, "Separately supplied latest-main node differs")
    require(original["needs"] == NEEDS and len(NEEDS) == len(set(NEEDS)) == 24,
            "The reviewed twenty-four incoming prerequisites changed")
    blueprint = (root / "blueprint").resolve()
    audit_relative = "blueprint/" + milestones["meta"]["sourceAudit"]
    audit_path = checkout_path(root, audit_relative).resolve()
    require(audit_path.is_relative_to(blueprint) and audit_path != blueprint,
            "meta.sourceAudit escapes the blueprint directory")
    audit_relative = audit_path.relative_to(root).as_posix()
    require(audit_relative in tree, "The canonical source-audit receipt must already be tracked")
    audit_raw = read_regular(audit_path)
    audit = unique_json(audit_raw)
    check_registered_sources(root, milestones, catalogue, audit)
    frozen = check_frozen(root, milestones)
    receipt_raw = read_regular(args.receipt)
    inventory_raw = read_regular(args.project_inventory)
    manifest_raw = read_regular(args.source_manifest)
    receipt, inventory, manifest = check_acceptance(
        root, args.proof_commit, receipt_raw, inventory_raw, manifest_raw, tree
    )
    unfinished = [key for key in NEEDS if live[key]["status"] != "proved"]
    stem = "native-coherent-broken-collars-" + args.proof_commit[:12]
    destinations = {
        "receipt": "blueprint/evidence/" + stem + ".accepted.json",
        "review": "blueprint/evidence/" + stem + ".action-review.json",
        "inventory": "blueprint/evidence/" + stem + ".project-sources.json",
        "history": "blueprint/atomic/history/" + stem + "-before.json",
    }
    require(len(set(destinations.values())) == 4, "Duplicate staged evidence paths")
    for name in destinations.values():
        require(not checkout_path(root, name).exists(), "Do not replace an existing evidence record: " + name)
    updated = copy.deepcopy(original)
    updated["status"] = "conditional" if unfinished else "proved"
    updated["files"] = list(dict.fromkeys(original["files"] + list(OWNED)))
    updated["evidence"] = evidence_text(args.proof_commit, receipt, destinations, unfinished)
    if unfinished:
        updated["conditionalOn"] = [{"node": key, "hypothesis": HYPOTHESES[key]} for key in unfinished]
    else:
        updated.pop("conditionalOn", None)
    require({k: v for k, v in original.items() if k not in MUTABLE_NODE_FIELDS} ==
            {k: v for k, v in updated.items() if k not in MUTABLE_NODE_FIELDS},
            "Target statement, assumptions, witnesses, needs or another immutable field changed")
    new_contract = copy.deepcopy(audit["activeContracts"][ACTION])
    new_contract["nodeSha256"] = action_digest(updated)
    new_contract["reviewBasis"] = list(dict.fromkeys(new_contract["reviewBasis"] + [
        destinations["receipt"].removeprefix("blueprint/"),
        destinations["review"].removeprefix("blueprint/"),
    ]))
    old_checks = {(c["path"], c["declaration"]) for c in new_contract["sourceChecks"]}
    for check in CHECKS:
        item = copy.deepcopy(check)
        item["sourceSha256"] = OWNED[item["path"]]
        key = (item["path"], item["declaration"])
        require(key not in old_checks, "Unexpected existing collar source review; review separately")
        new_contract["sourceChecks"].append(item)
        old_checks.add(key)
    changed_docs = []
    for doc in (milestones, catalogue):
        result = copy.deepcopy(doc)
        result["nodes"] = [copy.deepcopy(updated) if n["id"] == ACTION else n for n in result["nodes"]]
        require(without_target(result) == without_target(doc), "Unrelated action or metadata changed")
        changed_docs.append(result)
    changed_audit = copy.deepcopy(audit)
    changed_audit["activeContracts"][ACTION] = new_contract
    new_counts = dict(Counter(n["status"] for n in changed_docs[0]["nodes"]))
    changed_audit["statusCounts"] = new_counts
    receipt_review_key = destinations["receipt"].removeprefix("blueprint/")
    action_review_key = destinations["review"].removeprefix("blueprint/")
    old_review_files = copy.deepcopy(audit["reviewFiles"])
    require(isinstance(old_review_files, dict) and
            receipt_review_key not in old_review_files and action_review_key not in old_review_files,
            "Do not replace an existing review-file fingerprint")
    known_review_additions = {receipt_review_key: sha(receipt_raw)}
    changed_audit["reviewFiles"] = {**old_review_files, **known_review_additions}
    # The action-review hash is unavailable until a reviewer accepts this draft.
    # Stage adds exactly that one hash; the preview cannot contain its own acceptance.
    added_hashes = {}
    for name, digest in OWNED.items():
        previous = changed_audit["sourceSha256"].get(name)
        require(previous is None or previous == digest, "Do not overwrite a newer reviewed source hash: " + name)
        changed_audit["sourceSha256"][name] = digest
        if previous is None:
            added_hashes[name] = digest
    history = {
        "schema": "coherent-broken-collar-before-integration/v2", "action": ACTION,
        "baseCommit": args.base_commit, "proofCommit": args.proof_commit,
        "originalAction": original, "originalSourceReview": audit["activeContracts"][ACTION],
        "originalMilestonesSha256": sha(milestones_raw), "originalCatalogueSha256": sha(catalogue_raw),
        "originalSourceAuditSha256": sha(audit_raw), "acceptedResultSha256": sha(receipt_raw),
        "projectSourceInventorySha256": sha(inventory_raw),
        "originalStatusCounts": audit["statusCounts"], "proposedStatusCounts": new_counts,
        "originalReviewFiles": old_review_files,
        "reviewFileAdditionsBeforeActionAcceptance": known_review_additions,
        "lateActionReviewFile": action_review_key,
        "scope": (
            "Only this action's status, evidence, file citations and conditionalOn change. "
            "The source audit also records the exact derived statusCounts and two new review-file hashes."
        ),
    }
    updates = {
        MILESTONES: metadata_bytes(changed_docs[0]), CATALOGUE: metadata_bytes(changed_docs[1]),
        audit_relative: metadata_bytes(changed_audit),
        destinations["receipt"]: receipt_raw, destinations["inventory"]: inventory_raw,
        destinations["history"]: json_bytes(history),
    }
    untracked = {}
    for name in untracked_files(root):
        require(name not in destinations.values(), "Existing untracked evidence path would be replaced")
        untracked[name] = sha(read_repo(root, name))
    plan = {
        "schema": "coherent-broken-collar-integration-proposal/v2",
        "state": "proposed-only-no-blueprint-change", "action": ACTION, "repository": REPOSITORY,
        "baseCommit": args.base_commit, "proofCommit": args.proof_commit,
        "preparerSha256": sha(read_regular(pathlib.Path(__file__))),
        "acceptedResultSha256": sha(receipt_raw), "sourceManifestSha256": sha(manifest_raw),
        "projectSourceInventorySha256": sha(inventory_raw),
        "baselineActionDigest": action_digest(original), "proposedActionDigest": action_digest(updated),
        "proposedAction": updated, "proposedSourceReview": new_contract,
        "directInputs": [{"id": key, "status": live[key]["status"], "statement": live[key]["statement"],
                         "assumptions": live[key].get("assumptions"),
                         "witnesses": live[key].get("witnesses"),
                         "actionDigest": action_digest(live[key])} for key in NEEDS],
        "unfinishedDirectInputs": unfinished, "incomingEdgesPreserved": 24,
        "consumedProjectSources": receipt["project_receipts"], "consumedConfigurations": 3,
        "sourceAuditPath": audit_relative, "destinations": destinations,
        "sourceHashAdditions": added_hashes, "frozenSha256": frozen,
        "unrelatedMilestonesDigest": object_digest(without_target(milestones)),
        "unrelatedCatalogueDigest": object_digest(without_target(catalogue)),
        "unrelatedSourceContractsDigest": object_digest(
            {k: v for k, v in audit["activeContracts"].items() if k != ACTION}),
        "originalSourceAuditOtherFieldsDigest": object_digest(
            {k: v for k, v in audit.items()
             if k not in {"activeContracts", "sourceSha256", "statusCounts", "reviewFiles"}}),
        "originalSourceHashes": audit["sourceSha256"],
        "originalStatusCounts": audit["statusCounts"], "proposedStatusCounts": new_counts,
        "originalReviewFiles": old_review_files,
        "reviewFileAdditionsBeforeActionAcceptance": known_review_additions,
        "sourceAuditLateReviewFile": action_review_key,
        "previewReplacementSha256": {name: sha(raw) for name, raw in updates.items()},
        "baselineTracked": tree, "baselineUntrackedSha256": untracked,
        "builderBlob": BUILD_BLOB, "requiredRebuildCommand": ["python3", "blueprint/build.py"],
        "allowedRenderedFiles": sorted(RENDERED),
        "scopeBoundary": (
            "Punctured broken-strip collars only. No sequence coverage, FullConverges, original Sobolev "
            "realization, overlap coherence, disc collar, boundary-weight or full conjecture promotion."
        ),
    }
    require(git(root, "rev-parse", "HEAD").decode().strip() == args.base_commit and
            not git(root, "status", "--porcelain", "--untracked-files=no").strip(),
            "Checkout changed during preparation; repeat against a new exact base")
    return root, plan, updates


def check_action_review(raw, plan, proposal_raw):
    review = unique_json(raw)
    require(review["schema"] == "coherent-broken-collar-action-acceptance/v2" and
            review["decision"] == "accept" and review["action"] == ACTION,
            "Independent acceptance of this concrete action transaction is required")
    for field in ("reviewedBy", "reviewReference"):
        require(isinstance(review[field], str) and review[field].strip(), "Missing independent reviewer")
    for field in (
        "baseCommit", "proofCommit", "preparerSha256", "acceptedResultSha256",
        "sourceManifestSha256", "projectSourceInventorySha256", "baselineActionDigest",
        "proposedActionDigest",
    ):
        require(review[field] == plan[field], "Independent action acceptance is stale: " + field)
    require(review["proposalSha256"] == sha(proposal_raw), "Independent review did not accept this exact preview")
    require(review["preservesTwentyFourInputs"] is True and review["preservesOriginalContract"] is True and
            review["puncturedCollarScopeOnly"] is True, "Independent scope acceptance is incomplete")
    return review


def new_output(path, root):
    out = path.absolute()
    require(not out.exists() and not out.is_symlink(), "Output directory must be new")
    require(not out.resolve().is_relative_to(root) and not root.is_relative_to(out.resolve()),
            "Review output must be outside and separate from the checkout")
    return out


def preview_or_stage(args):
    root, plan, updates = prepare(args)
    out = new_output(args.out, root)
    proposal_raw = json_bytes(plan)
    if args.command == "preview":
        out.mkdir(parents=True)
        (out / "proposal.json").write_bytes(proposal_raw)
        print(json.dumps({"state": plan["state"], "action": ACTION,
                          "proposalSha256": sha(proposal_raw), "proposedActionDigest": plan["proposedActionDigest"],
                          "unfinishedDirectInputs": len(plan["unfinishedDirectInputs"]),
                          "output": str(out / "proposal.json")}, sort_keys=True))
        return
    supplied_proposal = read_regular(args.proposal)
    require(supplied_proposal == proposal_raw, "Preview changed; obtain a new independent review")
    review_raw = read_regular(args.independent_acceptance)
    check_action_review(review_raw, plan, supplied_proposal)
    updates[plan["destinations"]["review"]] = review_raw
    draft_audit = unique_json(updates[plan["sourceAuditPath"]])
    late_key = plan["sourceAuditLateReviewFile"]
    require(late_key == plan["destinations"]["review"].removeprefix("blueprint/") and
            late_key not in draft_audit["reviewFiles"], "Unexpected late source-audit change")
    draft_audit["reviewFiles"][late_key] = sha(review_raw)
    updates[plan["sourceAuditPath"]] = metadata_bytes(draft_audit)
    late_update = {
        "reviewFile": late_key, "sha256": sha(review_raw),
        "draftAuditSha256": plan["previewReplacementSha256"][plan["sourceAuditPath"]],
        "finalAuditSha256": sha(updates[plan["sourceAuditPath"]]),
    }
    require(set(updates) == {MILESTONES, CATALOGUE, plan["sourceAuditPath"], *plan["destinations"].values()},
            "Transaction escaped its exact seven-file metadata/evidence scope")
    transaction = {
        "schema": "coherent-broken-collar-staged-transaction/v2", "state": "staged-not-applied",
        "proposalSha256": sha(proposal_raw), "independentActionAcceptanceSha256": sha(review_raw),
        "plan": plan, "stagedSha256": {name: sha(raw) for name, raw in updates.items()},
        "lateSourceAuditUpdate": late_update,
        "requiredNextSteps": [
            "Review the staged diff and all acceptance records.",
            "Apply only these seven files in an isolated checkout at baseCommit.",
            "Run exactly: python3 blueprint/build.py",
            "Run verify-final with this transaction before publication.",
        ],
    }
    out.mkdir(parents=True)
    for name, raw in updates.items():
        destination = out / "staged" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
    (out / "proposal.json").write_bytes(proposal_raw)
    (out / "transaction.json").write_bytes(json_bytes(transaction))
    print(json.dumps({"state": transaction["state"], "action": ACTION, "files": len(updates),
                      "transactionSha256": sha(json_bytes(transaction)), "output": str(out)}, sort_keys=True))


def verify_final(args):
    root = args.checkout.resolve(strict=True)
    raw = read_regular(args.transaction)
    transaction = unique_json(raw)
    require(transaction["schema"] == "coherent-broken-collar-staged-transaction/v2" and
            transaction["state"] == "staged-not-applied", "Wrong staging transaction")
    plan = transaction["plan"]
    require(plan["schema"] == "coherent-broken-collar-integration-proposal/v2" and plan["action"] == ACTION and
            plan["preparerSha256"] == sha(read_regular(pathlib.Path(__file__))) and
            transaction["proposalSha256"] == sha(json_bytes(plan)), "Plan/helper identity changed")
    expected = transaction["stagedSha256"]
    require(set(expected) == {MILESTONES, CATALOGUE, plan["sourceAuditPath"], *plan["destinations"].values()},
            "Staged scope changed")
    late_paths = {plan["destinations"]["review"], plan["sourceAuditPath"]}
    require({k: v for k, v in expected.items() if k not in late_paths} ==
            {k: v for k, v in plan["previewReplacementSha256"].items()
             if k != plan["sourceAuditPath"]}, "Reviewed replacement hashes changed")
    for name, digest in expected.items():
        require(sha(read_repo(root, name)) == digest, "Applied metadata differs from approved staging: " + name)
    review_raw = read_repo(root, plan["destinations"]["review"])
    require(sha(review_raw) == transaction["independentActionAcceptanceSha256"], "Action acceptance changed")
    check_action_review(review_raw, plan, json_bytes(plan))
    late_key = plan["sourceAuditLateReviewFile"]
    require(late_key == plan["destinations"]["review"].removeprefix("blueprint/"),
            "Late review registration escaped the accepted review file")
    final_audit = unique_json(read_repo(root, plan["sourceAuditPath"]))
    require(final_audit["reviewFiles"].get(late_key) == sha(review_raw),
            "Final source audit does not register the exact independent action acceptance")
    draft_audit = copy.deepcopy(final_audit)
    del draft_audit["reviewFiles"][late_key]
    require(sha(metadata_bytes(draft_audit)) ==
            plan["previewReplacementSha256"][plan["sourceAuditPath"]],
            "Final source audit differs from the reviewed draft beyond the one late hash")
    require(transaction["lateSourceAuditUpdate"] == {
        "reviewFile": late_key, "sha256": sha(review_raw),
        "draftAuditSha256": plan["previewReplacementSha256"][plan["sourceAuditPath"]],
        "finalAuditSha256": expected[plan["sourceAuditPath"]],
    }, "Late source-audit derivation changed")
    current_head = git(root, "rev-parse", "HEAD").decode().strip()
    current_tree = tracked_tree(root, current_head)
    baseline = plan["baselineTracked"]
    allowed = set(expected) | RENDERED
    require(set(baseline) - set(current_tree) <= allowed and
            set(current_tree) - set(baseline) <= allowed, "Unrelated tracked path added or removed")
    for name, row in baseline.items():
        if name in allowed:
            continue
        require(current_tree.get(name) == row and actual_blob(root, name, row["mode"]) == row["blob"],
                "Unrelated tracked file, source, claim or frozen layout changed: " + name)
    existing_untracked = plan["baselineUntrackedSha256"]
    require(set(untracked_files(root)) <= set(existing_untracked) | set(expected),
            "Unrelated untracked file appeared")
    for name, digest in existing_untracked.items():
        require(sha(read_repo(root, name)) == digest, "Pre-existing untracked file changed")
    milestones = unique_json(read_repo(root, MILESTONES))
    catalogue = unique_json(read_repo(root, CATALOGUE))
    audit = unique_json(read_repo(root, plan["sourceAuditPath"]))
    require(node_map(milestones)[ACTION] == node_map(catalogue)[ACTION] == plan["proposedAction"],
            "Target mirrors differ from the independently reviewed action")
    require(object_digest(without_target(milestones)) == plan["unrelatedMilestonesDigest"] and
            object_digest(without_target(catalogue)) == plan["unrelatedCatalogueDigest"],
            "Unrelated node records or metadata changed")
    require(object_digest({k: v for k, v in audit["activeContracts"].items() if k != ACTION}) ==
            plan["unrelatedSourceContractsDigest"] and
            object_digest({k: v for k, v in audit.items()
                           if k not in {"activeContracts", "sourceSha256", "statusCounts", "reviewFiles"}}) ==
            plan["originalSourceAuditOtherFieldsDigest"], "Unrelated source-audit contract or history changed")
    require(audit["statusCounts"] == plan["proposedStatusCounts"] ==
            dict(Counter(n["status"] for n in milestones["nodes"])),
            "Source-audit status counts do not equal the actual changed milestones")
    require(audit["reviewFiles"] == {
        **plan["originalReviewFiles"], **plan["reviewFileAdditionsBeforeActionAcceptance"],
        late_key: sha(review_raw),
    }, "Review-file registry changed beyond the two exact new evidence hashes")
    require(audit["sourceSha256"] == {**plan["originalSourceHashes"], **plan["sourceHashAdditions"]},
            "Unreviewed source-registry change")
    check_registered_sources(root, milestones, catalogue, audit)
    require(check_frozen(root, milestones) == plan["frozenSha256"], "Frozen geometry changed")
    receipt_raw = read_repo(root, plan["destinations"]["receipt"])
    inventory_raw = read_repo(root, plan["destinations"]["inventory"])
    manifest_raw = read_repo(root, MANIFEST_PATH)
    require(sha(receipt_raw) == plan["acceptedResultSha256"] and
            sha(inventory_raw) == plan["projectSourceInventorySha256"] and
            sha(manifest_raw) == plan["sourceManifestSha256"], "Accepted evidence identity changed")
    check_acceptance(root, plan["proofCommit"], receipt_raw, inventory_raw, manifest_raw, current_tree)

    # Read-only use of the exact reviewed builder functions. Its main() is not called.
    builder = checkout_path(root, "blueprint/build.py")
    require(git_blob(read_regular(builder)) == BUILD_BLOB, "Pinned actual builder changed")
    spec = importlib.util.spec_from_file_location("reviewed_broken_collar_blueprint", builder)
    module = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(module)
    data = copy.deepcopy(milestones)
    module.validate_action_inputs(data)
    module.validate_source_review(data)
    expected_svg = module.fixed_graph(data)
    require(read_repo(root, "blueprint/dependency_graph.svg").decode() == expected_svg,
            "Rendered SVG does not match the unchanged frozen geometry and current statuses")
    html = read_repo(root, "blueprint/index.html").decode()
    marker = "const data = "
    require(html.count(marker) == 1, "Rendered blueprint data marker changed")
    start = html.index(marker) + len(marker)
    _, length = json.JSONDecoder().raw_decode(html[start:])
    payload = html[start:start + length]
    rendered_data = unique_json(payload)
    require(html[start + length:start + length + 1] == ";", "Rendered data terminator changed")
    # These pinned builder functions only read and validate preserved metadata.
    expected_data = copy.deepcopy(milestones)
    module.preserved_routes(expected_data)
    for node in expected_data["nodes"]:
        node["sources"] = [{"path": name, "sha256": sha(read_repo(root, name))} for name in node["files"]]
    generated = rendered_data["meta"]["generated"]
    require(isinstance(generated, str) and
            module.datetime.datetime.fromisoformat(generated).utcoffset() ==
            module.datetime.timedelta(0), "Rendered generation time is not UTC")
    expected_data["meta"]["generated"] = generated
    expected_data["meta"]["source_digest"] = sha(read_repo(root, MILESTONES))
    module.add_math_references(expected_data, None)
    require(rendered_data == expected_data,
            "Rendered source citations, node records or metadata differ from the actual builder")
    counts = Counter(n["status"] for n in milestones["nodes"])
    legend = "\n".join(
        f'    <span><i class="key {status}"></i>{label} ({counts[status]})</span>'
        for status, label in module.STATUS_NAMES.items() if counts[status]
    )
    live = node_map(milestones)
    ready = sum(module.open_with_formalized_inputs(n, live) for n in milestones["nodes"])
    if ready:
        legend += ('\n    <span><i class="key inputs-formalized"></i>'
                   f'Open with formalized inputs ({ready})</span>')
    template = read_repo(root, "blueprint/template.html").decode()
    require(template.count("/*BLUEPRINT_DATA*/") == template.count("<!--BLUEPRINT_DAG-->") ==
            template.count("<!--BLUEPRINT_LEGEND-->") == 1, "Unexpected blueprint template")
    expected_html = template.replace("/*BLUEPRINT_DATA*/", payload).replace(
        "<!--BLUEPRINT_DAG-->", expected_svg).replace("<!--BLUEPRINT_LEGEND-->", legend)
    require(html == expected_html, "Rendered header, page code or geometry differs from the original template")
    print(json.dumps({
        "state": "verified-applied-scoped-transaction", "action": ACTION, "proofCommit": plan["proofCommit"],
        "baseCommit": plan["baseCommit"], "currentHead": current_head,
        "transactionSha256": sha(raw), "incomingEdgesPreserved": 24,
        "unrelatedRecordsAndSourcesUnchanged": True, "frozenGeometryUnchanged": True,
        "renderMatchesPinnedBuilder": True,
        "scope": "This verification neither runs the builder nor constitutes new Lean/compiler acceptance.",
    }, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("preview", "stage"):
        p = commands.add_parser(name)
        p.add_argument("--checkout", type=pathlib.Path, required=True)
        p.add_argument("--base-commit", required=True)
        p.add_argument("--proof-commit", required=True)
        p.add_argument("--node", type=pathlib.Path, required=True)
        p.add_argument("--receipt", type=pathlib.Path, required=True)
        p.add_argument("--project-inventory", type=pathlib.Path, required=True)
        p.add_argument("--source-manifest", type=pathlib.Path, required=True)
        p.add_argument("--out", type=pathlib.Path, required=True)
        if name == "stage":
            p.add_argument("--proposal", type=pathlib.Path, required=True)
            p.add_argument("--independent-acceptance", type=pathlib.Path, required=True)
    p = commands.add_parser("verify-final")
    p.add_argument("--checkout", type=pathlib.Path, required=True)
    p.add_argument("--transaction", type=pathlib.Path, required=True)
    args = parser.parse_args()
    if args.command == "verify-final":
        verify_final(args)
    else:
        preview_or_stage(args)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print("BROKEN_COLLAR_INTEGRATION_REJECTED: " + str(error), file=sys.stderr)
        raise
