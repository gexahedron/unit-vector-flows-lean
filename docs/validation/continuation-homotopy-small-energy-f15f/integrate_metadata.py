#!/usr/bin/env python3
"""Attach independently accepted homotopy evidence to one unchanged action."""
from __future__ import annotations
import argparse
from collections import Counter
import copy
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
ACTION = "continuation-homotopies--parameter-small-energy"
SOURCE = "0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6"
ORIGINAL = "3a8ea8802aa4c46d78a832e05e522607f9186e1206b15f7a6b7436d16132a2bc"
PACKET = "docs/validation/continuation-homotopy-small-energy-f15f/accepted-s2"
REVIEW = "continuationHomotopySmallEnergyF15f"
PREFIX = "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/"
FILES = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
         "blueprint/evidence/complete-source-audit.json", "blueprint/math-references.json",
         "blueprint/README.md")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def read(path):
    relative = Path(path)
    require(not relative.is_absolute() and ".." not in relative.parts and
            relative.as_posix() == path, "Invalid repository path")
    full = ROOT / relative
    require(full.is_file() and not full.is_symlink() and full.resolve().is_relative_to(ROOT),
            "Missing or redirected file: " + path)
    return full.read_bytes()

def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def digest(node):
    omit = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return sha(json.dumps({k: v for k, v in node.items() if k not in omit},
                          ensure_ascii=False, sort_keys=True).encode())

def line(path, declaration):
    matches = [i for i, text in enumerate(read(path).decode().splitlines(), 1)
               if re.match(r"\s*(?:(?:noncomputable|private|protected)\s+)*(?:theorem|lemma|def)\s+" +
                           re.escape(declaration) + r"(?:\s|:|\{|\(|$)", text)]
    require(len(matches) == 1, "Declaration is not unique: " + declaration)
    return matches[0]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="Write the reviewed five-file change")
    args = parser.parse_args()
    require(__debug__, "Run without Python optimization")
    accepted_raw = read(PACKET + "/acceptance.json")
    accepted = json.loads(accepted_raw)
    require(accepted["status"] == "accepted" and accepted["action"] == ACTION and
            accepted["proof_source_commit"] == SOURCE, "Missing exact accepted proof")
    require(re.fullmatch(r"[a-f0-9]{40}", accepted["metadata_base_commit"]), "Invalid metadata base")
    expected = {"fresh_owned_roots": 22, "implementation_origins": 21,
                "public_heads": 135, "origin_declarations": 433, "private_declarations": 234}
    require(all(accepted["validation"][k] == v for k, v in expected.items()),
            "Accepted validation scope differs")
    require(set(accepted["validation"]["recursive_axioms"]) ==
            {"propext", "Classical.choice", "Quot.sound"}, "Unexpected recursive axioms")
    require(accepted["validation"]["final_type_sha256"] ==
            "d88aaf0f2c985782746bfbea2ada896e02445855515aa26b1aef77851c1f57f3",
            "Wrong final compiled type")
    records = accepted["source_files"]
    require(len(records) == len({r["path"] for r in records}) == 31, "Incomplete source inventory")
    require(sum("verification_path" in r for r in records) == 1,
            "Exactly the historical producer workflow must have a verification path")
    for record in records:
        verification_path = record.get("verification_path", record["path"])
        if "verification_path" in record:
            require(record["path"] == ".github/workflows/lean-ci.yml" and
                    verification_path == PACKET + "/producer/lean-ci.yml",
                    "Unexpected historical source relocation")
        raw = read(verification_path)
        require(len(raw) == record["bytes"] and sha(raw) == record["sha256"] and
                blob(raw) == record["git_blob_sha1"], "Accepted source changed: " + record["path"])
    controls = accepted["publication_control_files"]
    require(len(controls) == 1 and controls[0]["path"] == ".github/workflows/lean-ci.yml",
            "Unexpected publication workflow binding")
    control = controls[0]
    current_workflow = read(control["path"])
    require(len(current_workflow) == control["bytes"] and sha(current_workflow) == control["sha256"]
            and blob(current_workflow) == control["git_blob_sha1"], "Publication workflow changed")
    for review in accepted["reviews"]:
        require(sha(read(review["path"])) == review["sha256"], "Review changed: " + review["path"])
    before = {name: read(name) for name in FILES}
    base_files = {r["path"]: r for r in accepted["metadata_base_files"]}
    require(set(base_files) == set(FILES), "Wrong metadata base inventory")
    for name, raw in before.items():
        record = base_files[name]
        require(len(raw) == record["bytes"] and blob(raw) == record["git_blob_sha1"] and
                sha(raw) == record["sha256"], "Metadata no longer equals reviewed base: " + name)
    documents = {name: json.loads(raw) for name, raw in before.items() if name.endswith(".json")}
    nodes = documents[FILES[0]]["nodes"]
    original = [n for n in nodes if n["id"] == ACTION]
    require(len(original) == 1 and original[0]["status"] == "open" and
            digest(original[0]) == ORIGINAL, "Original action changed")
    original = original[0]
    by_id = {n["id"]: n for n in nodes}
    require(all(by_id[need]["status"] == "proved" for need in original["needs"]),
            "An original prerequisite is unfinished")
    before_counts = dict(Counter(n["status"] for n in nodes))
    modified = copy.deepcopy(original)
    modified["status"] = "proved"
    modified["files"] = [PREFIX + name + ".lean" for name in
                         ("SelectedGradient", "TranslatedGradient", "FamilyCentral", "Audit")]
    modified["evidence"] = (
        "Proved by retained_homotopy_small_energy in SelectedGradient.lean. For the fixed selected "
        "relative parameter, it constructs positive delta and nonnegative C before quantifying over "
        "every T >= 0, every original ContinuationStrip between complete original HamiltonianChord "
        "endpoints, every closed-strip point and 0 < r <= 1/4. The mass uses the original "
        "translatedData continuationDensity; the derivative is that of the original ambient "
        "embedding of the strip. Compact graph families, uniform taming, exact moving-boundary "
        "straightening, graph-energy domination and ambient derivative readback are derived; no "
        "extra analytic estimate or index/class restriction is assumed. The selected confinement "
        "prerequisite supplies the compact target window. Source 0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6 "
        "passed fresh warnings-as-errors verification of all 22 owned roots in GitHub run 48515535073. "
        "The exhaustive compiled audit checks 21 implementation origins, 135 required public heads, "
        "433 actual-origin declarations including 234 private declarations, and only propext, "
        "Classical.choice and Quot.sound recursively. Independent source, native-receipt and complete "
        "compiled-type review: " + PACKET + "/acceptance.json. Lean's product-domain balls use the max "
        "norm; the documented inclusion of the max-norm ball of radius r/sqrt(2) in the Euclidean "
        "radius-r disc yields the Euclidean-disc formulation with 2*C when the target norm is kept "
        "fixed (the Euclidean-domain operator norm is no larger). Changing the target norm or using "
        "another derivative norm introduces its fixed norm-equivalence factor. That norm conversion is "
        "documented mathematical reasoning, not a separately compiled corollary."
    )
    for name in FILES[:2]:
        doc = documents[name]
        matches = [n for n in doc["nodes"] if n["id"] == ACTION]
        require(len(matches) == 1 and matches[0] == original,
                "The two original action records disagree")
        doc["nodes"] = [copy.deepcopy(modified) if n["id"] == ACTION else n for n in doc["nodes"]]
        restored = copy.deepcopy(doc)
        restored["nodes"] = [original if n["id"] == ACTION else n for n in doc["nodes"]]
        require(restored == json.loads(before[name]), "A peer action or graph field changed")
    new_counts = dict(Counter(n["status"] for n in documents[FILES[0]]["nodes"]))
    require(new_counts == {**before_counts, "open": before_counts["open"] - 1,
                           "proved": before_counts["proved"] + 1}, "Unexpected status delta")
    audit = documents[FILES[2]]
    require(REVIEW not in audit, "This evidence key already exists")
    audit[REVIEW] = {
        "action": ACTION, "status": "proved", "proofSourceCommit": SOURCE,
        "testedMergeCommit": accepted["tested_merge_commit"],
        "publicationBaseCommit": accepted["metadata_base_commit"],
        "acceptance": PACKET + "/acceptance.json", "acceptanceSha256": sha(accepted_raw),
        "provider": accepted["provider"], "validation": accepted["validation"],
        "originalNodeSha256": ORIGINAL, "nodeSha256": digest(modified),
        "statusCountsBefore": before_counts, "statusCountsAfter": new_counts,
        "originalStatementAssumptionsAndNeedsPreserved": True,
        "allOtherActionsPreserved": True, "frozenStructureAndGeometryPreserved": True,
        "scope": accepted["scope"], "evidenceBoundary": accepted["evidence_boundary"],
        "metadataReview": PACKET + "/metadata-review.json"
    }
    contract = audit["activeContracts"][ACTION]
    require(contract["nodeSha256"] == ORIGINAL, "Original active contract digest differs")
    contract["nodeSha256"] = digest(modified)
    contract["reviewBasis"] = [*contract["reviewBasis"], REVIEW]
    checks = [
        ("SelectedGradient", "retained_homotopy_small_energy",
         "The selected original-family theorem derives one threshold and constant for every "
         "nonnegative neck length and every original full native strip, with original density, "
         "boundary tracks, complete chord endpoints and ambient derivative. No extra estimate "
         "or index/homology-class restriction is assumed."),
        ("TranslatedGradient", "exists_original_translated_gradient",
         "The same uniform estimate for the actual translated data with one fixed relative parameter. "
         "This generic helper assumes fixed closed Lagrangian embeddings, the lower range "
         "identification and a common compact confinement carrier; SelectedGradient constructs "
         "these geometric inputs for the selected original family."),
        ("FamilyCentral", "exists_uniform_family_central_gradient",
         "For a smooth family over compact parameter/source/target sets and fixed closed Lagrangian "
         "embeddings, this local helper assumes the actual local equation, boundary labels, smooth "
         "clock zero on the upper boundary, map regularity, confinement and density integrability. "
         "It derives uniform graph/taming, straightening, original-energy and derivative-readback "
         "constants. The native-strip application supplies these local geometric inputs.")
    ]
    for stem, declaration, hypotheses in checks:
        path = PREFIX + stem + ".lean"
        contract["sourceChecks"].append({"path": path, "declaration": declaration,
                                        "line": line(path, declaration),
                                        "materialHypotheses": hypotheses, "role": "proof"})
    hashes = audit["sourceSha256"]
    additions = [(r["path"], r["sha256"]) for r in records if
                 r["path"].startswith(PREFIX) or
                 r["path"] == "tools/lean/continuation_homotopy_small_energy_audit_f15f.py"]
    require(len(additions) == 23, "Wrong owned source fingerprint scope")
    additions += [(PACKET + "/acceptance.json", sha(accepted_raw))]
    additions += [(r["path"], r["sha256"]) for r in accepted["reviews"]]
    for path, digest_value in additions:
        require(path not in hashes or hashes[path] == digest_value,
                "An existing source fingerprint would change: " + path)
        hashes[path] = digest_value
    audit["statusCounts"] = new_counts
    own_reference = documents[FILES[3]]["nodes"][ACTION]
    require("ms-small-energy" in documents[FILES[3]]["references"], "Missing existing standard reference")
    if "ms-small-energy" not in own_reference["references"]:
        own_reference["references"].append("ms-small-energy")
    own_reference["note"] = (
        "The original continuation homotopy small-energy estimate in manuscript section 3.1. "
        "The standard local mean-value estimate is applied to compact graph families after "
        "deriving uniform taming, moving-boundary straightening and comparison with the original "
        "continuation density. McDuff-Salamon, J-holomorphic Curves and Symplectic Topology, "
        "second edition (2012), Lemma 4.3.1 and section 4.3 provide the standard background; the actual relative-family "
        "adapter and all its uniform bounds are proved in ContinuationHomotopySmallEnergy. "
        "See " + PACKET + "/acceptance.json and the compiled-contract review for the fixed-relative-"
        "parameter quantifier order, complete original strips and product-norm qualification."
    )
    after = {name: encode(doc) for name, doc in documents.items()}
    appendix = (
        "\n## Original homotopy small-energy estimate (2026-12-10, f15f)\n\n"
        "The action continuation-homotopies--parameter-small-energy is proved by "
        "ContinuationHomotopySmallEnergy.retained_homotopy_small_energy. Its original statement, "
        "assumptions and three prerequisites are preserved. The fresh hosted build of source "
        "0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6 passed all 22 owned roots; the complete compiled "
        "audit and independent reviews cover 21 implementation origins, 135 required public heads "
        "and 433 declarations (234 private), using only the standard three recursive axioms. "
        "This update changes exactly one Open action to Proved, adds no action or arrow, and "
        "preserves the current frozen geometry and every peer action. "
        "See [accepted evidence](../" + PACKET + "/acceptance.json) and "
        "[metadata review](../" + PACKET + "/metadata-review.json). The compiled estimate uses "
        "product-domain max-norm balls; the Euclidean-disc consequence with a doubled constant, "
        "the same target norm and derivative operator norm is documented in the contract review. "
        "Another target or derivative norm adds its fixed norm-equivalence factor. "
        "This conversion is not a separate compiled theorem.\n"
    )
    readme = before[FILES[4]].decode()
    headline = (f"The active blueprint has **{len(nodes)} actions and "
                f"{sum(len(n['needs']) for n in nodes)} arrows: ")
    old_counts = (f"{before_counts['proved']} Formalized, {before_counts['open']} Open "
                  f"and {before_counts['conditional']} Conditional**.")
    updated_counts = (f"{new_counts['proved']} Formalized, {new_counts['open']} Open "
                      f"and {new_counts['conditional']} Conditional**.")
    headline_matches = list(re.finditer(re.escape(headline) +
        r"(\d+) Formalized, (\d+) Open and (\d+) Conditional\*\*\.", readme))
    require(len(headline_matches) == 1, "Current README headline is missing or ambiguous")
    displayed_match = headline_matches[0]
    displayed_counts = dict(zip(("proved", "open", "conditional"),
                                map(int, displayed_match.groups())))
    require(sum(displayed_counts.values()) == len(nodes),
            "Displayed README counts do not sum to the unchanged action total")
    displayed_headline = displayed_match.group(0)
    updated_headline = headline + updated_counts
    readme = readme[:displayed_match.start()] + updated_headline + readme[displayed_match.end():]
    after[FILES[4]] = (readme + appendix).encode()
    review = {
        "schema": "continuation-homotopy-small-energy-metadata-review-f15f/v1",
        "status": "prepared", "action": ACTION, "proof_source_commit": SOURCE,
        "metadata_base_commit": accepted["metadata_base_commit"],
        "acceptance_sha256": sha(accepted_raw), "original_node_sha256": ORIGINAL,
        "new_node_sha256": digest(modified), "node_count": len(nodes),
        "edge_count": sum(len(n["needs"]) for n in nodes),
        "status_counts_before": before_counts, "status_counts_after": new_counts,
        "changed_node_ids": [ACTION], "new_nodes": [], "new_edges": [],
        "original_statement_assumptions_needs_unchanged": True, "peer_nodes_and_fields_unchanged": True,
        "frozen_layout_not_modified": True,
        "files": {name: {"before_sha256": sha(before[name]), "after_sha256": sha(raw),
                         "after_git_blob_sha1": blob(raw), "after_bytes": len(raw)}
                  for name, raw in after.items()},
        "readme_count_reconciliation": {
            "path": FILES[4], "displayed_before_counts": displayed_counts,
            "actual_before_counts": before_counts, "actual_after_counts": new_counts,
            "before_headline": displayed_headline, "after_headline": updated_headline,
            "only_headline_and_reviewed_appendix_changed": True
        },
        "application": "Use --apply only after independent proof evidence acceptance"
    }
    if args.apply:
        for name, raw in after.items():
            (ROOT / name).write_bytes(raw)
        review["status"] = "applied"
        (ROOT / PACKET / "metadata-review.json").write_bytes(encode(review))
    print(json.dumps(review, ensure_ascii=False, sort_keys=True, indent=2))

if __name__ == "__main__":
    main()
