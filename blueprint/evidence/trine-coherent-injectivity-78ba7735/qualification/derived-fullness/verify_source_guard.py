#!/usr/bin/env python3
"""Read-only exact-source guards for the derived trine fullness review.

No Lean, Git mutation, cache mutation or canonical blueprint write is used.
The recorded compiler foundation is inherited, not replayed by this script.
"""

import argparse
import hashlib
import json
import pathlib
import subprocess


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args])


def git_blobs(ref, paths):
    paths = list(paths)
    if not paths:
        return {}
    data = subprocess.check_output(
        ["git", "cat-file", "--batch"],
        input="".join(f"{ref}:{p}\n" for p in paths).encode(),
    )
    offset = 0
    result = {}
    for path in paths:
        end = data.index(b"\n", offset)
        fields = data[offset:end].split()
        offset = end + 1
        if fields[-1] == b"missing":
            result[path] = None
            continue
        size = int(fields[-1])
        result[path] = data[offset:offset + size]
        offset += size + 1
    assert offset == len(data)
    return result


def compare(expected, actual):
    errors = []
    for path, digest in expected.items():
        data = actual.get(path)
        got = sha(data) if data is not None else None
        if got != digest:
            errors.append({"path": path, "expected": digest, "actual": got})
    return errors


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", default="55af71be04b820333c47a8c10f0c72a66b7f269b")
    parser.add_argument("--proof", default="78ba7735e7ef72d5437bfd1da2a2e3970e44155a")
    parser.add_argument("--proof-checkout", default="/private/tmp/jain-draft-resume-pr34-20261207")
    parser.add_argument("--pr34-inventory", default="research/agents/draft_pr_resume_20261207/pr34_review/provenance/consumed-project-sources.json")
    args = parser.parse_args()
    out = pathlib.Path(__file__).resolve().parent
    main_ref = git("rev-parse", args.main).decode().strip()
    checkout = pathlib.Path(args.proof_checkout)
    proof_ref = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    assert proof_ref == args.proof
    assert not subprocess.check_output(["git", "-C", str(checkout), "status", "--porcelain", "--untracked-files=no"])

    evidence_path = "blueprint/evidence/native-coherent-local-fullness.json"
    evidence_bytes = git("show", f"{main_ref}:{evidence_path}")
    evidence = json.loads(evidence_bytes)
    receipt_bytes = git("show", f"{main_ref}:blueprint/{evidence['independentAcceptance']}")
    receipt = json.loads(receipt_bytes)
    assert sha(receipt_bytes) == evidence["independentAcceptanceSha256"]
    assert receipt["sourceHashes"] == evidence["sourceSha256"]
    expected = receipt["projectSourceSha256"] | receipt["rootConfigSha256"]
    main_bytes = git_blobs(main_ref, expected)
    proof_bytes = {p: (checkout / p).read_bytes() if (checkout / p).is_file() else None for p in expected}
    main_errors = compare(expected, main_bytes)
    proof_errors = compare(expected, proof_bytes)

    support = {}
    for key in ["independentAcceptance", "sourceReview", "readableEvidence", "independentVerifier", "providerArchiveHelper", "independentCodeReview"]:
        path = "blueprint/" + evidence[key]
        data = git("show", f"{main_ref}:{path}")
        support[path] = {"expected": evidence[key + "Sha256"], "actual": sha(data), "pass": sha(data) == evidence[key + "Sha256"]}

    owned = [{"path": p, "expected": digest, "main": sha(main_bytes[p]), "pr34": sha(proof_bytes[p]), "pass": sha(main_bytes[p]) == digest == sha(proof_bytes[p])} for p, digest in evidence["sourceSha256"].items()]
    result = {
        "schema": "jain-first.derived-local-fullness-source-guard.v2",
        "main": main_ref, "pr34Proof": proof_ref,
        "acceptedFullnessProof": receipt["proofSourceCommit"],
        "acceptedReceiptSha256": sha(receipt_bytes),
        "acceptedRun": receipt["runId"], "acceptedAttempt": receipt["runAttempt"],
        "acceptedArtifact": receipt["artifactId"], "acceptedArtifactSha256": receipt["artifactSha256"],
        "acceptedStatus": receipt["status"],
        "projectSources": len(receipt["projectSourceSha256"]),
        "rootConfigurations": len(receipt["rootConfigSha256"]),
        "currentMainMismatches": main_errors, "pr34Mismatches": proof_errors,
        "ownedSources": owned, "publishedSupportBindings": support,
        "validationScope": receipt["validationScope"],
        "pass": not main_errors and not proof_errors and all(x["pass"] for x in owned) and all(x["pass"] for x in support.values()),
        "noCompilationPerformed": True,
    }
    inventory_path = pathlib.Path(args.pr34_inventory)
    if inventory_path.is_file():
        inventory_bytes = inventory_path.read_bytes()
        inventory = json.loads(inventory_bytes)
        expected_pr34 = {p: r["sha256"] for p, r in inventory.items()}
        current = git_blobs(main_ref, inventory)
        inherited = {p: digest for p, digest in expected_pr34.items() if not inventory[p]["owned"]}
        present_owned = {p: digest for p, digest in expected_pr34.items() if inventory[p]["owned"] and current[p] is not None}
        pr34_current_errors = compare(inherited | present_owned, current)
        pr34_proof_errors = compare(expected_pr34, {p: (checkout / p).read_bytes() if (checkout / p).is_file() else None for p in inventory})
        result["pr34ConsumedInputGuard"] = {
            "inventoryPath": str(inventory_path), "inventorySha256": sha(inventory_bytes),
            "projectSources": sum(p.endswith(".lean") for p in inventory),
            "rootConfigurations": sum(not p.endswith(".lean") for p in inventory),
            "inheritedProjectSources": sum(p.endswith(".lean") and not r["owned"] for p, r in inventory.items()),
            "ownedProjectSources": sum(p.endswith(".lean") and r["owned"] for p, r in inventory.items()),
            "absentOwned": [p for p, r in inventory.items() if r["owned"] and current[p] is None],
            "currentMainMismatches": pr34_current_errors, "proofMismatches": pr34_proof_errors,
            "pass": not pr34_current_errors and not pr34_proof_errors,
        }
        result["pass"] &= result["pr34ConsumedInputGuard"]["pass"]
    result["verifierSha256"] = sha(pathlib.Path(__file__).read_bytes())
    (out / "accepted-fullness-current-source-guard.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"pass": result["pass"], "main": main_ref, "proof": proof_ref, "acceptedProjectSources": result["projectSources"], "rootConfigurations": result["rootConfigurations"], "pr34ConsumedInputGuard": result.get("pr34ConsumedInputGuard"), "reportSha256": sha((out / "accepted-fullness-current-source-guard.json").read_bytes())}, indent=2))
    if not result["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
