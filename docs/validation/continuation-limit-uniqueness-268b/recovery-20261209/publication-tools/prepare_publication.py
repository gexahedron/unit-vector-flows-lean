#!/usr/bin/env python3
"""Hosted recovery v1: prepare a target-only overlay, never edit the checkout.

Recreated after workspace loss from recorded source text. This is a new
reviewed revision, not a claim of byte identity with the lost local script.
Default mode emits an unaccepted draft. Accepted mode checks real receipt and
source hashes in one pinned full Git checkout. It does not run Lean or replace
independent acceptance. All outputs must be outside the checkout.
"""
import argparse
import collections
import copy
import difflib
import hashlib
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / "publication-draft.json").read_text())
ORIGINAL = json.loads((HERE / "original-action.json").read_text())
TARGET = "continuation-maps--breaking-limit-uniqueness"
KEY = "continuationLimitUniqueness268b"
PREFIX = "JainFirst.Unconditional.ContinuationLimitUniqueness."
PROTECTED = [
    "blueprint/build.py", "blueprint/template.html", "blueprint/archive_template.html",
    "blueprint/frozen.json", "blueprint/frozen_layout.json", "blueprint/frozen.lock.json",
    "blueprint/layout_areas.json", "blueprint/atomic/decisions.json",
    "blueprint/atomic/coverage.json", "blueprint/math-references.json",
]


def canonical(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def sha(body):
    return hashlib.sha256(body).hexdigest()


def contract_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return sha(json.dumps({k: v for k, v in node.items() if k not in generated},
                          ensure_ascii=False, sort_keys=True).encode())


def safe_path(root, name):
    path = (root / name).resolve()
    if not path.is_relative_to(root) or not path.is_file():
        raise ValueError(f"missing/unsafe repository file: {name}")
    return path


def git(root, *args):
    return subprocess.run(["git", "-C", str(root), *args], check=True,
                          capture_output=True).stdout


def source_checks(source_root):
    rows = []
    for module, name, kind, hypotheses in CONFIG["sourceChecks"]:
        path = f"JainFirst/Unconditional/ContinuationLimitUniqueness/{module}.lean"
        lines = safe_path(source_root, path).read_text().splitlines()
        pattern = r"^run_cmd do" if kind == "verification" else \
            rf"^{re.escape(kind)} {re.escape(name)}(?:\s|\{{|$)"
        hits = [i + 1 for i, line in enumerate(lines) if re.search(pattern, line)]
        if len(hits) != 1:
            raise ValueError(f"source head not uniquely located: {path}/{name}: {hits}")
        row = {
            "path": path, "declaration": PREFIX + name if name != "run_cmd" else
            "run_cmd: exhaustive actual-origin/public-head/contract-body/recursive-axiom audit",
            "line": hits[0], "role": "verification" if kind == "verification" else "statement",
            "materialHypotheses": hypotheses,
        }
        if kind != "verification":
            row["kind"] = {"def": "definition", "structure": "inductive"}.get(kind, kind)
        rows.append(row)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--source-root", type=Path, help="draft-only separate source checkout")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--accepted-receipt", type=Path)
    args = parser.parse_args()
    if CONFIG["action"] != TARGET or CONFIG["publicationKey"] != KEY:
        raise ValueError("publication scope differs from the one claimed action")
    root = args.root.resolve()
    source_root = (args.source_root or root).resolve()
    out = args.out.resolve()
    if out == root or out.is_relative_to(root):
        raise ValueError("output must be outside the input snapshot")
    if out.exists() and any(out.iterdir()):
        raise ValueError("output directory must be new or empty")
    out.mkdir(parents=True, exist_ok=True)
    names = {
        "milestones": "blueprint/milestones.json",
        "catalogue": "blueprint/atomic/catalogue.json",
        "manifest": "blueprint/atomic/manifest.json",
    }
    data = {key: json.loads(safe_path(root, name).read_bytes()) for key, name in names.items()}
    names["audit"] = "blueprint/" + data["milestones"]["meta"]["sourceAudit"]
    data["audit"] = json.loads(safe_path(root, names["audit"]).read_bytes())
    before = copy.deepcopy(data)
    nodes = {n["id"]: n for n in data["milestones"]["nodes"]}
    catalogue_nodes = {n["id"]: n for n in data["catalogue"]["nodes"]}
    if nodes[TARGET] != ORIGINAL or catalogue_nodes[TARGET] != ORIGINAL:
        raise ValueError("target changed since its preserved original contract; re-review first")
    if nodes[TARGET]["needs"] != CONFIG["originalNeeds"]:
        raise ValueError("original prerequisite list changed")
    if not any(nodes[n]["status"] != "proved" for n in CONFIG["originalNeeds"]):
        raise ValueError("both prerequisites are proved; Conditional publication needs new review")
    old_audit = data["audit"]["activeContracts"][TARGET]
    if old_audit["nodeSha256"] != contract_digest(ORIGINAL):
        raise ValueError("original target source-audit binding does not match")
    hashes = {p: sha(safe_path(source_root, p).read_bytes()) for p in CONFIG["ownedFiles"]}
    checks = source_checks(source_root)
    target = copy.deepcopy(ORIGINAL)
    target.update(status="conditional", conditionalOn=CONFIG["conditionalOn"],
                  files=list(dict.fromkeys(ORIGINAL["files"] + CONFIG["ownedFiles"])),
                  evidence=CONFIG["evidencePrefix"])
    accepted = None
    if args.accepted_receipt:
        if source_root != root:
            raise ValueError("accepted overlay must use one complete integrated checkout")
        accepted = json.loads(args.accepted_receipt.read_text())
        if accepted["action"] != TARGET or accepted["result"] != "accepted":
            raise ValueError("actual final acceptance is required")
        for field in ("testedSourceCommit", "publicationSourceCommit"):
            if not re.fullmatch(r"[0-9a-f]{40}", accepted[field]):
                raise ValueError(f"immutable commit required: {field}")
        if Path(git(root, "rev-parse", "--show-toplevel").decode().strip()).resolve() != root:
            raise ValueError("root must be the complete pinned checkout root")
        if git(root, "rev-parse", "HEAD").decode().strip() != accepted["publicationSourceCommit"]:
            raise ValueError("checkout HEAD differs from the accepted publication baseline")
        if git(root, "status", "--porcelain", "--untracked-files=no").strip():
            raise ValueError("tracked checkout has changes before overlay preparation")
        for field in ("strictGate", "audit", "contractReview", "integrationReview"):
            if accepted[field]["result"] != "accepted":
                raise ValueError(f"unaccepted required review: {field}")
        if sorted(accepted["audit"]["standardAxioms"]) != ["Classical.choice", "Quot.sound", "propext"]:
            raise ValueError("unexpected recursive-axiom audit result")
        if accepted["sourceSha256"] != hashes:
            raise ValueError("owned bytes differ from the accepted eight-source inventory")
        for field in ("acceptance", "verification", "strictGate", "audit",
                      "contractReview", "integrationReview"):
            record = accepted[field]
            if sha(safe_path(root, record["path"]).read_bytes()) != record["sha256"]:
                raise ValueError(f"published evidence hash mismatch: {field}")
        for path in PROTECTED:
            safe_path(root, path)
        target["evidence"] += " Accepted evidence: " + accepted["verification"]["path"] + "."
    else:
        target["evidence"] += " DRAFT ONLY: final accepted build/audit/review evidence not attached."
    for name in ("milestones", "catalogue"):
        data[name]["nodes"] = [copy.deepcopy(target) if n["id"] == TARGET else n
                               for n in data[name]["nodes"]]
    current_audit = copy.deepcopy(old_audit)
    current_audit["nodeSha256"] = contract_digest(target)
    current_audit["reviewBasis"] = list(dict.fromkeys(old_audit["reviewBasis"] + [KEY]))
    current_audit["sourceChecks"] = checks
    data["audit"]["activeContracts"][TARGET] = current_audit
    history = {
        "action": TARGET, "originalReadCommit": CONFIG["reviewedMainCommit"],
        "originalAction": ORIGINAL, "originalSourceAudit": old_audit,
        "preservedStatementAssumptionsAndPrerequisites": True,
    }
    (out / "target-after-draft.json").write_bytes(canonical(target))
    (out / "source-audit-target-after-draft.json").write_bytes(canonical(current_audit))
    plan = {
        "revision": CONFIG["recoveryRevision"], "accepted": bool(accepted), "action": TARGET,
        "proposedStatus": "conditional", "originalNeeds": CONFIG["originalNeeds"],
        "conditionalOn": CONFIG["conditionalOn"], "sourceSha256": hashes,
        "ownedRoots": len(CONFIG["ownedFiles"]), "sourceChecks": len(checks),
        "protectedBefore": {p: sha((root / p).read_bytes()) for p in PROTECTED if (root / p).is_file()},
        "missingProtectedSnapshotFiles": [p for p in PROTECTED if not (root / p).is_file()],
        "noInputFilesWritten": True, "builderCommand": ["python3", "blueprint/build.py"],
        "remainingBoundary": CONFIG["remainingBoundary"],
    }
    if not accepted:
        plan["requiredAcceptanceShape"] = {
            "action": TARGET, "result": "pending", "testedSourceCommit": CONFIG["savedProofCommit"],
            "publicationSourceCommit": CONFIG["latestIntegratedProofCommit"],
            "sourceSha256": hashes,
            **{name: {"path": "FILL_WITH_PUBLISHED_REPOSITORY_PATH",
                      "sha256": "FILL_FROM_PUBLISHED_BYTES", "result": "pending"}
               for name in ("acceptance", "verification", "strictGate", "audit",
                            "contractReview", "integrationReview")},
            "auditNote": "audit must also record exactly standardAxioms: propext, Classical.choice, Quot.sound",
        }
        (out / "publication-plan.json").write_bytes(canonical(plan))
        print(json.dumps({"draft": str(out), "accepted": False, "inputWrites": 0}))
        return
    packet = {
        "action": TARGET, "status": "conditional", "current": True,
        "acceptance": accepted["acceptance"]["path"],
        "proofSourceCommit": accepted["testedSourceCommit"],
        "publicationSourceCommit": accepted["publicationSourceCommit"],
        "verification": accepted["verification"],
        "strictGate": accepted["strictGate"], "audit": accepted["audit"],
        "contractReview": accepted["contractReview"], "integrationReview": accepted["integrationReview"],
        "conditionalOn": CONFIG["conditionalOn"], "originalActionHistory": CONFIG["historyPath"],
        "originalActionSha256": contract_digest(ORIGINAL), "originalPrerequisites": ORIGINAL["needs"],
        "originalStatementAssumptionsAndNeedsPreserved": True,
        "allOtherActionsPreserved": True, "frozenStructureAndGeometryPreserved": True,
        "scope": CONFIG["evidencePrefix"], "remainingBoundary": CONFIG["remainingBoundary"],
        "records": [{"path": p, "sourceSha256": h, "activeSupport": [TARGET]}
                    for p, h in hashes.items()],
    }
    for mapping in (data["catalogue"].setdefault("sourceEvidence", {}), data["manifest"], data["audit"]):
        if KEY in mapping:
            raise ValueError("contribution key already exists; do not overwrite")
    data["catalogue"]["sourceEvidence"][KEY] = packet
    history_name = CONFIG["historyPath"]
    if (root / history_name).exists():
        raise ValueError("preserved original history path already exists")
    data["manifest"]["preserved"][history_name.removeprefix("blueprint/")] = sha(canonical(history))
    summary = {k: packet[k] for k in (
        "action", "status", "acceptance", "proofSourceCommit", "publicationSourceCommit",
        "originalActionHistory", "originalPrerequisites", "remainingBoundary",
        "originalStatementAssumptionsAndNeedsPreserved", "allOtherActionsPreserved",
        "frozenStructureAndGeometryPreserved",
    )}
    data["manifest"][KEY] = summary
    data["audit"][KEY] = summary
    for p, h in hashes.items():
        prior = data["audit"]["sourceSha256"].get(p)
        if prior is not None and prior != h:
            raise ValueError(f"existing current source-audit hash differs: {p}")
        data["audit"]["sourceSha256"][p] = h
    counts = collections.Counter(n["status"] for n in data["milestones"]["nodes"])
    data["audit"]["statusCounts"] = {k: counts[k] for k in before["audit"]["statusCounts"]}
    for name in ("milestones", "catalogue"):
        assert [n for n in before[name]["nodes"] if n["id"] != TARGET] == \
               [n for n in data[name]["nodes"] if n["id"] != TARGET]
    assert data["milestones"]["meta"] == before["milestones"]["meta"]
    assert {k: v for k, v in data["audit"]["activeContracts"].items() if k != TARGET} == \
           {k: v for k, v in before["audit"]["activeContracts"].items() if k != TARGET}
    for field in ORIGINAL:
        if field not in {"status", "files", "evidence"}:
            assert target[field] == ORIGINAL[field]
    outputs = {names[k]: canonical(v) for k, v in data.items()}
    outputs[history_name] = canonical(history)
    readme_name = "blueprint/README.md"
    readme = safe_path(root, readme_name).read_text()
    if CONFIG["readmeHeading"] in readme:
        raise ValueError("README contribution heading already exists")
    link = accepted["verification"]["path"]
    link = link.removeprefix("blueprint/") if link.startswith("blueprint/") else "../" + link
    separator = "" if readme.endswith("\n\n") else "\n" if readme.endswith("\n") else "\n\n"
    outputs[readme_name] = (readme + separator + CONFIG["readmeHeading"] + "\n\n"
        "The [accepted continuation limit-uniqueness proof](" + link + ") identifies limits "
        "of the same original native continuation sequence, retaining the supplied family "
        "member, full chords and literal central component. Only the original nonstationary "
        "autonomous factor is quotiented by translation. The proof covers same-end, opposite-end "
        "and interior/broken comparisons; the central component may have zero energy. The "
        "universal actual-family theorem applies directly to the nine stored paper families; "
        "no separately compiled nine-constructor eliminator is claimed. This one action is "
        "**Conditional** on its two unchanged original convergence producers. Existence, "
        "extraction, index preservation and compactification retain their separate obligations. "
        "The original statement, assumptions, arrows and frozen geometry are preserved.\n").encode()
    patch = []
    plan["changedFiles"] = []
    overlay = out / "overlay"
    for name, body in outputs.items():
        old = (root / name).read_bytes() if (root / name).is_file() else b""
        path = overlay / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(body)
        plan["changedFiles"].append({"path": name, "beforeSha256": sha(old) if old else None,
                                     "afterSha256": sha(body)})
        patch.extend(difflib.unified_diff(old.decode().splitlines(keepends=True),
                     body.decode().splitlines(keepends=True), fromfile="a/" + name, tofile="b/" + name))
    (out / "proposed.patch").write_text("".join(patch))
    (out / "publication-plan.json").write_bytes(canonical(plan))
    print(json.dumps({"overlay": str(overlay), "accepted": True, "inputWrites": 0,
                      "changedFiles": len(outputs)}))


if __name__ == "__main__":
    main()
