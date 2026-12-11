#!/usr/bin/env python3
"""Bind the final proof-plan and manuscript validation to their exact files."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
D = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
spec = json.loads((D / "spec.json").read_text())
migration = json.loads((D / "migration.json").read_text())
paper = json.loads((D / "paper/build-provenance.json").read_text())
nodes = json.loads((ROOT / "blueprint/milestones.json").read_text())["nodes"]
counts = Counter(n["status"] for n in nodes)
actual = {"nodes": len(nodes), **{k: counts[k] for k in ("proved", "open", "conditional")}}
assert actual == spec["targetCounts"] == migration["after"]
assert sum(len(n["needs"]) for n in nodes) == migration["afterEdges"] == 1600
for path, digest in migration["reviewSha256"].items():
    assert sha(ROOT / path) == digest, path
for path, digest in migration["protectedFiles"].items():
    assert sha(ROOT / path) == digest, path

changed = subprocess.check_output(
    ["git", "diff", "--name-only", spec["baseline"]], cwd=ROOT, text=True).splitlines()
for path in changed:
    assert not path.startswith(("JainFirst/", "tools/lean/", "ci/lean/", ".github/")), path
    assert path not in {"JainFirst.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"}, path
    assert not path.startswith("blueprint/evidence/proof-reduction-0afad/"), path
subprocess.run(["git", "diff", "--check"], cwd=ROOT, check=True)

tex = ROOT / "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
pdf = tex.with_suffix(".pdf")
assert paper["texSha256"] == sha(tex)
assert paper["pdfSha256"] == sha(pdf)
assert paper["manuscriptSearchCount"] == 88
assert paper["allOldLabelsPreserved"] and not paper["numberingChanges"]
assert not paper["revisedOverfullBoxesPt"] and not paper["spansOutsidePage"]
log = (D / "paper/final-build.txt").read_text()
for token in ("Missing character:", "LaTeX Font Warning:", "There were undefined references",
              "There were undefined citations", "Overfull \\hbox"):
    assert token not in log, token

artifacts = [
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
    "blueprint/frozen.json", "blueprint/frozen_layout.json", "blueprint/frozen.lock.json",
    "blueprint/layout_areas.json", "blueprint/layout-audit.json", "blueprint/math-references.json",
    "blueprint/evidence/complete-source-audit.json", "blueprint/index.html",
    "blueprint/dependency_graph.svg", "blueprint/archived.html",
    str(tex.relative_to(ROOT)), str(pdf.relative_to(ROOT)),
]
notes = ["README.md", "post-migration-review.md", "manuscript-review.md", "pdf-review.md",
         "migration.json", "blueprint-build.txt", "paper/build-provenance.json",
         "paper/tex-environment.json", "paper/pdf-identity-review.json"]
receipt = {
    "schema": 1, "date": "2026-12-11", "baseline": spec["baseline"],
    "before": migration["before"], "after": actual,
    "arrowsBefore": migration["beforeEdges"], "arrowsAfter": migration["afterEdges"],
    "newRetirements": 5, "priorAdoption": spec["priorAdoption"],
    "newActions": 0, "statusPromotionsByThisContribution": 0,
    "priorAdoptedEvidenceUnchanged": True, "leanSourceOrGateChanges": False,
    "newLeanCompilationClaim": False,
    "validationScriptSha256": sha(Path(__file__)),
    "blueprintBuild": {"command": "python blueprint/build.py", "exitCode": 0,
                       "outputSha256": sha(D / "blueprint-build.txt")},
    "reviewSha256": {**migration["reviewSha256"],
                     **{str((D / p).relative_to(ROOT)): sha(D / p) for p in notes}},
    "protectedSha256": migration["protectedFiles"],
    "artifactSha256": {p: sha(ROOT / p) for p in artifacts},
    "pdf": {"pages": paper["pages"], "labels": paper["newLabelCount"],
            "numberingChanges": paper["numberingChanges"], "manuscriptSearches": 88,
            "overfullBoxes": [], "outsidePageSpans": []},
    "scope": "Actual final-five proof-plan migration, unchanged validator build, exact donor sources, complete manuscript-reference reindex and independent visual review. No fresh Lean acceptance is claimed.",
}
(D / "validation.json").write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"after": actual, "arrows": 1600, "artifactHashes": len(artifacts),
                  "reviewHashes": len(receipt["reviewSha256"]), "protectedFiles": len(migration["protectedFiles"])}))
