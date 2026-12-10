#!/usr/bin/env python3
"""Check the exact reviewed reduction and publish only to its feature branch."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from collections import Counter

ROOT = Path(__file__).resolve().parents[3]
DIR = ROOT / "blueprint/evidence/proof-reduction-963e"
BRANCH = "codex/proof-reduction-recovery-963e"
BASE = "ddf9be6c554ab60181fd0a97709930fd7aa34159"
HISTORY = "blueprint/atomic/history/proof-reduction-963e-main-before.json"
REPORT = "blueprint/evidence/proof-reduction-963e/main-migration.json"
RECEIPT = "blueprint/evidence/proof-reduction-963e/main-hosted-validation.json"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def run(argv):
    result = subprocess.run(argv, cwd=ROOT, text=True, capture_output=True)
    if result.stdout:
        print(result.stdout, end="")
    if result.returncode:
        print(result.stderr, file=sys.stderr, end="")
        raise RuntimeError(f"Command failed with exit {result.returncode}: {argv}")
    return result.stdout.strip()

def git_bytes(path):
    return subprocess.check_output(["git", "show", f"{BASE}:{path}"], cwd=ROOT)

assert os.environ.get("GITHUB_REPOSITORY") == "gexahedron/unit-vector-flows-lean"
assert os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
event_sha = os.environ["GITHUB_SHA"]
assert run(["git", "rev-parse", "HEAD"]) == event_sha
assert not run(["git", "status", "--porcelain"]), "Dirty event checkout"
run(["git", "fetch", "--no-tags", "--depth=1", "origin", BASE])
protected = [
    "blueprint/build.py", "blueprint/template.html", "blueprint/organized_layout.py",
    "blueprint/archive_template.html", "tools/lean/ci.py", "tools/lean/lean_gate.py",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
]
protected_hashes = {}
for path in protected:
    original = git_bytes(path)
    assert (ROOT / path).read_bytes() == original, f"Protected file changed: {path}"
    protected_hashes[path] = sha(original)

bindings = json.loads((DIR / "source-bindings.json").read_text())
source_receipts = []
for check in bindings["sourceChecks"]:
    path = check["path"]
    raw = (ROOT / path).read_bytes()
    assert raw == git_bytes(path), f"Reviewed source drift: {path}"
    actual = sha(raw)
    if check.get("expectedSha256"):
        assert actual == check["expectedSha256"], f"Prior accepted hash differs: {path}"
    assert check["declaration"] in raw.decode().splitlines()[check["line"]-1], path
    source_receipts.append({**check, "actualSha256": actual, "baseBytesUnchanged": True})
acceptance = json.loads((ROOT / bindings["rawAcceptance"]).read_text())
for module in bindings["rawRequired"]:
    raw = (ROOT / (module.replace(".", "/") + ".lean")).read_bytes()
    accepted = acceptance["roots"][module]
    assert accepted["all_four_equal"]
    assert sha(raw) == accepted["actual_ci_merge_sha256"], module

spec = json.loads((DIR / "integration-spec.json").read_text())
report_file = ROOT / REPORT
if report_file.exists():
    previous = json.loads(report_file.read_text())
    assert previous["specSha256"] == sha((DIR / "integration-spec.json").read_bytes())
    assert previous["patchSha256"] == sha((DIR / "migration-patches.json").read_bytes())
    assert (ROOT / HISTORY).is_file()
else:
    run([
        sys.executable, str(DIR / "migrate.py"), "--repo", str(ROOT),
        "--spec", str(DIR / "integration-spec.json"),
        "--patches", str(DIR / "migration-patches.json"), "--write",
        "--history", HISTORY, "--report", REPORT,
        "--audit-key", "rawLocalDirectReduction963eMain",
        "--layout-note", "User-authorized proof simplification: preserve every surviving node position and size, all panel frames, and the original validators.",
    ])
report = json.loads(report_file.read_text())
assert report["beforeCounts"] == spec["baselineCounts"]
assert report["afterCounts"] == spec["reviewedTargetCounts"]
assert report["allSurvivingNodePositionsAndSizesUnchanged"]
assert report["panelAreaFramesAndViewportUnchanged"]
assert not report["promoted"]
assert report["conditionalHypothesisTextsUnchanged"]
paper_refs = json.loads((ROOT / "blueprint/math-references.json").read_text())
paper_tex = ROOT / paper_refs["sources"]["manuscript"]["tex"]
if sha(paper_tex.read_bytes()) != paper_refs["sources"]["manuscript"]["texSha256"]:
    run([sys.executable, str(DIR / "build_paper.py")])
builder_output = run([sys.executable, "blueprint/build.py"])
graph = json.loads((ROOT / "blueprint/milestones.json").read_text())
counts = {"nodes": len(graph["nodes"]), **dict(Counter(n["status"] for n in graph["nodes"]))}
assert counts == spec["reviewedTargetCounts"]
assert sum(len(n["needs"]) for n in graph["nodes"]) == 1740
peer = "continuation-analysis--parameter-universal-onto"
before_graph = json.loads(git_bytes("blueprint/milestones.json"))
before_peer = next(n for n in before_graph["nodes"] if n["id"] == peer)
after_peer = next(n for n in graph["nodes"] if n["id"] == peer)
assert before_peer == after_peer, "Peer universal-surjectivity record changed"
before_audit = json.loads(git_bytes("blueprint/evidence/complete-source-audit.json"))
after_audit = json.loads((ROOT / "blueprint/evidence/complete-source-audit.json").read_text())
assert before_audit["activeContracts"][peer] == after_audit["activeContracts"][peer]
assert all(after_audit["sourceSha256"].get(p) == h for p,h in before_audit["sourceSha256"].items())
assert after_audit["activeEdgeCount"] == 1740
assert after_audit["statusCounts"] == {"proved":604, "open":82, "conditional":11}
assert not run(["git", "diff", "--name-only", BASE, "--", "JainFirst", "lakefile.toml", "lake-manifest.json", "lean-toolchain"])
for path, changes in json.loads((DIR / "integration-plan-patches.json").read_text()).items():
    expected = git_bytes(path).decode()
    for change in changes:
        assert expected.count(change["before"]) == 1, (path, "ambiguous plan patch")
        expected = expected.replace(change["before"], change["after"])
    assert (ROOT / path).read_text() == expected, (path, "unreviewed plan change")

for path, digest in protected_hashes.items():
    assert sha((ROOT / path).read_bytes()) == digest, path
receipt = {
    "schema": 1, "date": "2026-12-10", "baseline": BASE,
    "eventCommit": event_sha, "runId": os.environ["GITHUB_RUN_ID"],
    "runAttempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "builderExitCode": 0, "builderOutput": builder_output,
    "beforeCounts": spec["baselineCounts"], "afterCounts": counts,
    "openReduction": spec["baselineCounts"]["open"] - counts["open"],
    "conditionalReduction": spec["baselineCounts"]["conditional"] - counts["conditional"],
    "newOpenActions": [], "statusPromotions": [], "sourceBindings": source_receipts,
    "rawHistoricalRun": acceptance["run_id"], "protectedFiles": protected_hashes,
    "migrationReportSha256": sha(report_file.read_bytes()),
    "scope": "Current-main integration: preserve the entire peer Conditional record, sources and geometry; apply the same reviewed 13 Open/2 Conditional retirements, rebuild manuscript and original validator. No new Lean build or native theorem acceptance.",
    "peerUniversalRecordPreserved": True, "peerSourcesPreserved": True,
    "independentOriginalBaseline": "74df9e63a064544001f77276fa7ed9d31d4d10c4",
}
(ROOT / RECEIPT).write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
allowed = {
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
    "blueprint/evidence/complete-source-audit.json", "blueprint/math-references.json",
    "blueprint/layout_areas.json", "blueprint/frozen.json",
    "blueprint/frozen_layout.json", "blueprint/frozen.lock.json",
    "blueprint/index.html", "blueprint/dependency_graph.svg",
    "blueprint/archived.html", "blueprint/bundled.html", HISTORY, REPORT, RECEIPT,
}
allowed.add("paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf")
allowed.update("blueprint/evidence/proof-reduction-963e/paper/" + name for name in
    ["build-provenance.json", "reference-reindex-review.json", "extracted-pages.json",
     "final-build.txt", "compiled-labels.json"] + [f"preview-{i:02}.png" for i in range(1,7)])
changed = set(run(["git", "diff", "--name-only"]).splitlines())
untracked = set(run(["git", "ls-files", "--others", "--exclude-standard"]).splitlines())
assert (changed | untracked) <= allowed, f"Unexpected paths: {(changed | untracked) - allowed}"
assert not run(["git", "diff", "--cached", "--name-only"])
paths = sorted(changed | untracked)
assert paths
run(["git", "add", "--", *paths])
assert set(run(["git", "diff", "--cached", "--name-only"]).splitlines()) == set(paths)
remote = run(["git", "ls-remote", "--heads", "origin", "refs/heads/" + BRANCH]).split()[0]
assert remote == event_sha, "Feature branch moved; preserve artifact without overwriting"
run(["git", "config", "user.name", "github-actions[bot]"])
run(["git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"])
run(["git", "commit", "-m", "Render verified proof reduction and manuscript with checked references"])
run(["git", "push", "origin", "HEAD:refs/heads/" + BRANCH])
print(json.dumps({"publishedFeatureCommit": run(["git", "rev-parse", "HEAD"]), "counts": counts}))
