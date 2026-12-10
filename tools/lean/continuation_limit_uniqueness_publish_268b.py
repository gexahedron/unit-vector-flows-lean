#!/usr/bin/env python3
"""Publish one reviewed readable continuation-uniqueness candidate on its isolated branch.

No Lean invocation, binary Git publication, main-branch update, or PR merge.
The original successful artifact is authenticated by the separate reviewed receiver.
The unchanged blueprint builder and a separate full-tree differential verifier
must both succeed before an expected-parent, non-force feature-branch push.
"""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-limit-uniqueness-20261209-268b"
CONTROLLER_BRANCH = "codex/publish-continuation-limit-uniqueness-268b"
ACTION = "continuation-maps--breaking-limit-uniqueness"
PROOF = "2cd931f3f5cf256e56f3fa093a56f978fc2cfd40"
ORIGINAL_CONTROLLER = "622ffe1a0541f0d5fb7c3465ed889aee8a64e176"
DOCS = "docs/validation/continuation-limit-uniqueness-268b/"
RECOVERY = DOCS + "recovery-20261209/"
TOOLS = RECOVERY + "publication-tools/"
OUTPUT = DOCS + "hosted-48425471339-recovered-readable-v1"
REVIEWER = RECOVERY + "independent-acceptance-new.json"
RECEIVER = "tools/lean/continuation_limit_uniqueness_recover_268b.py"
PUBLISHER = "tools/lean/continuation_limit_uniqueness_publish_268b.py"
HISTORY = "blueprint/atomic/history/continuation-limit-uniqueness-268b-before.json"
BLUEPRINT = {
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/manifest.json", "blueprint/evidence/complete-source-audit.json",
    "blueprint/README.md", "blueprint/index.html", "blueprint/dependency_graph.svg",
    HISTORY,
}


def require(value, message):
    if not value:
        raise RuntimeError(message)


def run(args, cwd, stdout=None):
    return subprocess.run(args, cwd=cwd, check=True, stdout=stdout)


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root)


def canonical(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical(value))


def api(route, target, root):
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("wb") as stream:
        run(["gh", "api", route], root, stdout=stream)


def remote_head(root):
    rows = git(root, "ls-remote", "--refs", "origin", "refs/heads/" + BRANCH).decode().splitlines()
    require(len(rows) == 1, "expected exactly one proof branch")
    value, ref = rows[0].split()
    require(ref == "refs/heads/" + BRANCH and len(value) == 40, "unexpected proof branch lookup")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", required=True, type=Path)
    args = parser.parse_args()
    root = Path.cwd().resolve()
    work = args.work_dir.resolve()
    require(not work.is_relative_to(root), "all temporary artifacts/baselines must be outside checkout")
    require(not work.exists() or not any(work.iterdir()), "fresh temporary work directory required")
    work.mkdir(parents=True, exist_ok=True)
    result_dir = work / "review"
    result_dir.mkdir()
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "wrong repository")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + CONTROLLER_BRANCH, "wrong controller branch")
    controller = git(root, "rev-parse", "HEAD").decode().strip()
    require(controller == os.environ.get("GITHUB_SHA"), "checkout is not the triggering controller")
    expected = git(root, "rev-parse", "HEAD^1").decode().strip()
    require(git(root, "rev-parse", "HEAD^{tree}") == git(root, "rev-parse", "HEAD^1^{tree}"),
            "controller tree must exactly equal its proof first parent")
    require(remote_head(root) == expected, "proof branch moved before publication started")
    require(not git(root, "ls-files", "--others", "-z", "--"), "unexpected initial untracked files")
    require(not git(root, "diff", "--name-only", "HEAD", "--"), "initial tracked changes")
    run(["git", "checkout", "--detach", expected], root)
    binding = {"schema": 1, "action": ACTION, "controller": controller,
               "publicationSourceCommit": expected, "testedSourceCommit": PROOF,
               "publicationSourceTree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
               "targetBranch": BRANCH, "updatesMain": False, "mergesPullRequest": False,
               "runId": os.environ.get("GITHUB_RUN_ID"), "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    write(result_dir / "binding.json", binding)
    for name in (RECEIVER, PUBLISHER, TOOLS + "prepare_publication.py", TOOLS + "verify_publication.py"):
        ast.parse((root / name).read_text(), filename=name)
    verifier = [sys.executable, TOOLS + "verify_publication.py"]
    before = work / "before"
    run(verifier + ["--capture-root", str(root), "--capture-commit", expected,
                    "--capture-out", str(before)], root)
    run(["git", "fetch", "--no-tags", "--filter=blob:none", "--depth=2", "origin",
         PROOF, ORIGINAL_CONTROLLER], root)
    original_zip = work / "original-16346061106.zip"
    provider_run = work / "provider-run.json"
    provider_artifacts = work / "provider-artifacts.json"
    provider_jobs = work / "provider-jobs.json"
    api("repos/" + REPOSITORY + "/actions/runs/48425471339", provider_run, root)
    api("repos/" + REPOSITORY + "/actions/runs/48425471339/artifacts?per_page=100", provider_artifacts, root)
    api("repos/" + REPOSITORY + "/actions/runs/48425471339/attempts/1/jobs?per_page=100", provider_jobs, root)
    api("repos/" + REPOSITORY + "/actions/artifacts/16346061106/zip", original_zip, root)
    run([sys.executable, RECEIVER, "--repo", str(root), "--artifact-zip", str(original_zip),
         "--provider-run", str(provider_run), "--provider-artifacts", str(provider_artifacts),
         "--provider-jobs", str(provider_jobs), "--independent-review", str(root / REVIEWER),
         "--target-commit", expected, "--output", str(root / OUTPUT)], root)
    mechanical_path = OUTPUT + "/mechanical-acceptance.json"
    mechanical = json.loads((root / mechanical_path).read_text())
    require(mechanical.get("result") == "accepted", "original artifact receiver did not accept")
    independent = json.loads((root / REVIEWER).read_text())
    require(independent["action"] == ACTION and independent["result"] == "accepted",
            "independent original-contract acceptance required")
    for name, digest in independent["sourceSha256"].items():
        require(sha(root / name) == digest, "accepted source differs: " + name)

    def reference(name):
        return {"path": name, "sha256": sha(root / name), "result": "accepted"}

    wrapper = {"action": ACTION, "result": "accepted", "testedSourceCommit": PROOF,
               "publicationSourceCommit": expected, "sourceSha256": independent["sourceSha256"],
               "acceptance": reference(REVIEWER), "verification": reference(mechanical_path),
               "strictGate": reference(OUTPUT + "/run/strict-results.json"),
               "audit": reference(OUTPUT + "/run/logs/JainFirst.Unconditional.ContinuationLimitUniqueness.Audit.log"),
               "contractReview": reference(REVIEWER),
               "integrationReview": reference(OUTPUT + "/input-equivalence-new.json")}
    wrapper["audit"]["standardAxioms"] = ["propext", "Classical.choice", "Quot.sound"]
    wrapper_path = work / "accepted-wrapper.json"
    write(wrapper_path, wrapper)
    write(root / (RECOVERY + "runtime/publication-acceptance-input.json"), wrapper)
    write(root / (RECOVERY + "runtime/publication-binding.json"), binding)
    overlay = work / "overlay"
    run([sys.executable, TOOLS + "prepare_publication.py", "--root", str(root),
         "--out", str(overlay), "--accepted-receipt", str(wrapper_path)], root)
    overlay_files = sorted(p for p in (overlay / "overlay").rglob("*") if p.is_file())
    require(len(overlay_files) == 6, "unexpected metadata overlay size")
    for path in overlay_files:
        name = path.relative_to(overlay / "overlay").as_posix()
        require(name in BLUEPRINT and name not in {"blueprint/index.html", "blueprint/dependency_graph.svg"},
                "unexpected metadata overlay path: " + name)
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
    run([sys.executable, "blueprint/build.py"], root)
    untracked = sorted(p.decode() for p in git(root, "ls-files", "--others", "-z", "--").split(b"\0") if p)
    require(HISTORY in untracked, "original action history was not materialized")
    additions = []
    for name in untracked:
        if name == HISTORY:
            continue
        path = root / name
        require(name.startswith(DOCS) and path.is_file() and not path.is_symlink(),
                "unexpected new publication path: " + name)
        text = path.read_bytes().decode("utf-8")
        require("\0" not in text, "nontext new publication file: " + name)
        additions.append({"path": name, "sha256": sha(path)})
    additions_path = work / "additions.json"
    write(additions_path, {"ownedPrefix": DOCS, "files": additions})
    diff_report = result_dir / "target-only-diff.json"
    run(verifier + ["--before", str(before), "--after", str(root),
                    "--accepted-receipt", str(wrapper_path),
                    "--additional-publication-manifest", str(additions_path),
                    "--report", str(diff_report)], root)
    report = json.loads(diff_report.read_text())
    require(report["result"] == "passed", "target-only differential verification did not pass")
    require(remote_head(root) == expected, "proof branch moved; preserve the candidate without pushing")
    allowed = BLUEPRINT | {entry["path"] for entry in additions}
    for name in sorted(allowed):
        run(["git", "add", "--force", "--", name], root)
    staged = {p.decode() for p in git(root, "diff", "--cached", "--name-only", "-z", "--").split(b"\0") if p}
    require(staged == allowed, "staged paths differ from the exact reviewed publication inventory")
    rows = []
    for entry in git(root, "ls-files", "--stage", "-z", "--", *sorted(staged)).split(b"\0"):
        if not entry:
            continue
        metadata, raw_name = entry.split(b"\t", 1)
        mode, blob, stage = metadata.decode().split()
        name = raw_name.decode()
        require(stage == "0" and mode == "100644", "unexpected publication stage or mode: " + name)
        rows.append({"path": name, "gitBlob": blob, "sha256": sha(root / name)})
    require(len(rows) == len(allowed), "incomplete staged publication inventory")
    with (result_dir / "publication.patch").open("wb") as stream:
        run(["git", "diff", "--cached", "--"], root, stdout=stream)
    run(["git", "-c", "user.name=github-actions[bot]",
         "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
         "commit", "-m", "Publish accepted continuation limit uniqueness as Conditional [skip ci]"], root)
    candidate = git(root, "rev-parse", "HEAD").decode().strip()
    require(git(root, "rev-parse", "HEAD^1").decode().strip() == expected,
            "publication commit does not have the exact expected parent")
    require(not git(root, "diff", "--name-only", "HEAD", "--"), "post-commit tracked changes")
    require(remote_head(root) == expected, "proof branch moved before non-force push")
    result = {**binding, "result": "candidate-verified-pending-independent-final-diff-review",
              "candidateCommit": candidate, "candidateTree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
              "changedPaths": rows, "targetStatus": "conditional",
              "diffReportSha256": sha(diff_report), "readableManifestSha256": sha(root / OUTPUT / "manifest.json"),
              "originalArtifactId": 16346061106,
              "originalArtifactSha256": "555ef2b34d8ddc8343a575c3865795efed30371cf4ad8c10bf80b9dacb8eab66",
              "newLeanCompilation": False, "binaryGitPublication": False}
    write(result_dir / "candidate.json", result)
    run(["git", "push", "--porcelain", "origin", "HEAD:refs/heads/" + BRANCH], root)
    require(remote_head(root) == candidate, "pushed proof branch does not match candidate")
    print("PUBLICATION_CANDIDATE " + json.dumps(result, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
