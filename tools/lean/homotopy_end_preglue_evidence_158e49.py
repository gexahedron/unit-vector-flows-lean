#!/usr/bin/env python3
"""Bind and package the scoped homotopy end-preglue checks; never accept mathematics."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/homotopy-end-breaking-preglue-20261210-158e49"
BASE = "d855dd8be64e623de20c7cb925f95946f21bb452"
PROOF_REFERENCE = "90e364f43d938edcbd035589af703c1e8cdfa237"
SOURCE_SHA256 = {
    "Generic": "3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488",
    "Main": "4ec011e6be44a8e67c1cdcd329fe98f2b464e768d60627fe80bfea063b15e786",
    "Audit": "08aa196b4773ca8446a79ef8f7597dfd25e0c5d4470835e62192039425d44909",
}
ACTION = "continuation-homotopies--end-breaking-preglue"
PREFIX = "JainFirst.Unconditional.HomotopyEndBreakingPreglue."
MANIFEST = "ci/lean/contributions/homotopy-end-breaking-preglue-20261210-158e49.json"
CONTROLLER = "tools/lean/homotopy_end_preglue_evidence_158e49.py"
WORKFLOW = ".github/workflows/homotopy-end-preglue-check-158e49.yml"
BOOTSTRAP = "tools/lean/continuation_class_constancy_577a_bootstrap.py"
PINNED = {
    "tools/lean/ci.py": "e54aab6a61d786c96d0ea94301f92240e4296ae5",
    "tools/lean/lean_gate.py": "6ca3bf0ddf9629f721a4c1c494534d33da641d4b",
    BOOTSTRAP: "492d86785840247bb4f86c2d68754046f03de27d",
}
ROOTS = [PREFIX + "Generic", PREFIX + "Main"]
AUDITS = [PREFIX + "Audit"]
EXPECTED = {"action": ACTION, "roots": ROOTS, "audits": AUDITS}
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
OUT = Path(".homotopy-end-preglue-evidence-158e49")
STATE = Path(".lean-ci")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def guard():
    head = git("rev-parse", "HEAD")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
            and os.environ.get("GITHUB_SHA") == head, "Wrong exact hosted source context")
    subprocess.run(["git", "merge-base", "--is-ancestor", PROOF_REFERENCE, head], check=True)
    for suffix, digest in SOURCE_SHA256.items():
        path = (PREFIX + suffix).replace(".", "/") + ".lean"
        require(sha(path) == digest and git("hash-object", path)
                == git("rev-parse", PROOF_REFERENCE + ":" + path),
                "Pinned proof-source file changed: " + path)
    for path, digest in PINNED.items():
        require(git("hash-object", path) == digest, "Changed common controller: " + path)
    require(json.loads(Path(MANIFEST).read_text()) == EXPECTED, "Original contribution changed")
    for path in [MANIFEST, CONTROLLER, WORKFLOW, *PINNED,
                 *(m.replace(".", "/") + ".lean" for m in ROOTS + AUDITS)]:
        require(git("hash-object", path) == git("rev-parse", "HEAD:" + path),
                "Worktree differs from actual source commit: " + path)
    return head


def scope():
    head = guard()
    ci = load("homotopy_common_ci", "tools/lean/ci.py")
    bootstrap = load("homotopy_original_bootstrap", BOOTSTRAP)
    identity = ci.identity(Path.cwd())
    bootstrap.validate_identity(identity)
    plan = ci.plan(Path.cwd(), base=BASE, contribution=Path(MANIFEST))
    require(plan["source_commit"] == head and not plan["whole_project"]
            and plan["roots"] == sorted(ROOTS + AUDITS)
            and plan["audits"] == AUDITS and plan["action"] == ACTION,
            "The original three-root contribution scope changed")
    write(STATE / "homotopy-original-plan.json", plan)
    write(OUT / "scope.json", {
        "source_commit": head, "proof_reference_commit": PROOF_REFERENCE,
        "plan": plan, "identity": identity,
        "controlled_files": {p: {"git_blob": git("hash-object", p), "sha256": sha(p)}
                             for p in [MANIFEST, CONTROLLER, WORKFLOW, *PINNED]},
        "acceptance": "scope binding only; no compiler or mathematical acceptance"})
    print(json.dumps({"source_commit": head, "roots": plan["roots"], "scope": "bound"}))


def pack():
    head = guard()
    OUT.mkdir(parents=True, exist_ok=True)
    packet = OUT / "packet"
    require(not packet.exists(), "Refusing to overwrite an existing evidence packet")
    packet.mkdir()
    inventory = {}
    total = 0

    def copy(source, destination):
        nonlocal total
        source = Path(source)
        if not source.exists():
            return
        require(source.is_file() and not source.is_symlink(), "Nonregular evidence file")
        total += source.stat().st_size
        require(total <= 512 * 1024**2, "Scoped evidence exceeds its 512 MiB bound")
        target = packet / destination
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        inventory[str(destination)] = {"bytes": target.stat().st_size, "sha256": sha(target)}

    source_paths = [MANIFEST, CONTROLLER, WORKFLOW, *PINNED,
                    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
                    *(m.replace(".", "/") + ".lean" for m in ROOTS + AUDITS)]
    for path in dict.fromkeys(source_paths):
        copy(path, Path("source") / path)
    copy(OUT / "scope.json", Path("scope.json"))
    copy(STATE / "homotopy-original-plan.json", Path("original-plan.json"))
    copy(STATE / "runner-resources.json", Path("runner-resources.json"))
    copy(STATE / "pre-restore-resources.json", Path("pre-restore-resources.json"))
    selected = []
    for run in sorted((STATE / "runs").glob("*")):
        p = run / "plan.json"
        if not p.is_file():
            continue
        plan = json.loads(p.read_text())
        if plan.get("source_commit") != head:
            continue
        require(set(plan["roots"]) <= set(ROOTS + AUDITS), "Unexpected owned run scope")
        selected.append(run.name)
        for name in ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json"):
            copy(run / name, Path("runs") / run.name / name)
        for log in sorted((run / "logs").glob("*.log")):
            copy(log, Path("runs") / run.name / "logs" / log.name)
        for module in ROOTS + AUDITS:
            stem = Path("strict") / module.replace(".", "/")
            for suffix in PARTS:
                name = Path(str(stem) + suffix)
                copy(run / name, Path("runs") / run.name / name)
    provenance = STATE / "portable-bootstrap-577a"
    if (provenance / "receipt.json").is_file():
        ci = load("homotopy_pack_ci", "tools/lean/ci.py")
        bootstrap = load("homotopy_pack_bootstrap", BOOTSTRAP)
        bootstrap.read_saved_provenance(provenance, ci.identity(Path.cwd()), head)
    for file in sorted(provenance.glob("*")):
        if file.is_file():
            copy(file, Path("bootstrap") / file.name)
    source_inventory = {}
    for raw in subprocess.check_output(
            ["git", "ls-files", "-z", "--", "JainFirst", "JainFirst.lean"]).split(b"\0"):
        if raw and raw.endswith(b".lean"):
            path = Path(os.fsdecode(raw))
            source_inventory[path.as_posix()] = sha(path)
    write(packet / "project-source-inventory.json", source_inventory)
    inventory["project-source-inventory.json"] = {
        "bytes": (packet / "project-source-inventory.json").stat().st_size,
        "sha256": sha(packet / "project-source-inventory.json")}
    record = {
        "schema": "homotopy-end-preglue-scoped-evidence-158e49/v1",
        "source_commit": head, "proof_reference_commit": PROOF_REFERENCE,
        "action": ACTION, "expected_contribution": EXPECTED,
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "run_directories": selected,
        "workflow": WORKFLOW, "created_unix": time.time(),
        "files": inventory, "scoped_cache_key": os.environ.get("SCOPED_CACHE_KEY", ""),
        "inherited_dependency_bodies_included": False,
        "acceptance": "compiler diagnostics only; exact types, originating declarations, recursive axioms, original contract and artifact require independent review",
    }
    write(OUT / "manifest.json", record)
    with tarfile.open(OUT / "evidence.tar.gz", "w:gz") as archive:
        for path in sorted(packet.rglob("*")):
            if path.is_file():
                archive.add(path, arcname=path.relative_to(packet).as_posix(), recursive=False)
    (OUT / "evidence.sha256").write_text(sha(OUT / "evidence.tar.gz") + "  evidence.tar.gz\n")
    print(json.dumps({"source_commit": head, "runs": selected, "files": len(inventory),
                      "archive_sha256": sha(OUT / "evidence.tar.gz"), "acceptance": "none"}))


if __name__ == "__main__":
    require(len(sys.argv) == 2 and sys.argv[1] in ("scope", "pack"), "Use scope or pack")
    {"scope": scope, "pack": pack}[sys.argv[1]]()
