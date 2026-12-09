#!/usr/bin/env python3
"""Bound five exact revised sources and preserve honest, bounded hosted diagnostics.

Only unchanged ci.py builds or restores compiler artifacts. This helper snapshots
source, validates the focused plan and packages actual records, including failures
before a focused build exists. No dependency payloads or synthetic receipts enter
the packet. Success remains a five-owner diagnostic, never full action acceptance.
"""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import time

ACTION = "continuation-maps--breaking-phase-slice"
BASE = "c8ca2835ff312207b3fa1c49fc71cdcda916689e"
PROOF = "5336250ded286a375a9cabe30af952e0053f573a"
BRANCH = "refs/heads/codex/continuation-phase-analytic-validation-0b33"
PREFIX = "JainFirst.Unconditional.ContinuationPhysicalPhase."
CONTRIBUTION = "ci/lean/diagnostics/continuation-physical-phase-analytic-0b33.json"
FULL_CONTRIBUTION = "ci/lean/contributions/continuation-physical-phase-20261209-0b33.json"
NATIVE_CONTRIBUTION = "ci/lean/diagnostics/continuation-physical-phase-native-core-0b33.json"
BOOTSTRAP = "tools/lean/continuation_native_core_evidence_0b33.py"
WORKFLOW = ".github/workflows/continuation-analytic-check-0b33.yml"
HELPER = "tools/lean/continuation_analytic_evidence_0b33.py"
AUDIT = PREFIX + "AnalyticAudit"
AUDIT_PATH = AUDIT.replace(".", "/") + ".lean"
NEW_FILES = (AUDIT_PATH, CONTRIBUTION, HELPER, WORKFLOW)
STATE = ".phase-analytic-state-0b33"
DESTINATION = ".phase-analytic-evidence-0b33"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
LIMIT = 192 * 1024**2
PROOF_HASHES = {
    "ComponentTest": "44c4f8c1049009d36251c0111e857a27bc68a9d23f8af98529ba77b3bfefdb11",
    "DualContinuity": "62bc357b43d7e26e23769d31f4204fbb33c413f759a040a3d866e0dd1bc8abed",
    "LinearSlice": "7815e8e198563cc8374c10ba1c75e21fb6f1597b3ab0fffc0d0315adf4da49e9",
    "PhysicalPullback": "c2c2305e29e4d64aa8ec8b6325288f5fcca56b4f78d5bb458e4eff3d95fd3120",
    "ReferenceComponentTest": "c01c1c9b9229e3485b3f6964a64b50847f46be947ffd47c3c64378ab53074015",
}
OWNERS = tuple(PREFIX + name for name in PROOF_HASHES)
PINNED = {
    **{(PREFIX + name).replace(".", "/") + ".lean": sha for name, sha in PROOF_HASHES.items()},
    AUDIT_PATH: "aca92c6ab38f81fb01c6c6a1e4382ab17ef87ba7797825bf11572c3f18560602",
    CONTRIBUTION: "c76f08b6d65a59cbf551884e5085ebcbd8f73291753ea69100c65d421cec7ada",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    BOOTSTRAP: "9a36d1293f1009e52670a493b6780464acbb536131bda46855a65192c553c868",
    NATIVE_CONTRIBUTION: "544a26774e5e86c802ea9984c4eff7fc250ad84d15558c54bcdffb44ae545ef3",
    "JainFirst/Unconditional/ContinuationPhysicalPhase/Audit.lean":
        "a4bdfe1eb58f55be1a3b98520439fe64d8f67dd63deb2fe642c7b713129da46c",
}
PRODUCER_KEYS = ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
                 "GITHUB_REF", "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_text())


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo, text=True).strip()


def common(repo):
    spec = importlib.util.spec_from_file_location("analytic_common_ci", repo / "tools/lean/ci.py")
    ci = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ci)
    return ci


def binding(repo):
    head = git(repo, "rev-parse", "HEAD")
    require(head == os.environ.get("GITHUB_SHA"), "Checkout differs from event source")
    require(os.environ.get("GITHUB_REPOSITORY") == "gexahedron/unit-vector-flows-lean"
            and os.environ.get("GITHUB_REF") == BRANCH, "Unexpected diagnostic repository or branch")
    actual = sorted(git(repo, "diff", "--no-renames", "--name-status", BASE, "HEAD").splitlines())
    require(actual == sorted("A\t" + name for name in NEW_FILES),
            "Diagnostic branch must only add the four reviewed files to its exact base")
    require(not git(repo, "diff", "HEAD", "--name-only"), "Tracked checkout has changed")
    for name, sha in PINNED.items():
        require((repo / name).is_file() and not (repo / name).is_symlink()
                and digest(repo / name) == sha, "Pinned source or infrastructure differs: " + name)
    return head


def initialize(repo):
    """Keep source and provenance even when validation or later setup fails."""
    stage = repo / STATE
    require(not (stage / "initial.json").exists(), "Initialization already exists")
    paths = sorted(set(PINNED) | {FULL_CONTRIBUTION, HELPER, WORKFLOW})
    files = {}
    for name in paths:
        source = repo / name
        if source.is_file() and not source.is_symlink():
            target = stage / "source" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            files[name] = {"sha256": digest(target), "bytes": target.stat().st_size}
    error = None
    try:
        head = binding(repo)
    except (ValueError, OSError, subprocess.SubprocessError) as failure:
        head, error = git(repo, "rev-parse", "HEAD"), str(failure)
    write(stage / "initial.json", {
        "source_commit": head, "implementation_source_commit": PROOF,
        "base_commit": BASE, "producer": {key: os.environ.get(key) for key in PRODUCER_KEYS},
        "started_unix": time.time(), "binding_error": error, "files": files,
        "full_action_acceptance": False,
    })
    require(error is None, "Initial source binding failed: " + str(error))
    print("Exact five proof sources and unchanged common infrastructure bound", flush=True)


def scope(repo):
    initial = read(repo / STATE / "initial.json")
    require(initial["binding_error"] is None and binding(repo) == initial["source_commit"],
            "Initial diagnostic source binding differs")
    ci = common(repo)
    spec, plan = read(repo / CONTRIBUTION), read(repo / ".lean-ci/plan.json")
    require(spec["action"] == ACTION and spec["roots"] == list(OWNERS)
            and spec["audits"] == [AUDIT] and spec["full_action_acceptance"] is False,
            "Focused manifest scope differs")
    require(plan["action"] == ACTION and plan["roots"] == sorted([*OWNERS, AUDIT])
            and plan["audits"] == [AUDIT] and plan["source_commit"] == initial["source_commit"]
            and plan["base"] is None and plan["comparison_base"] is None
            and plan["changed_paths"] == [] and plan["whole_project"] is False,
            "Plan must name exactly five owners and their genuine exhaustive audit")
    ci.check_sources(repo, plan)
    write(repo / STATE / "focused-plan.json", plan)
    write(repo / STATE / "identity.json", ci.identity(repo))
    print(json.dumps({"roots": plan["roots"], "audits": plan["audits"],
                      "full_action_acceptance": False}), flush=True)


def pack(repo):
    """Never require latest.json or the active (possibly bootstrap) plan."""
    stage, state = repo / STATE, repo / ".lean-ci"
    initial = read(stage / "initial.json")
    files, errors = {}, []

    def collect(parent, prefix, allowed=None):
        if not parent.exists():
            return
        for path in sorted(parent.rglob("*")):
            require(not path.is_symlink(), "Evidence contains a symlink: " + str(path))
            if path.is_file():
                relative = path.relative_to(parent).as_posix()
                if allowed is None or allowed(relative):
                    files[prefix + relative] = path

    collect(stage, "staging/")
    collect(state / "phase-main-cache-provenance", "cache-provenance/")
    for name in ("plan.json", "latest.json"):
        if (state / name).is_file():
            files["active-state/" + name] = state / name
    try:
        require(initial["binding_error"] is None and binding(repo) == initial["source_commit"],
                "Initial or final source binding failed")
        for name, entry in initial["files"].items():
            require(digest(repo / name) == entry["sha256"], "Source changed after initialization: " + name)
    except (ValueError, OSError, subprocess.SubprocessError) as failure:
        errors.append(str(failure))
    focused_path = stage / "focused-plan.json"
    plan = read(focused_path) if focused_path.exists() else None
    identity_path = stage / "identity.json"
    identity = read(identity_path) if identity_path.exists() else None
    summary, results, inherited, selected = None, None, None, None
    # A restored checkpoint can contain an old latest/run. Only a genuinely new
    # run bound to this exact focused event plan is eligible for compiler evidence.
    candidates = []
    if plan is not None and (state / "runs").exists():
        for run in sorted((state / "runs").iterdir()):
            if run.is_dir() and not run.is_symlink() and (run / "summary.json").is_file():
                candidate = read(run / "summary.json")
                if candidate.get("plan") == plan:
                    candidates.append((run, candidate))
    require(len(candidates) <= 1, "Ambiguous focused common build runs")
    if candidates:
        selected, summary = candidates[0]
        allowed = {m.replace(".", "/") + suffix for m in plan["roots"] for suffix in SUFFIXES}
        collect(selected, "run/", lambda name: not name.startswith("strict/") or name[7:] in allowed)
        results = read(selected / "strict-results.json") if (selected / "strict-results.json").exists() else None
        inherited = read(selected / "strict-inherited.json") if (selected / "strict-inherited.json").exists() else None
        try:
            require(summary["identity"] == identity == common(repo).identity(repo),
                    "Compiler/configuration identity changed")
        except (ValueError, OSError, subprocess.SubprocessError) as failure:
            errors.append(str(failure))
    complete = False
    if summary and summary["status"] == "strict-roots-passed-review-required":
        try:
            require(not errors and results is not None and inherited is not None,
                    "Complete fresh result requires source, identity and inherited records")
            records = results["records"]
            require(len(records) == len(plan["roots"])
                    and {r["module"] for r in records} == set(plan["roots"])
                    and results["audits"] == plan["audits"]
                    and inherited["owned_roots"] == plan["roots"]
                    and inherited["inputs_stable"] is True, "Incomplete stable fresh-root receipt set")
            for record in records:
                module = record["module"]
                require(record["status"] == "passed" and record["exit_code"] == 0
                        and record["inputs_stable"] is True
                        and record["source_sha256"] == plan["source_sha256"][module]
                        and record["compiler_sha256"] == identity["compiler_sha256"],
                        "Fresh receipt differs: " + module)
                expected = {"strict/" + module.replace(".", "/") + suffix for suffix in SUFFIXES}
                require(set(record["outputs_sha256"]) == expected, "Fresh output inventory differs: " + module)
                for name, sha in record["outputs_sha256"].items():
                    require(digest(selected / name) == sha, "Fresh output differs: " + name)
                require(digest(selected / "logs" / (module + ".log")) == record["log_sha256"],
                        "Fresh log differs: " + module)
            complete = True
        except (ValueError, OSError, KeyError) as failure:
            errors.append(str(failure))
    require(sum(path.stat().st_size for path in files.values()) < LIMIT,
            "Bounded diagnostic packet exceeds 192 MiB; dependency payloads are forbidden")
    inventory = {name: {"sha256": digest(path), "bytes": path.stat().st_size} for name, path in files.items()}
    manifest = {
        "schema": "continuation-analytic-five-owner-diagnostics-0b33/v1", "action": ACTION,
        "source_commit": initial["source_commit"], "implementation_source_commit": PROOF,
        "producer": initial["producer"], "identity": identity,
        "owned_implementation_roots": list(OWNERS), "audit_roots": [AUDIT],
        "diagnostic_only": True, "full_action_acceptance": False,
        "complete_fresh_receipts": complete, "validation_errors": errors,
        "build_status": summary["status"] if summary else "no-focused-common-build-record",
        "restored_actions_cache_key": os.environ.get("RESTORED_ACTIONS_CACHE_KEY"),
        "workflow_step_outcomes": {key: os.environ.get(key) for key in (
            "INITIALIZE_OUTCOME", "PLAN_OUTCOME", "BOOTSTRAP_OUTCOME", "PACKAGES_OUTCOME", "BUILD_OUTCOME")},
        "dependency_payloads": "omitted; actual common input/output records and provenance retained",
        "acceptance": "five-owner-diagnostics-only-full-primary-and-integration-audits-and-independent-review-remain-required",
        "files": inventory,
    }
    destination = repo / DESTINATION
    destination.mkdir(exist_ok=False)
    write(destination / "manifest.json", manifest)
    archive = destination / "evidence.tar.gz"
    with tarfile.open(archive, "w:gz", compresslevel=1) as tar:
        tar.add(destination / "manifest.json", arcname="manifest.json", recursive=False)
        for name, path in files.items():
            tar.add(path, arcname=name, recursive=False)
            require(digest(path) == inventory[name]["sha256"], "Evidence changed during packing")
    require(archive.stat().st_size < LIMIT, "Compressed diagnostic packet exceeds 192 MiB")
    (destination / "evidence.sha256").write_text(digest(archive) + "  evidence.tar.gz\n")
    print(json.dumps({"source_commit": initial["source_commit"], "complete_fresh_receipts": complete,
                      "build_status": manifest["build_status"], "validation_errors": errors,
                      "bytes": archive.stat().st_size, "sha256": digest(archive)}, sort_keys=True))
    require(not errors, "Diagnostic packet preserved, but its final validation failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("init", "scope", "pack"))
    args = parser.parse_args()
    {"init": initialize, "scope": scope, "pack": pack}[args.mode](Path.cwd().resolve())


if __name__ == "__main__":
    main()
