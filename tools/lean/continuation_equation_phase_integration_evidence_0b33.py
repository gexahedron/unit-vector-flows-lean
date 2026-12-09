#!/usr/bin/env python3
"""Bind and package the exact equation/physical-phase integration validation.

This helper neither compiles Lean nor admits dependency artifacts. Unchanged
ci.py and lean_gate.py own cache validation, fresh root elaboration, warning
policy, hashes and receipts. Compiler success still requires independent
original-contract, exhaustive-audit transcript and evidence review.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import shutil
import tempfile

ACTION = "continuation-maps--breaking-phase-slice"
MAIN_SOURCE = "b7e3f4be580b0e0d5ffbffddb8a4495224da2ecd"
INTEGRATION_SOURCE = "7605470b253680294211f5c0a6f089bdda6892d4"
PRIOR_INTEGRATION_SOURCE = "eac6407bcc72539ba756e1b732ae1a17e6879c45"
DEPENDENCY_SOURCE = "ce64be11f681e2d7f4a14d503af8c8fc723df174"
PHASE_SOURCE = "a5b41c1e0e67c260476d4088a12767f41a4803ff"
ADAPTER_SOURCE = "80839eab1389bf5a8f7808a454640e2c004f7d09"
BRANCH = "codex/continuation-phase-equation-integration-0b33"
PHASE_DIRECTORY = "JainFirst/Unconditional/ContinuationPhysicalPhase/"
DEPENDENCY_DIRECTORY = "JainFirst/Unconditional/ContinuationEquationContinuity/"
PROVENANCE_DIRECTORY = "blueprint/evidence/continuation-physical-phase-20261209-0b33/integration-main-b7e3f4be-boundary"
CONTRIBUTION = PROVENANCE_DIRECTORY + "/contribution.json"
INVENTORY = PROVENANCE_DIRECTORY + "/inventory.json"
CI_CONTRIBUTION = "ci/lean/contributions/continuation-equation-phase-integration-0b33.json"
AUDIT_MODULE = "JainFirst.Unconditional.ContinuationPhysicalPhase.EquationIntegrationAudit"
OWNERS = (
    "JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.CompactContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.CompactReference",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.CompactTube",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.MovingReference",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.MovingTube",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.NativePhaseContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.Ray",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.Readout",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes",
)
WORKFLOW = ".github/workflows/continuation-equation-phase-integration-check-0b33.yml"
HELPER = "tools/lean/continuation_equation_phase_integration_evidence_0b33.py"
ORIGINAL_AUDITS = (PHASE_DIRECTORY + "Audit.lean",
                   PHASE_DIRECTORY + "NativeCoreAudit.lean")
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
LIMIT = 192 * 1024**2
REQUIRED_PUBLIC_HEADS = 264
REQUIRED_CONTRACTS = 57
KIND_COUNTS = {"definition": 57, "theorem": 187, "inductive": 10, "constructor": 10}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_text())


def git_bytes(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


def pinned_bytes(repo, path):
    return git_bytes(repo, "show", INTEGRATION_SOURCE + ":" + path)


def allowed_change(path):
    return (path.startswith(PHASE_DIRECTORY)
            or path.startswith("blueprint/evidence/continuation-physical-phase-20261209-0b33/")
            or path.startswith("docs/validation/continuation-phase-slice-20261209-0b33/")
            or path in (WORKFLOW, HELPER, CI_CONTRIBUTION))


def composition_preserves_main(repo, inventory):
    """Check the additive main-based composition, not the old isolated tree."""
    changes = git_bytes(repo, "diff", "--no-renames", "--name-status", "-z",
                        MAIN_SOURCE, INTEGRATION_SOURCE, "--").decode().split("\0")
    require(changes[-1] == "", "Invalid NUL-terminated source-tree diff")
    changes.pop()
    require(len(changes) % 2 == 0, "Invalid source-tree diff records")
    prefixes = (DEPENDENCY_DIRECTORY, PHASE_DIRECTORY,
                "blueprint/evidence/continuation-physical-phase-20261209-0b33/",
                "blueprint/evidence/continuation-physical-phase-0b33/")
    additions = []
    for status, path in zip(changes[::2], changes[1::2]):
        require(status == "A" and path.startswith(prefixes),
                "Composition changes an existing main file or adds an unowned path: " + path)
        additions.append(path)
    dependency_path = DEPENDENCY_DIRECTORY.rstrip("/")
    require(git_bytes(repo, "ls-tree", "-r", "-z", DEPENDENCY_SOURCE, "--", dependency_path)
            == git_bytes(repo, "ls-tree", "-r", "-z", INTEGRATION_SOURCE, "--", dependency_path),
            "Composition does not preserve the exact predecessor namespace")
    phase_files = git_bytes(repo, "ls-tree", "-r", "--name-only", PHASE_SOURCE,
                            "--", PHASE_DIRECTORY.rstrip("/")).decode().splitlines()
    require(phase_files == [row["path"] for row in inventory["preserved_phase_files"]],
            "Primary phase source inventory is not exact")
    for path in phase_files:
        require(git_bytes(repo, "show", PHASE_SOURCE + ":" + path)
                == git_bytes(repo, "show", INTEGRATION_SOURCE + ":" + path),
                "Composition differs from its pinned primary phase source: " + path)
    return additions


def scope(repo):
    head = git_bytes(repo, "rev-parse", "HEAD").decode().strip()
    require(head == os.environ.get("GITHUB_SHA"),
            "Validation checkout differs from the event source")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
            "This recipe is restricted to the isolated integration branch")
    require(os.environ.get("GITHUB_REPOSITORY") == "gexahedron/unit-vector-flows-lean",
            "Validation repository differs from the pinned provenance")
    subprocess.run(["git", "merge-base", "--is-ancestor", INTEGRATION_SOURCE, head],
                   cwd=repo, check=True)
    parents = git_bytes(repo, "show", "-s", "--format=%P", INTEGRATION_SOURCE).decode().split()
    require(parents == [MAIN_SOURCE, DEPENDENCY_SOURCE, PHASE_SOURCE, PRIOR_INTEGRATION_SOURCE],
            "The original source composition has different parents")
    require(not git_bytes(repo, "status", "--porcelain", "--untracked-files=no"),
            "Tracked validation sources must be clean")
    changed = git_bytes(repo, "diff", "--no-renames", "--name-only",
                        INTEGRATION_SOURCE, head, "--").decode().splitlines()
    require(all(allowed_change(path) for path in changed),
            "Integration descendant modifies predecessor sources or shared infrastructure")
    protected = ("tools/lean/ci.py", "tools/lean/lean_gate.py", "lean-toolchain",
                 "lakefile.toml", "lake-manifest.json", CONTRIBUTION, INVENTORY,
                 *ORIGINAL_AUDITS, AUDIT_MODULE.replace(".", "/") + ".lean")
    for path in protected:
        actual = repo / path
        require(actual.is_file() and not actual.is_symlink()
                and actual.read_bytes() == pinned_bytes(repo, path),
                "Protected integration scope or shared gate differs: " + path)
    require((repo / CI_CONTRIBUTION).read_bytes() == (repo / CONTRIBUTION).read_bytes(),
            "CI contribution must be the exact saved integration contribution")
    inventory = read(repo / INVENTORY)
    require(inventory["source_pins"]["main"]["commit"] == MAIN_SOURCE
            and inventory["source_pins"]["dependency"]["commit"] == DEPENDENCY_SOURCE
            and inventory["source_pins"]["physical_phase"]["commit"] == PHASE_SOURCE
            and inventory["source_pins"]["adapter"]["commit"] == ADAPTER_SOURCE
            and inventory["source_pins"]["prior_integration"]["commit"] == PRIOR_INTEGRATION_SOURCE
            and inventory["composition_parents"] == parents,
            "Integration provenance differs")
    composition_additions = composition_preserves_main(repo, inventory)
    audit = inventory["exhaustive_owned_audit"]
    require(audit["expected_owner_count"] == len(OWNERS) == 34
            and audit["expected_public_head_count"] == REQUIRED_PUBLIC_HEADS
            and audit["expected_expanded_contract_count"] == REQUIRED_CONTRACTS
            and audit["expected_kind_counts"] == KIND_COUNTS,
            "Exhaustive integration inventory differs")
    require([row["module"] for row in audit["owners"]] == list(OWNERS)
            and len(audit["public_heads"]) == REQUIRED_PUBLIC_HEADS
            and len({row["name"] for row in audit["public_heads"]}) == REQUIRED_PUBLIC_HEADS
            and len(audit["expanded_contracts"]) == REQUIRED_CONTRACTS,
            "Owned integration declarations are missing or duplicated")
    spec = importlib.util.spec_from_file_location("phase_common_ci", repo / "tools/lean/ci.py")
    ci = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ci)
    contribution = read(repo / CONTRIBUTION)
    plan = read(repo / ".lean-ci/plan.json")
    expected = sorted(set(contribution["roots"] + contribution["audits"]))
    require(contribution == {"action": ACTION, "roots": list(OWNERS),
                             "audits": [AUDIT_MODULE]},
            "Plan manifest must retain all thirty-four owners and the separate integration audit")
    require(plan["action"] == ACTION and plan["roots"] == expected
            and plan["audits"] == [AUDIT_MODULE] and plan["source_commit"] == head,
            "Plan must cover exactly the current implementation owners and exhaustive audit")
    require(plan["base"] is None and plan["comparison_base"] is None
            and plan["changed_paths"] == [] and plan["whole_project"] is False,
            "This validation must use only the explicit complete integration contribution")
    lean_files = {p.relative_to(repo).as_posix()
                  for p in (repo / PHASE_DIRECTORY).rglob("*.lean")}
    expected_files = {module.replace(".", "/") + ".lean" for module in expected}
    require(lean_files == expected_files | set(ORIGINAL_AUDITS),
            "The phase directory contains an unlisted or missing implementation/audit module")
    ci.check_sources(repo, plan)
    imports = {}
    for module in plan["roots"]:
        source = ci.module_source(repo, module)
        imports[module] = re.findall(
            r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
            source.read_text())
    ci.write_json(repo / ".lean-ci/equation-phase-integration-scope.json", {
        "integration_source": INTEGRATION_SOURCE, "main_source": MAIN_SOURCE,
        "prior_integration_source": PRIOR_INTEGRATION_SOURCE,
        "composition_parents": [MAIN_SOURCE, DEPENDENCY_SOURCE, PHASE_SOURCE, PRIOR_INTEGRATION_SOURCE],
        "dependency_source": DEPENDENCY_SOURCE,
        "phase_source": PHASE_SOURCE, "adapter_source": ADAPTER_SOURCE,
        "source_commit": head, "changes_since_integration": changed,
        "composition_additions_to_main": composition_additions,
        "main_preservation": "all pre-existing main paths preserved; exact dependency namespace",
        "owned_roots": list(OWNERS), "audit_roots": [AUDIT_MODULE],
        "required_public_heads": REQUIRED_PUBLIC_HEADS,
        "required_contract_definitions": REQUIRED_CONTRACTS,
        "current_root_source_sha256": plan["source_sha256"],
        "current_root_imports": imports,
        "shared_infrastructure": "byte-identical to the pinned integration tree",
        "acceptance": "scope-bound-only-compilation-and-independent-review-required"})
    return ci, plan


def bootstrap(repo):
    """Restore one pinned successful main checkpoint through unchanged ci.restore."""
    ci, _ = scope(repo)
    require(not os.environ.get("RESTORED_ACTIONS_CACHE_KEY"),
            "Portable bootstrap is only for an actual Actions cache miss")
    state = repo / ".lean-ci"
    provenance = state / "phase-main-cache-provenance"
    provenance.mkdir(exist_ok=False)
    repository = "gexahedron/unit-vector-flows-lean"
    source = "8dff0128950400292d98f16e584be93e058ac31e"
    run_id = 48169698680
    archive_sha = "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
    run = json.loads(subprocess.check_output(
        ["gh", "api", f"repos/{repository}/actions/runs/{run_id}"], cwd=repo, text=True))
    ci.write_json(provenance / "run.json", run)
    require(run["id"] == run_id and run["head_sha"] == source
            and run["head_branch"] == "main" and run["event"] == "push"
            and run["path"] == ".github/workflows/lean-ci.yml"
            and run["conclusion"] == "success" and run["run_attempt"] == 1
            and run["head_repository"]["full_name"] == repository,
            "Portable cache producer is not the pinned successful main run")
    listing = json.loads(subprocess.check_output(
        ["gh", "api", f"repos/{repository}/actions/runs/{run_id}/artifacts"],
        cwd=repo, text=True))
    ci.write_json(provenance / "artifacts.json", listing)
    matches = [a for a in listing["artifacts"] if a["name"] == "lean-checkpoint-1"]
    require(len(matches) == 1, "Pinned checkpoint artifact is absent or ambiguous")
    artifact = matches[0]
    require(artifact["id"] == 16223281123
            and artifact["size_in_bytes"] == 3599096777
            and artifact["digest"] == "sha256:c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
            and artifact["expired"] is False
            and artifact["workflow_run"]["id"] == run_id
            and artifact["workflow_run"]["head_sha"] == source,
            "Pinned checkpoint artifact metadata differs")
    # Account for the compressed archive before transferring it. The exact
    # unpacked inventory is measured below, before the common restore mutates.
    require(shutil.disk_usage(state).free > artifact["size_in_bytes"] + 6 * 1024**3,
            "Insufficient disk for the pinned archive and initial headroom")
    with tempfile.TemporaryDirectory(dir=state) as directory:
        command = ["gh", "run", "download", str(run_id), "--repo", repository,
                   "--name", "lean-checkpoint-1", "--dir", directory]
        ci.write_json(provenance / "download-command.json", command)
        with (provenance / "download.log").open("w") as stream:
            subprocess.run(command, cwd=repo, check=True, stdout=stream, stderr=subprocess.STDOUT)
        archive = Path(directory) / "checkpoint.tar.gz"
        require(archive.stat().st_size == 3599096419 and digest(archive) == archive_sha,
                "Pinned portable checkpoint body differs")
        require((Path(directory) / "checkpoint.sha256").read_text().split()[0] == archive_sha,
                "Original portable checksum sidecar differs")
        count, unpacked = 0, 0
        with tarfile.open(archive, "r|gz") as tar:
            for member in tar:
                count += 1
                unpacked += member.size
                require(unpacked <= 64 * 1024**3, "Checkpoint exceeds the common archive limit")
                if member.name == "checkpoint.json":
                    require(member.isfile() and member.size < 64 * 1024**2,
                            "Invalid original checkpoint marker")
                    marker = json.load(tar.extractfile(member))
                    ci.write_json(provenance / "checkpoint.json", marker)
        require(count == 101477, "Pinned checkpoint inventory count differs")
        resource_plan = {"archive_bytes": archive.stat().st_size,
                         "unpacked_bytes": unpacked, "member_count": count,
                         "free_bytes": shutil.disk_usage(state).free,
                         "future_headroom_bytes": 6 * 1024**3}
        ci.write_json(provenance / "resource-plan.json", resource_plan)
        require(resource_plan["free_bytes"] >= unpacked + resource_plan["future_headroom_bytes"],
                "Insufficient disk for verified staging and subsequent proof work")
        # No source, recipe, receipt or common guard is changed. The original
        # complete inventory and ABI checks run before its cache is installed.
        ci.restore(repo, state, archive, archive_sha)
    ci.write_json(provenance / "restored.json", {
        "producer_run": run_id, "producer_source": source, "artifact_id": artifact["id"],
        "archive_sha256": archive_sha, "identity": ci.identity(repo),
        "actual_actions_cache_key": os.environ.get("RESTORED_ACTIONS_CACHE_KEY"),
        "acceptance": "compatible-dependency-progress-only-owned-fresh-checks-still-required"})
    print("Pinned main checkpoint restored; owned fresh checks remain required", flush=True)



def audit_transcript(repo, run, complete):
    """Corroborate the exact fresh audit log without replacing independent review."""
    path = run / "logs" / (AUDIT_MODULE + ".log")
    markers = ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")
    rows = {kind: [] for kind in markers}
    if path.exists():
        require(path.is_file() and not path.is_symlink(), "Audit log is linked or absent")
        for line in path.read_text().splitlines():
            for kind in markers:
                marker = "CONTINUATION_PHYSICAL_PHASE_" + kind + " "
                if marker in line:
                    rows[kind].append(json.loads(line.split(marker, 1)[1]))
    inventory = read(repo / INVENTORY)["exhaustive_owned_audit"]
    public = [{"name": row["name"], "module": row["module"], "kind": row["kind"]}
              for row in rows["PUBLIC"]]
    contracts = [row["name"] for row in rows["CONTRACT"]]
    origins = [row["module"] for row in rows["ORIGIN"]]
    corroborated = (public == inventory["public_heads"]
                    and contracts == inventory["expanded_contracts"]
                    and origins == list(OWNERS)
                    and len(rows["TOTAL"]) == 1
                    and rows["TOTAL"][0]["modules"] == 34
                    and rows["TOTAL"][0]["required_public"] == REQUIRED_PUBLIC_HEADS
                    and rows["TOTAL"][0]["required_definitions"] == REQUIRED_CONTRACTS
                    and rows["TOTAL"][0]["required_theorems"] == KIND_COUNTS["theorem"]
                    and rows["TOTAL"][0]["required_inductives"] == KIND_COUNTS["inductive"]
                    and rows["TOTAL"][0]["required_constructors"] == KIND_COUNTS["constructor"]
                    and rows["TOTAL"][0]["allowed_axioms"]
                    == ["propext", "Classical.choice", "Quot.sound"])
    if complete:
        require(corroborated, "Fresh success lacks the complete exact integration audit transcript")
    return {"audit_module": AUDIT_MODULE,
            "log_sha256": digest(path) if path.exists() else None,
            "row_counts": {kind: len(values) for kind, values in rows.items()},
            "totals": rows["TOTAL"],
            "inventory_corroborated": corroborated,
            "acceptance": "transcript-counts-only-independent-audit-review-still-required"}


def pack(repo):
    ci, plan = scope(repo)
    state = repo / ".lean-ci"
    latest = read(state / "latest.json")
    run = Path(latest["run"]).resolve()
    require(run.parent == state / "runs", "Run is outside the contribution state")
    summary = read(run / "summary.json")
    require(summary["plan"] == plan and summary["identity"] == ci.identity(repo),
            "Plan, compiler or configuration differs from the original build")
    result_path = run / "strict-results.json"
    results = read(result_path) if result_path.exists() else {"records": [], "audits": []}
    records = results["records"]
    passed = {r["module"] for r in records
              if r.get("status") == "passed" and r.get("inputs_stable") is True
              and r.get("exit_code") == 0}
    complete = (passed == set(plan["roots"])
                and len(records) == len(plan["roots"])
                and results["audits"] == plan["audits"])
    if summary["status"] == "strict-roots-passed-review-required":
        require(complete, "Successful summary lacks a complete stable fresh-root receipt set")
    transcript = audit_transcript(repo, run, complete)
    ci.write_json(state / "equation-phase-integration-audit-transcript.json", transcript)
    allowed = {m.replace(".", "/") + suffix for m in plan["roots"] for suffix in SUFFIXES}
    files = {}
    for path in sorted(run.rglob("*")):
        require(not path.is_symlink(), "Run evidence must not contain links")
        if not path.is_file():
            continue
        relative = path.relative_to(run)
        if relative.parts[0] == "strict" and "/".join(relative.parts[1:]) not in allowed:
            continue
        files["run/" + relative.as_posix()] = path
    provenance = state / "phase-main-cache-provenance"
    if provenance.exists():
        for path in sorted(provenance.rglob("*")):
            require(not path.is_symlink(), "Cache provenance must not contain links")
            if path.is_file():
                files["cache-provenance/" + path.relative_to(provenance).as_posix()] = path
    for name in ("equation-phase-integration-scope.json",
                 "equation-phase-integration-audit-transcript.json"):
        files["validation/" + name] = state / name
    for path in sorted((repo / PHASE_DIRECTORY).rglob("*")):
        require(not path.is_symlink(), "Owned source must not contain links")
        if path.is_file():
            files["source/" + path.relative_to(repo).as_posix()] = path
    for name in (*ci.CONFIGS, "tools/lean/ci.py", "tools/lean/lean_gate.py",
                 HELPER, WORKFLOW, CONTRIBUTION, CI_CONTRIBUTION, INVENTORY,
                 PROVENANCE_DIRECTORY + "/README.md"):
        files["source/" + name] = repo / name
    require(all(p.is_file() and not p.is_symlink() for p in files.values()),
            "Evidence source is absent or linked")
    require(sum(p.stat().st_size for p in files.values()) < LIMIT,
            "Owned evidence exceeds the bounded transfer size")
    head = git_bytes(repo, "rev-parse", "HEAD").decode().strip()
    require(head == os.environ.get("GITHUB_SHA"), "Evidence checkout differs from event source")
    inventory = {name: {"sha256": digest(path), "bytes": path.stat().st_size}
                 for name, path in files.items()}
    manifest = {
        "schema": "continuation-equation-physical-phase-integration-0b33/v2",
        "action": ACTION, "source_commit": head,
        "integration_source": INTEGRATION_SOURCE, "main_source": MAIN_SOURCE,
        "prior_integration_source": PRIOR_INTEGRATION_SOURCE,
        "composition_parents": [MAIN_SOURCE, DEPENDENCY_SOURCE, PHASE_SOURCE, PRIOR_INTEGRATION_SOURCE],
        "dependency_source": DEPENDENCY_SOURCE,
        "phase_source": PHASE_SOURCE, "adapter_source": ADAPTER_SOURCE,
        "contribution_manifest": CONTRIBUTION, "ci_contribution_manifest": CI_CONTRIBUTION,
        "full_action_acceptance": False,
        "implementation_owners": list(OWNERS),
        "owned_roots": plan["roots"], "audit_roots": plan["audits"],
        "required_public_heads": REQUIRED_PUBLIC_HEADS,
        "required_contract_definitions": REQUIRED_CONTRACTS,
        "identity": summary["identity"], "build_status": summary["status"],
        "complete_fresh_receipts": complete, "audit_transcript": transcript,
        "producer": {name: os.environ.get(name) for name in (
            "GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
            "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME")},
        "restored_cache_key": os.environ.get("RESTORED_ACTIONS_CACHE_KEY"),
        "dependency_cache": "Qualified by unchanged stock Lake and common ci.py; omitted from this packet",
        "files": inventory,
        "acceptance": "compiler-results-only-independent-original-contract-audit-and-evidence-review-required",
    }
    destination = repo / ".phase-equation-integration-evidence-0b33"
    destination.mkdir(exist_ok=False)
    ci.write_json(destination / "manifest.json", manifest)
    archive = destination / "evidence.tar.gz"
    with tarfile.open(archive, "w:gz") as tar:
        tar.add(destination / "manifest.json", arcname="manifest.json", recursive=False)
        for name, path in files.items():
            tar.add(path, arcname=name, recursive=False)
            require(digest(path) == inventory[name]["sha256"], "Evidence changed during packing")
    require(archive.stat().st_size < LIMIT, "Compressed evidence exceeds the transfer limit")
    (destination / "evidence.sha256").write_text(digest(archive) + "  evidence.tar.gz\n")
    print(json.dumps({"source_commit": head, "build_status": summary["status"],
                      "complete_fresh_receipts": complete,
                      "audit_inventory_corroborated": transcript["inventory_corroborated"],
                      "bytes": archive.stat().st_size, "sha256": digest(archive)}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("scope", "bootstrap", "pack"))
    args = parser.parse_args()
    repo = Path.cwd().resolve()
    if args.mode == "scope":
        _, plan = scope(repo)
        print(json.dumps({"action": ACTION, "roots": plan["roots"], "audits": plan["audits"],
                          "integration_source": INTEGRATION_SOURCE, "main_source": MAIN_SOURCE,
        "prior_integration_source": PRIOR_INTEGRATION_SOURCE,
        "composition_parents": [MAIN_SOURCE, DEPENDENCY_SOURCE, PHASE_SOURCE, PRIOR_INTEGRATION_SOURCE],
                          "required_public_heads": REQUIRED_PUBLIC_HEADS}))
    elif args.mode == "bootstrap":
        bootstrap(repo)
    else:
        pack(repo)


if __name__ == "__main__":
    main()
