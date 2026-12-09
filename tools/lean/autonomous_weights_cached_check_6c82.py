#!/usr/bin/env python3
"""Pinned native-cache qualification and raw evidence transport, never acceptance.

The proof checkout's common ci.py / lean_gate.py are never modified.  Cache
hydration uses their exact environment and Lake's native rehashed no-build gate.
Only the observed eleven missing project targets and their verified 33-module
downstream closure may need warming. The later compiler build and fresh checks
are the unchanged common commands; partial cache coverage grants no acceptance.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import inspect
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import time

REPOSITORY = "gexahedron/unit-vector-flows-lean"
PROOF = "3f924377866a9811ab9d4de8891e681ade14f1e9"
OLD = "4f41a7ea1d547ea2f6720bb0976fc0af765f7f51"
RUN = 48121840750
ATTEMPT = 1
ARTIFACT = 16194439975
ARTIFACT_BYTES = 3288991255
ARTIFACT_DIGEST = "sha256:79d54cb0e140a240142baac353fc91797a481ced7bdb93e791a81908de62c717"
CONTRIBUTION = "ci/lean/contributions/autonomous-continuation-weights-6c82.json"
TARGETS = ["JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Retained",
           "JainFirst.Unconditional.CylindricalEndBlocks.Characters"]
NEW = {f"JainFirst.Unconditional.AutonomousContinuationWeights.{m}" for m in ("Matrix", "Consumer", "Audit")}
OBSERVED_MISSES = {f"JainFirst.Pairwise.{m}" for m in (
    "NativeCylindricalAlignedReadback", "NativeCylindricalAdmissibleWindowGeometry",
    "NativeCylindricalGraphEndClasses", "NativeCylindricalEndAmbientMap",
    "NativeCylindricalTraceSphereCoefficient", "CylindricalGraphFredholmTangents",
    "NativeCylindricalRetainedSpectralWeight", "CobordismFixedBoundaryWeightedSideTangent",
    "NativeCylindricalAdmissibleEndGeometry", "NativeCylindricalBrokenCharactersRemaining",
    "HamiltonianImageNativeCounts")}
COMPANIONS = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig")


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def get(args, repo, env=None):
    return subprocess.check_output(args, cwd=repo, env=env, text=True).strip()


def source_pair(repo, ci):
    if get(["git", "rev-parse", "HEAD"], repo) != PROOF:
        raise ValueError("Proof checkout is not the designated commit")
    paths = [*ci.CONFIGS, "tools/lean/ci.py", "tools/lean/lean_gate.py"]
    subprocess.run(["git", "diff", "--exit-code", OLD, PROOF, "--", *paths], cwd=repo, check=True)
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "JainFirst", "JainFirst.lean", *paths, CONTRIBUTION], cwd=repo, check=True)
    if get(["git", "ls-files", "--others", "--exclude-standard", "--", "JainFirst", "JainFirst.lean"], repo):
        raise ValueError("Untracked project sources")
    return {p: ci.digest(repo / p) for p in paths}


def fetch(repo, state, out, ci):
    helpers = source_pair(repo, ci)
    def api(endpoint, name):
        value = json.loads(get(["gh", "api", f"repos/{REPOSITORY}/{endpoint}"], repo))
        write(out / name, value)
        return value
    run = api(f"actions/runs/{RUN}/attempts/{ATTEMPT}", "cache-producer-run.json")
    jobs = api(f"actions/runs/{RUN}/attempts/{ATTEMPT}/jobs?per_page=100", "cache-producer-jobs.json")
    artifacts = api(f"actions/runs/{RUN}/artifacts?per_page=100", "cache-producer-artifacts.json")
    artifact = api(f"actions/artifacts/{ARTIFACT}", "cache-producer-artifact.json")
    if not (run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == OLD
            and run["head_repository"]["full_name"] == REPOSITORY and run["head_branch"] == "main"
            and run["path"] == ".github/workflows/lean-ci.yml" and run["event"] == "push"
            and run["status"] == "completed" and run["conclusion"] == "success"):
        raise ValueError("Historical producer identity or outcome mismatch")
    matches = [a for a in artifacts["artifacts"] if a["name"] == "lean-checkpoint-1"]
    if len(matches) != 1 or matches[0]["id"] != ARTIFACT:
        raise ValueError("Historical artifact name is not unique and pinned")
    if not (artifact["id"] == ARTIFACT and artifact["name"] == "lean-checkpoint-1"
            and artifact["size_in_bytes"] == ARTIFACT_BYTES and artifact["digest"] == ARTIFACT_DIGEST
            and not artifact["expired"] and artifact["workflow_run"]["id"] == RUN
            and artifact["workflow_run"]["head_sha"] == OLD):
        raise ValueError("Historical artifact metadata mismatch")
    if not jobs["jobs"] or any(j["conclusion"] != "success" for j in jobs["jobs"]):
        raise ValueError("Historical producer jobs are not successful")
    provenance = {"kind": "raw-owned-evidence-only", "acceptance": "none", "proof_commit": PROOF,
                  "cache_source_commit": OLD, "common_helpers_and_configuration_sha256": helpers,
                  "identity": ci.identity(repo), "disk_before_fetch": dict(zip(("total", "used", "free"), shutil.disk_usage(repo))),
                  "controller_sha256": ci.digest(Path(__file__).resolve()),
                  "controller_commit": get(["git", "rev-parse", "HEAD"], Path(__file__).resolve().parents[2]),
                  "workflow": {k: os.environ.get(k) for k in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_WORKFLOW_SHA", "GITHUB_SHA", "GITHUB_EVENT_NAME")},
                  "outer_artifact_digest": {"value": ARTIFACT_DIGEST, "basis": "authenticated GitHub metadata; outer ZIP is not independently rehashed here"},
                  "started_unix": time.time()}
    write(out / "provenance.json", provenance)
    command = [sys.executable, str(ci.HERE), "--repo", str(repo), "--state", str(state),
               "fetch", "--repository", REPOSITORY, "--run", str(RUN), "--attempt", str(ATTEMPT)]
    code = ci.run_logged(command, repo, os.environ.copy(), out / "common-fetch.log")
    provenance["fetch_exit_code"] = code
    provenance["fetch_verification"] = "unchanged common fetch verifies inner archive checksum, ABI, complete inventory, paths, and every member checksum"
    write(out / "provenance.json", provenance)
    if code:
        raise SystemExit(code)


def common_environment(repo, state, ci):
    # These aliases leave the copied build-environment block byte-for-byte equal.
    output, abi_key, HERE = ci.output, ci.abi_key, ci.HERE
    current = ci.identity(repo)
    cache = ci.cache_root(state) / ci.abi_key(current)
    cache.mkdir(parents=True, exist_ok=True)
    jobs, memory = 1, 10000
    original = inspect.getsource(ci.build)
    copied = inspect.getsource(common_environment)
    begin = "    env = os.environ.copy()\n"
    if copied[copied.index(begin):copied.index("    return env\n")] != original[original.index(begin):original.index("    summary = {")]:
        raise ValueError("Cache qualification environment differs from the common build")
    env = os.environ.copy()
    env.update(LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true",
               LAKE_CACHE_DIR=str(cache))
    # Lake may start many dependency processes. Gate those processes across
    # workspaces sharing this cache, while leaving its incremental scheduler intact.
    prefix = Path(output(["lean", "--print-prefix"], repo))
    # Lake resolves LEAN back to <sysroot>/bin/lean. Give it a private view of
    # the official installation, with only that executable replaced by our gate.
    # All other files are read through links; the official toolchain is untouched.
    overlay = state / "toolchains" / abi_key(current)
    (overlay / "bin").mkdir(parents=True, exist_ok=True)
    for p in prefix.iterdir():
        if p.name != "bin" and not (overlay / p.name).exists():
            (overlay / p.name).symlink_to(p, target_is_directory=p.is_dir())
    for p in (prefix / "bin").iterdir():
        if p.name != "lean" and not (overlay / "bin" / p.name).exists():
            (overlay / "bin" / p.name).symlink_to(p)
    gate = overlay / "bin" / "lean"
    shutil.copyfile(HERE.with_name("lean_gate.py"), gate)
    gate.chmod(0o755)
    env.update(LEAN=str(gate), LEAN_SYSROOT=str(overlay), LAKE_OVERRIDE_LEAN="true",
               JAIN_REAL_LEAN=str(prefix / "bin" / "lean"),
               JAIN_LEAN_SLOTS=str(cache / "worker-slots"),
               JAIN_LEAN_JOBS=str(jobs), JAIN_LEAN_MEMORY_MIB=str(memory))
    return env


def hydrate(repo, state, out, ci):
    source_pair(repo, ci)
    env = common_environment(repo, state, ci)
    # Qualify all sources first. These are metadata-only Lean dependency probes.
    command = ["lake", "env", sys.executable, str(Path(__file__).resolve()), "--repo", str(repo), "--output", str(out), "_sources"]
    code = ci.run_logged(command, repo, env, out / "source-qualification.log")
    if code:
        raise SystemExit(code)
    qualification = json.loads((out / "source-qualification.json").read_text())
    graph = qualification["modules"]
    command = ["lake", "--no-build", "--rehash", "--no-ansi", "--wfail", "build", *[f"+{m}:olean" for m in TARGETS]]
    result = {"command": command, "proof_commit": PROOF, "acceptance": "cache-qualification-only",
              "initial_diagnostic_run": 48201492329, "initial_diagnostic_artifact": 16237331431,
              "initial_diagnostic_artifact_sha256": "093558c26570b00a4e459890e2806afa499a9fbdf205689bec1ebdb06e1e7fe2",
              "environment": {k: env[k] for k in ("LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS", "LAKE_CACHE_DIR", "LEAN", "LEAN_SYSROOT", "LAKE_OVERRIDE_LEAN", "JAIN_REAL_LEAN", "JAIN_LEAN_JOBS", "JAIN_LEAN_MEMORY_MIB")}, "started_unix": time.time()}
    write(out / "native-hydration.json", result)
    code = ci.run_logged(command, repo, env, out / "native-hydration.log")
    result.update(exit_code=code, finished_unix=time.time(), status="unqualified")
    write(out / "native-hydration.json", result)
    affected = set()
    if code:
        log = (out / "native-hydration.log").read_text()
        building = re.findall(r"^.*? Building (JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*)$", log, re.M)
        reported = re.findall(r"^- (JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*)$", log, re.M)
        errors = [line for line in log.splitlines() if line.startswith("error:")]
        if (code != 3 or len(building) != 11 or set(building) != OBSERVED_MISSES
                or len(reported) != 11 or set(reported) != OBSERVED_MISSES
                or errors != ["error: target is out-of-date and needs to be rebuilt"] * 11):
            raise ValueError("Native hydration failed outside the exact observed cache-miss frontier")
        affected = set(OBSERVED_MISSES)
        while True:
            more = {m for m, row in graph.items() if m not in NEW and any(d in affected for d in row["project_imports"])}
            if more <= affected:
                break
            affected |= more
        if len(affected) != 33:
            raise ValueError("The allowed downstream warmup scope is not exactly33 existing modules")
    existing = set(graph) - NEW
    cached = existing - affected
    if len(existing) != 1799 or len(cached) != (1766 if affected else 1799):
        raise ValueError("Unexpected unaffected cached project scope")
    outputs = {}
    for module in sorted(cached):
        stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
        module_outputs = {}
        for suffix in COMPANIONS:
            path = stem.parent / (stem.name + suffix)
            if not path.is_file():
                raise ValueError(f"Uncovered output outside the allowed warmup frontier: {path}")
            module_outputs[str(path.relative_to(repo))] = ci.digest(path)
        outputs[module] = module_outputs
    write(out / "cache-coverage.json", {"proof_commit": PROOF, "cache_source_commit": OLD,
          "no_build_exit_code": code, "observed_missing_frontier": sorted(OBSERVED_MISSES) if affected else [],
          "allowed_existing_warmup": sorted(affected), "new_owned_sources": sorted(NEW),
          "unaffected_project_count": len(cached), "unaffected_output_sets_sha256": outputs,
          "acceptance": "none", "note": "Partial cache coverage is a bounded optimization result. Unchanged common build and fresh eight-root checking remain required."})
    result.update(status="bounded-partial-compatible-cache" if affected else "complete-compatible-cache",
                  allowed_existing_warmup_count=len(affected), unaffected_project_count=len(cached))
    write(out / "native-hydration.json", result)
    print(f"Qualified {len(cached)} complete cached project output sets; at most{len(affected)} existing modules plus3 new owned modules may require unchanged common compilation.")


def sources(repo, out, ci):
    source_pair(repo, ci)
    spec = json.loads((repo / CONTRIBUTION).read_text())
    roots = sorted(set(spec["roots"] + spec["audits"]))
    compiler = os.environ["JAIN_REAL_LEAN"]
    def tree(revision):
        raw = get(["git", "ls-tree", "-r", "-z", revision, "--", "JainFirst", "JainFirst.lean"], repo)
        return {x.split("\t", 1)[1]: x.split("\t", 1)[0].split()[2] for x in raw.split("\0") if x}
    old, current = tree(OLD), tree(PROOF)
    graph, pending = {}, list(roots)
    while pending:
        module = pending.pop()
        if module in graph:
            continue
        source = ci.module_source(repo, module)
        dependencies = get([compiler, "--src-deps", str(source)], repo).splitlines()
        imports = []
        for name in dependencies:
            path = Path(name).resolve()
            if path.is_relative_to(repo):
                relative = path.relative_to(repo).as_posix()
                if relative.startswith("JainFirst/") or relative == "JainFirst.lean":
                    imports.append(relative[:-5].replace("/", "."))
        relative = source.relative_to(repo).as_posix()
        if module not in NEW and old.get(relative) != current.get(relative):
            raise ValueError(f"Changed historical imported source: {module}")
        if module in NEW and relative in old:
            raise ValueError(f"Expected new source already existed: {module}")
        graph[module] = {"source": relative, "source_sha256": ci.digest(source), "proof_git_blob": current[relative],
                         "cache_source_git_blob": old.get(relative), "project_imports": imports,
                         "native_source_dependencies": dependencies}
        pending.extend(imports)
    seen, pending = set(), list(TARGETS)
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        pending.extend(graph[module]["project_imports"])
    if set(graph) != seen | NEW or len(seen) != 1799 or len(roots) != 8:
        raise ValueError("Hydration roots do not cover the exact expected existing closure")
    packages = []
    lock = json.loads((repo / "lake-manifest.json").read_text())
    for package in lock["packages"]:
        path = repo / lock["packagesDir"] / package["name"]
        if package["type"] != "git" or get(["git", "rev-parse", "HEAD"], path) != package["rev"]:
            raise ValueError(f"Package revision mismatch: {package['name']}")
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=path, check=True)
        packages.append({"name": package["name"], "revision": package["rev"], "url": package["url"], "tracked_sources_clean": True})
    write(out / "source-qualification.json", {"proof_commit": PROOF, "cache_source_commit": OLD, "existing_project_count": len(seen),
          "roots": roots, "new_project_modules": sorted(NEW), "modules": graph, "packages": packages,
          "qualification": "native source discovery; identical historical project Git blobs; locked clean package revisions; native rehashed cache coverage is recorded separately", "acceptance": "none"})
    print(f"Qualified {len(seen)} unchanged existing project sources and {len(NEW)} new owned sources; all {len(roots)} owned roots remain subject to common fresh checking.")


def pack(repo, state, out, ci):
    source_pair(repo, ci)
    latest = json.loads((state / "latest.json").read_text())
    run = Path(latest["run"])
    plan = json.loads((run / "plan.json").read_text())
    spec = json.loads((repo / CONTRIBUTION).read_text())
    expected = sorted(set(spec["roots"] + spec["audits"]))
    if plan["source_commit"] != PROOF or plan["roots"] != expected or plan["audits"] != spec["audits"]:
        raise ValueError("Latest run is not the exact requested fresh eight-root batch")
    env = os.environ.copy()
    empty = out / "empty-evidence-cache"
    empty.mkdir(exist_ok=True)
    if any(empty.iterdir()):
        raise ValueError("Raw evidence cache must stay empty")
    env["JAIN_LEAN_CACHE"] = str(empty)
    archive = out / "checkpoint.tar.gz"
    command = [sys.executable, str(ci.HERE), "--repo", str(repo), "--state", str(state), "pack", str(archive)]
    code = ci.run_logged(command, repo, env, out / "common-pack.log")
    if code:
        raise SystemExit(code)
    checksum = ci.digest(archive)
    (out / "checkpoint.sha256").write_text(f"{checksum}  checkpoint.tar.gz\n")
    write(out / "raw-packet.json", {"kind": "raw-owned-evidence-only", "acceptance": "none", "complete_reusable_cache": False,
          "proof_commit": PROOF, "run": str(run), "status": latest["status"], "archive_sha256": checksum,
          "archive_bytes": archive.stat().st_size, "note": "Unchanged common pack with an explicitly empty cache root. Includes latest raw run, logs, receipts and owned output bodies; excludes dependency cache bodies."})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("command", choices=("fetch", "hydrate", "_sources", "pack"))
    args = parser.parse_args()
    repo, out = args.repo.resolve(), args.output.resolve()
    state = repo / ".lean-ci"
    state.mkdir(exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    spec = importlib.util.spec_from_file_location("pinned_common_ci", repo / "tools/lean/ci.py")
    ci = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ci)
    if args.command == "_sources":
        sources(repo, out, ci)
    else:
        {"fetch": fetch, "hydrate": hydrate, "pack": pack}[args.command](repo, state, out, ci)


if __name__ == "__main__":
    main()
