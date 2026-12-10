#!/usr/bin/env python3
"""Identity-face validation; adapted from authenticated V14 helper 7b012946.

The common ci.py, local_ci.py and lean_gate.py are unchanged. Native Lake
--no-build checks each external boundary before any allowed module is compiled.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/pr262-bounded-check-20261210-codex"
CONTROL = "ci/cache-transport/identity-face-969b.json"
MODULE = re.compile(r"[A-Za-z0-9_'.]+")
GIB = 1024**3


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def imports(path):
    result = set()
    for line in path.read_text().splitlines():
        match = re.match(r"^(?:public\s+)?import\s+(?:all\s+)?(.+)$", line)
        if match:
            names = match.group(1).split("--")[0].split()
            require(all(MODULE.fullmatch(name) for name in names), "Unexpected import syntax")
            result.update(names)
    return sorted(result)


def ordered(modules, records):
    pending, result = set(modules), []
    while pending:
        ready = sorted(m for m in pending if not (set(records[m]["imports"]) & pending))
        require(ready, "Cyclic reviewed module scope")
        result.extend(ready)
        pending.difference_update(ready)
    return result


def logged(command, source, env, log, timeout):
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("xb") as stream:
        process = subprocess.Popen(command, cwd=source, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            return process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGINT)
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            return 124


def context():
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
            os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Wrong helper repository/branch")
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    control = json.loads((workspace / "helper" / CONTROL).read_text())
    require(control["schema"] == "identity-face-bounded-compiler-control-969b/v1", "Wrong control schema")
    source = workspace / "source"
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
            == control["source_commit"], "Source commit differs")
    for name, digest in control["configuration_sha256"].items():
        require(sha(source / name) == digest, "Configuration/controller changed: " + name)
    spec = source / control["proof"]["contribution"]
    require(subprocess.check_output(["git", "hash-object", str(spec)], cwd=source, text=True).strip()
            == control["proof"]["contribution_git_blob_sha"], "Contribution blob changed")
    require(json.loads(spec.read_text()) == control["proof"]["expected"], "Contribution scope changed")
    expected = control["proof"]["expected"]
    require(1 <= len(expected["roots"]) <= 12 and len(expected["audits"]) == 1,
            "Expected one to twelve implementation roots plus one Audit")
    require(expected["action"] == "continuation-homotopies--identity-face-count", "Wrong action")
    require(all(m.startswith("JainFirst.Unconditional.ContinuationIdentityFace.")
                for m in expected["roots"] + expected["audits"]), "Wrong owned namespace")
    verification = control["verification_files"]
    for name, record in verification.items():
        path = source / name
        require(sha(path) == record["sha256"] and
                subprocess.check_output(["git", "hash-object", str(path)], cwd=source, text=True).strip()
                == record["git_blob"], "Verification input changed: " + name)
    records = control["modules"]
    owned = set(expected["roots"] + expected["audits"])
    stages = control["warmup_stages"]
    require(len(stages) <= 8 and sum(len(s["modules"]) for s in stages) <= 64,
            "Dependency frontier exceeds the reviewed compiler budget")
    require(set(records) == owned | {m for s in stages for m in s["modules"]},
            "Module inventory differs")
    require(all(m.startswith("JainFirst.") and MODULE.fullmatch(m) for m in records),
            "Non-project module in compilation allowlist")
    hashes = {}
    for module, record in records.items():
        path = source.joinpath(*module.split(".")).with_suffix(".lean")
        require(subprocess.check_output(["git", "hash-object", str(path)], cwd=source, text=True).strip()
                == record["git_blob"], "Module source changed: " + module)
        require(imports(path) == record["imports"], "Module import boundary changed: " + module)
        hashes[module] = sha(path)
    for stage in stages:
        require(len(set(stage["modules"])) == len(stage["modules"]) and
                len(stage["modules"]) <= stage["max_modules"] <= 20, "Unbounded dependency stage")
        ordered(stage["modules"], records)
    ordered(expected["roots"], records)
    sys.path.insert(0, str(source / "tools/lean"))
    import ci
    identity = ci.identity(source)
    require(identity["compiler_sha256"] == control["compiler_sha256"] and
            ci.abi_key(identity) == control["abi_key"], "Native compiler identity differs")
    cache = Path(os.environ["RUNNER_TEMP"]) / "identity-face-969b" / "cache"
    env = dict(os.environ, LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true",
               LAKE_CACHE_DIR=str(cache / control["abi_key"]))
    output = workspace / "identity-face-969b" / "proof-evidence"
    output.mkdir(parents=True, exist_ok=True)
    return control, source, cache, env, output, identity, hashes, ci


def stable(control, source, hashes, identity, ci):
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
            == control["source_commit"], "Source HEAD changed")
    require(all(sha(source / name) == digest for name, digest in control["configuration_sha256"].items()),
            "Pinned configuration/controller changed")
    require(all(sha(source / name) == record["sha256"]
                for name, record in control["verification_files"].items()),
            "Pinned runtime-verification input changed")
    require(all(sha(source.joinpath(*module.split(".")).with_suffix(".lean")) == digest
                for module, digest in hashes.items()), "Reviewed source input changed")
    require(ci.identity(source) == identity, "Compiler/platform/configuration changed")


def main():
    control, source, cache, env, output, identity, hashes, ci = context()
    expected, records = control["proof"]["expected"], control["modules"]
    state = output / "state"
    driver = [sys.executable, "tools/lean/local_ci.py", "--cache-dir", str(cache), "--state", str(state)]
    report = {
        "schema": "identity-face-bounded-compiler-evidence-969b/v1",
        "source_commit": control["source_commit"], "identity": identity,
        "source_sha256": hashes, "source_git_blobs": {m: r["git_blob"] for m, r in records.items()},
        "verification_files": control["verification_files"],
        "requested_roots": expected["roots"], "requested_audits": expected["audits"],
        "status": "preflight", "acceptance": "none", "probes": [], "warmups": [],
        "owned_results": [], "started_unix": time.time()
    }
    had_failure = False

    def save():
        write(output / "guard.json", report)
        print(json.dumps({"status": report["status"], "warmup_results": len(report["warmups"]),
                          "owned_results": len(report["owned_results"]),
                          "last_owned": report["owned_results"][-1] if report["owned_results"] else None}), flush=True)

    def probe(label, modules):
        modules = sorted(set(modules) - {"Lean"})
        stable(control, source, hashes, identity, ci)
        command = ["lake", "--no-ansi", "--wfail", "--no-build", "build",
                   *["+" + module + ":olean" for module in modules]]
        log = output / "probes" / (label + ".log")
        if modules:
            code = logged(command, source, env, log, 300)
        else:
            log.parent.mkdir(parents=True, exist_ok=True)
            log.write_text("No non-builtin imports; no Lake command executed.\n")
            code = 0
        report["probes"].append({"name": label, "modules": modules, "command": command if modules else [],
                                  "exit_code": code, "log_sha256": sha(log)})
        if code != 0:
            print(json.dumps({"failed_boundary": label,
                              "log_tail": log.read_text(errors="replace").splitlines()[-40:]}), flush=True)
        save()
        return code == 0

    def build(label, modules, fresh=False):
        stable(control, source, hashes, identity, ci)
        plan_path = output / "plans" / (label + ".json")
        plan_path.parent.mkdir(parents=True, exist_ok=True)
        plan_command = driver + ["plan", "--output", str(plan_path)]
        if fresh:
            plan_command += ["--contribution", control["proof"]["contribution"]]
        else:
            for module in sorted(modules):
                plan_command += ["--module", module]
        code = logged(plan_command, source, env, output / "logs" / (label + "-plan.log"), 120)
        require(code == 0, "Common planning failed: " + label)
        planned = json.loads(plan_path.read_text())
        require(planned["roots"] == sorted(modules) and planned["source_commit"] == control["source_commit"],
                "Common driver planned outside the guarded scope")
        require(planned["audits"] == (expected["audits"] if fresh else []), "Audit scope changed")
        command = driver + ["build", "--plan", str(plan_path), "--jobs", "1", "--memory-mib", "6000"]
        if fresh:
            command.append("--fresh")
        log = output / "logs" / (label + "-build.log")
        started = time.time()
        code = logged(command, source, env, log, 1800 if fresh else 1200)
        if code != 0:
            print(json.dumps({"failed_build": label,
                              "log_tail": log.read_text(errors="replace").splitlines()[-60:]}), flush=True)
        stable(control, source, hashes, identity, ci)
        result = {"name": label, "roots": sorted(modules), "fresh": fresh,
                  "exit_code": code, "seconds": time.time() - started,
                  "plan_sha256": sha(plan_path), "log_sha256": sha(log), "command": command}
        if (state / "latest.json").is_file():
            result["common_latest"] = json.loads((state / "latest.json").read_text())
        return result

    try:
        for stage in control["warmup_stages"]:
            modules = stage["modules"]
            boundary = sorted({d for m in modules for d in records[m]["imports"] if d not in modules})
            if not probe("stage-" + stage["name"], boundary):
                report["warmups"].append({"name": stage["name"], "roots": modules,
                                           "status": "blocked-external-cache-boundary"})
                save()
                continue
            report["status"] = "bounded-dependency-warmup"
            save()
            result = build("stage-" + stage["name"], modules)
            result["status"] = "passed" if result["exit_code"] == 0 else "failed"
            report["warmups"].append(result)
            had_failure |= result["exit_code"] != 0
            save()

        for index, module in enumerate(ordered(expected["roots"], records), 1):
            label = f"owned-{index:02d}-" + module.rsplit(".", 1)[-1]
            if not probe(label, records[module]["imports"]):
                report["owned_results"].append({"module": module, "status": "blocked-import-boundary"})
                save()
                continue
            report["status"] = "guarded-owned-incremental-check"
            save()
            result = build(label, [module])
            result.update(module=module, status="passed" if result["exit_code"] == 0 else "failed")
            report["owned_results"].append(result)
            had_failure |= result["exit_code"] != 0
            save()

        owned = set(expected["roots"] + expected["audits"])
        boundary = sorted({d for m in owned for d in records[m]["imports"] if d not in owned and d != "Lean"})
        complete = probe("complete-owned-import-boundary", boundary)
        passed = {r["module"] for r in report["owned_results"] if r["status"] == "passed"}
        report["passed_incremental_owned_roots"] = sorted(passed)
        report["complete_non_owned_boundary"] = complete
        if complete and passed == set(expected["roots"]):
            report["status"] = "full-contribution-fresh-check"
            save()
            result = build("full-contribution-fresh", sorted(owned), fresh=True)
            report["full_fresh"] = result
            had_failure |= result["exit_code"] != 0
            if result["exit_code"] == 0:
                run = Path(result["common_latest"]["run"])
                require(run.parent == state / "runs" and run.is_dir(), "Unexpected fresh-run path")
                strict = json.loads((run / "strict-results.json").read_text())
                inherited = json.loads((run / "strict-inherited.json").read_text())
                require(inherited["inputs_stable"] is True, "Fresh inherited imports changed")
                borrowed = inherited["borrowed"]
                rows = strict["records"]
                require({r["module"] for r in rows} == owned and len(rows) == len(owned),
                        "Fresh owned-root inventory differs")
                for row in rows:
                    require(row["status"] == "passed" and row["exit_code"] == 0 and
                            row["inputs_stable"] is True, "Fresh owned root failed")
                    require(row["source_sha256"] == hashes[row["module"]] and
                            row["compiler_sha256"] == control["compiler_sha256"],
                            "Fresh source/compiler binding differs")
                    for relative, digest in row["outputs_sha256"].items():
                        target = run / relative
                        require(target.resolve().is_relative_to(run.resolve()) and
                                target.is_file() and sha(target) == digest,
                                "Fresh owned output hash differs")
                    for name, digest in row["imports_sha256"].items():
                        target = Path(name)
                        if not target.is_file():
                            require(name in borrowed and borrowed[name]["sha256"] == digest,
                                    "Removed import has no matching inherited receipt")
                            target = Path(borrowed[name]["source"])
                        require(target.is_file() and sha(target) == digest,
                                "Fresh imported artifact changed")
                report["runtime_consistency"] = {
                    "fresh_roots": len(rows), "imports_and_outputs_rehashed": True,
                    "strict_results_sha256": sha(run / "strict-results.json"),
                    "strict_inherited_sha256": sha(run / "strict-inherited.json"),
                    "independent_acceptance": False}
                report["acceptance"] = (
                    "fresh-compiler-and-runtime-consistency-results; "
                    "independent-exhaustive-axiom-and-original-contract-review-required")
        else:
            report["full_fresh"] = {"status": "not-run", "reason": "Complete parent boundary and all incremental owned roots are required"}
            report["acceptance"] = "incremental-feedback-only-full-action-unchecked"
            had_failure = True
        report.update(status="compiler-failed" if had_failure else "guarded-checks-complete",
                      inputs_stable=True, exit_code=1 if had_failure else 0)
        return 1 if had_failure else 0
    except Exception as error:
        report.update(status="guard-or-check-error", error=str(error), acceptance="none")
        raise
    finally:
        report["finished_unix"] = time.time()
        save()
        print(json.dumps({k: report.get(k) for k in ("source_commit", "status", "acceptance", "passed_incremental_owned_roots")}), flush=True)


def pack_only():
    control, source, cache, env, output, identity, hashes, ci = context()
    stable(control, source, hashes, identity, ci)
    total = 0
    for directory, _, names in os.walk(cache / control["abi_key"]):
        for name in names:
            path = Path(directory) / name
            require(not path.is_symlink(), "Native cache contains a symlink")
            total += path.stat().st_size
    free = shutil.disk_usage(output).free
    report = {"source_commit": control["source_commit"], "native_bytes": total, "free_bytes": free,
              "acceptance": "cache-and-progress-only; no proof acceptance"}
    if free < total + GIB:
        report.update(status="skipped-insufficient-pack-space")
        write(output / "checkpoint-pack.json", report)
        return 0
    state = output / "state"
    archive = output.parent / "checkpoint" / "checkpoint.tar.gz"
    archive.parent.mkdir(parents=True, exist_ok=True)
    command = [sys.executable, "tools/lean/local_ci.py", "--cache-dir", str(cache),
               "--state", str(state), "pack", str(archive)]
    code = logged(command, source, env, output / "checkpoint-pack.log", 1200)
    report.update(exit_code=code, status="packed" if code == 0 else "pack-failed")
    if code == 0:
        stable(control, source, hashes, identity, ci)
        report.update(archive_sha256=sha(archive), archive_bytes=archive.stat().st_size)
        (archive.parent / "checkpoint.sha256").write_text(report["archive_sha256"] + "  checkpoint.tar.gz\n")
    write(output / "checkpoint-pack.json", report)
    return code


if __name__ == "__main__":
    try:
        sys.exit(pack_only() if sys.argv[1:] == ["--pack-only"] else main())
    except Exception as error:
        label = "pack" if sys.argv[1:] == ["--pack-only"] else "proof"
        output = Path(os.environ["GITHUB_WORKSPACE"]) / "identity-face-969b" / "proof-evidence"
        write(output / (label + "-preflight-error.json"), {"error": str(error), "acceptance": "none"})
        raise
