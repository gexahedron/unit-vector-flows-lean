#!/usr/bin/env python3
"""Qualify existing dependencies, then run the unchanged two-root strict checker.

Preparation never invokes Lean. Historical compiler receipts retain their original
flags. Only the two owned implementation/audit roots are freshly elaborated, with
warningAsError=true, through tools/lean/ci.py and its existing admission gate.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOTS = [
    "JainFirst.Pairwise.NativeHeightOneDiagonal",
    "JainFirst.Pairwise.NativeHeightOneDiagonalAudit",
]
SUFFIXES = {".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig"}
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
INDEX_SHA = "f918a7a803b8284bc7593096302bdf8933f0f5fb66805caae917e5a1eb7214a9"
COHORT_QUALIFICATION_SHA = "ffb9d2cffa57beab09e2f14b5c4756ceccba66ad0bdbd8cd1578784ddfa3c2fa"
EXTERNAL_QUALIFICATION_SHA = "7ba1ff82a722ba8536d17081cc99a644a9072f30bdc671621e52463408ec31a9"


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def write(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def load_ci(repo: Path):
    spec = importlib.util.spec_from_file_location("native_diagonal_common_ci", repo / "tools/lean/ci.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def prepare(args) -> tuple[Path, str]:
    repo, cohort, lookup = args.repo.resolve(), args.cohort.resolve(), args.lookup.resolve()
    toolchain, state = args.toolchain.resolve(), args.state.resolve()
    run = state / "runs" / str(time.time_ns())
    run.mkdir(parents=True, exist_ok=False)
    compiler = toolchain / "bin/lean"
    index_path = cohort / "cohort-index.json"
    prior_qualification = cohort / "imported-byte-qualification-stream.json"
    external_qualification = lookup.parent / "qualified-external-recovery.json"
    expected: dict[str, str] = {}
    roles: dict[str, str] = {}

    def bind(path: Path, sha: str, role: str) -> None:
        key = str(path)
        if key in expected:
            assert expected[key] == sha, ("conflicting expected input", key)
        else:
            assert path.is_file() and digest(path) == sha, ("missing or changed input", key)
            expected[key], roles[key] = sha, role

    for path, sha in [(index_path, INDEX_SHA), (prior_qualification, COHORT_QUALIFICATION_SHA),
                      (external_qualification, EXTERNAL_QUALIFICATION_SHA), (compiler, COMPILER_SHA)]:
        bind(path, sha, "pinned provenance or compiler")
    assert json.loads(prior_qualification.read_text())["qualified"] is True
    assert json.loads(external_qualification.read_text())["qualified"] is True
    index = json.loads(index_path.read_text())["modules"]
    config = json.loads((repo / "lake-manifest.json").read_text())
    package_pins = {}
    for package in config["packages"]:
        name, rev = package["name"], package["rev"]
        actual = subprocess.check_output(
            ["git", "-C", str(lookup / name), "rev-parse", "HEAD"], text=True).strip()
        assert actual == rev, ("package revision differs", name, actual, rev)
        package_pins[name] = rev

    modules: dict[str, dict] = {}

    def source(name: str) -> Path:
        return repo / (name.replace(".", "/") + ".lean")

    def visit(name: str) -> None:
        if name in modules:
            return
        path = source(name)
        imports = re.findall(r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
                             path.read_text())
        modules[name] = {"source_sha256": digest(path), "imports": imports}
        for dep in imports:
            if dep.startswith("JainFirst."):
                visit(dep)

    for root in ROOTS:
        visit(root)
    old = set(modules) - set(ROOTS)
    assert old <= set(index), ("uncached inherited modules", sorted(old - set(index)))
    output_paths: dict[str, dict] = {}
    warning_flags: dict[str, int] = {}
    input_bindings = 0

    def actual_input(old_path: str) -> Path:
        if "/.lake/packages/" in old_path:
            return lookup / old_path.split("/.lake/packages/", 1)[1]
        if "/.lake/build/lib/lean/" in old_path:
            return cohort / "namespace" / old_path.split("/.lake/build/lib/lean/", 1)[1]
        if "/JainFirst/" in old_path:
            return repo / ("JainFirst/" + old_path.split("/JainFirst/", 1)[1])
        assert Path(old_path).name in {"lake-manifest.json", "lakefile.toml", "lean-toolchain"}, old_path
        return repo / Path(old_path).name

    for name in sorted(old):
        entry = index[name]
        assert entry["compiler_sha256"] == COMPILER_SHA
        assert set(entry["outputs"]) == SUFFIXES, ("incomplete cached output", name)
        bind(source(name), entry["source_sha256"], "inherited current project source")
        receipt_path = Path(entry["receipt"])
        bind(receipt_path, entry["receipt_sha256"], "original successful receipt")
        receipt = json.loads(receipt_path.read_text())
        assert receipt["module"] == name and receipt["exit_code"] == 0
        assert receipt["stable"] is True and receipt["all_six_artifacts"] is True
        assert receipt["compilerDistribution"]["lean_binary_sha256"] == COMPILER_SHA
        assert receipt["source_and_imports_before"] == receipt["source_and_imports_after"] == entry["source_and_imports"]
        original_artifacts = {p.split("/.lake/build/lib/lean/", 1)[1]: sha
                              for p, sha in receipt["artifacts"].items()}
        assert set(original_artifacts) == {name.replace(".", "/") + s for s in SUFFIXES}
        log_path = receipt_path.parent.parent / "logs" / (name + ".log")
        bind(log_path, receipt["log_sha256"], "original successful compiler log")
        flag = str(receipt["warningAsError"]).lower()
        warning_flags[flag] = warning_flags.get(flag, 0) + 1
        for old_path, sha in entry["source_and_imports"].items():
            bind(actual_input(old_path), sha, "original same-byte source or import")
            input_bindings += 1
        for suffix, row in entry["outputs"].items():
            relative = name.replace(".", "/") + suffix
            assert original_artifacts[relative] == row["sha256"]
            path = Path(row["path"])
            bind(path, row["sha256"], "inherited output companion")
            assert path.stat().st_size == row["bytes"]
            output_paths[relative] = {"path": str(path), "sha256": row["sha256"]}

    # Each preparation has its own inherited namespace. The unchanged common
    # checker creates another private namespace and excludes both owned roots.
    inherited = run / "inherited"
    for relative, row in output_paths.items():
        target = inherited / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(row["path"])
    built = repo / ".lake/build/lib/lean"
    built.parent.mkdir(parents=True, exist_ok=True)
    if built.is_symlink():
        assert str(built.resolve()).startswith(str(state / "runs") + "/")
        built.unlink()
    else:
        assert not built.exists(), "Refusing to replace an existing project build"
    built.symlink_to(inherited, target_is_directory=True)
    ci = load_ci(repo)
    manifest = repo / "ci/lean/contributions/native-height-one-diagonal-308c.json"
    plan = ci.plan(repo, contribution=manifest)
    assert plan["roots"] == ROOTS and plan["audits"] == [ROOTS[1]]
    write(run / "plan.json", plan)
    for root in ROOTS:
        bind(source(root), plan["source_sha256"][root], "fresh owned source")
    bind(repo / "tools/lean/ci.py", digest(repo / "tools/lean/ci.py"), "unchanged common checker")
    gate = run / "lean-gate"
    shutil.copyfile(repo / "tools/lean/lean_gate.py", gate)
    gate.chmod(0o755)
    bind(gate, digest(repo / "tools/lean/lean_gate.py"), "unchanged private admission gate")
    snapshot = run / "scoped_check.py"
    shutil.copyfile(Path(__file__), snapshot)
    bind(snapshot, digest(Path(__file__)), "executed qualification driver")
    bind(manifest, digest(manifest), "owned contribution manifest")
    bind(run / "plan.json", digest(run / "plan.json"), "fresh-root plan")
    package_outputs = [lookup / p["name"] / ".lake/build/lib/lean" for p in config["packages"]
                       if (lookup / p["name"] / ".lake/build/lib/lean").is_dir()]
    assert all(not (p / "JainFirst").exists() for p in package_outputs)
    environment = {
        "LEAN_PATH": os.pathsep.join(map(str, [built, *package_outputs])),
        "LEAN_SRC_PATH": os.pathsep.join(map(str, [repo, *[lookup / p["name"] for p in config["packages"]],
                                                    toolchain / "src/lean"])),
        "JAIN_REAL_LEAN": str(compiler), "LEAN": str(gate),
        "JAIN_LEAN_SLOTS": str(args.slots.resolve()), "JAIN_LEAN_JOBS": "1",
        "JAIN_LEAN_MEMORY_MIB": str(args.memory_mib),
    }
    write(run / "bound-files.json", {p: {"sha256": h, "role": roles[p]} for p, h in expected.items()})
    write(run / "source-cone.json", {"modules": modules, "roots": ROOTS})
    qualification = {
        "status": "prepared-no-lean-invocation", "acceptance": "dependency acceleration only",
        "repo": str(repo), "state": str(state), "roots": ROOTS, "source_commit": plan["source_commit"],
        "source_closure_count": len(modules), "inherited_module_count": len(old),
        "fresh_root_count": 2, "inherited_output_count": len(output_paths),
        "original_input_bindings": input_bindings, "bound_file_count": len(expected),
        "historical_warningAsError_counts": warning_flags, "package_revisions": package_pins,
        "compiler_sha256": COMPILER_SHA, "cohort_index_sha256": INDEX_SHA,
        "cohort_qualification_sha256": COHORT_QUALIFICATION_SHA,
        "external_qualification_sha256": EXTERNAL_QUALIFICATION_SHA,
        "plan_sha256": digest(run / "plan.json"), "bound_files_sha256": digest(run / "bound-files.json"),
        "source_cone_sha256": digest(run / "source-cone.json"),
        "driver_sha256": digest(snapshot), "environment": environment,
    }
    write(run / "qualification.json", qualification)
    pin = digest(run / "qualification.json")
    print(json.dumps({"run": str(run), "qualification_sha256": pin,
                      **{k: qualification[k] for k in ["source_closure_count", "inherited_module_count",
                          "inherited_output_count", "original_input_bindings", "bound_file_count"]}}, indent=2), flush=True)
    return run, pin


def check(run: Path, pin: str) -> int:
    assert digest(run / "qualification.json") == pin
    q = json.loads((run / "qualification.json").read_text())
    assert q["status"] == "prepared-no-lean-invocation" and q["roots"] == ROOTS
    assert digest(Path(__file__)) == q["driver_sha256"]
    assert digest(run / "bound-files.json") == q["bound_files_sha256"]
    assert digest(run / "plan.json") == q["plan_sha256"]
    bound = json.loads((run / "bound-files.json").read_text())

    def unchanged() -> None:
        for path, row in bound.items():
            assert Path(path).is_file() and digest(Path(path)) == row["sha256"], ("prepared input changed", path)

    unchanged()
    repo, state = Path(q["repo"]), Path(q["state"])
    assert (repo / ".lake/build/lib/lean").resolve() == run / "inherited"
    assert not (run / "strict").exists(), "Fresh-check namespace already exists; prepare a new run"
    os.environ.update(q["environment"])
    ci = load_ci(repo)
    started = time.time()
    write(run / "summary.json", {"status": "running-two-fresh-roots", "acceptance": "none"})
    code = ci.strict_check(repo, state, run / "plan.json", run,
                           int(q["environment"]["JAIN_LEAN_MEMORY_MIB"]))
    unchanged()
    records = json.loads((run / "strict-results.json").read_text())["records"]
    assert {r["module"] for r in records} == set(ROOTS) and len(records) == 2
    complete = all(set(r["outputs_sha256"]) == {
        "strict/" + r["module"].replace(".", "/") + s for s in SUFFIXES}
        for r in records if r["status"] == "passed")
    passed = [r["module"] for r in records if r["status"] == "passed"]
    summary = {
        "status": "two-fresh-roots-passed" if code == 0 and len(passed) == 2 and complete else "partial-or-failed",
        "exit_code": code, "passed_roots": passed,
        "failed_or_blocked": [{"module": r["module"], "status": r["status"]}
                              for r in records if r["status"] != "passed"],
        "all_passed_outputs_complete": complete, "qualified_inputs_stable": True,
        "qualification_sha256": pin, "elapsed_seconds": time.time() - started,
        "acceptance": "fresh compiler evidence; independent exhaustive-audit and original-contract review still required",
    }
    write(run / "summary.json", summary)
    print(json.dumps(summary, indent=2), flush=True)
    return 0 if summary["status"] == "two-fresh-roots-passed" else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--cohort", type=Path, default=Path("/workspace/library-files/jain-d032-local/old-cohort-extra-transfer"))
    parser.add_argument("--lookup", type=Path, default=Path("/workspace/library-files/jain-d032-local/external-cache/lake-lookup"))
    parser.add_argument("--toolchain", type=Path, default=Path("/workspace/library-files/jain-ba51-runtime-copy/toolchain/lean-4.36.0-linux"))
    parser.add_argument("--state", type=Path, default=Path("/workspace/library-files/jain-native-diagonal-308c"))
    parser.add_argument("--slots", type=Path, default=Path("/workspace/library-files/jain-native-diagonal-308c/worker-slots"))
    parser.add_argument("--memory-mib", type=int, default=2400)
    parser.add_argument("--check-run", type=Path)
    parser.add_argument("--qualification-sha256")
    args = parser.parse_args()
    if args.check_run:
        assert args.qualification_sha256
        return check(args.check_run.resolve(), args.qualification_sha256)
    assert args.qualification_sha256 is None
    prepare(args)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
