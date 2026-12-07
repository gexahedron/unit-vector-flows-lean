#!/usr/bin/env python3
"""Session-scoped strict validation; cache receipts do not accept mathematics.

Uses tools/lean/ci.py unchanged. Its strict driver receives a complete private
JainFirst namespace, with every owned output excluded before fresh elaboration.
Only bounded receipts, hashes, owned sources/outputs and logs are exported.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time

REPO = Path(__file__).resolve().parents[2]
STATE = REPO / ".lean-ci"
EVIDENCE = STATE / "evidence-f409"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
COMMON_DRIVER_BLOB_SHA1 = "e54aab6a61d786c96d0ea94301f92240e4296ae5"
PIN = {
    "run": 47847686405,
    "attempt": 1,
    "artifact": 16088073929,
    "head_sha": "f64614af0cc2a54379fab2862e04ef77aa9f0bad",
    "source_commit": "bfc074d2a1d0315987f81e7494186c3c6d6841e8",
    "archive_sha256": "c137f450b4000b03cead9dc0b730827a0efc3e148e4f24c03e497300200132df",
}
PREFIXES = (
    "JainFirst.Unconditional.NativeRetainedUnaryGeometry.",
    "JainFirst.Unconditional.NativeBaseIndexTwoBreaking.",
)
OUTPUT_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
ARTIFACT_SUFFIXES = OUTPUT_SUFFIXES + (".so", ".dylib", ".dll")


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def write(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def output(args) -> str:
    return subprocess.check_output(args, cwd=REPO, text=True).strip()


def common():
    # Use the reviewed common namespace exactly once. Receipt review runs inside
    # its lifetime so cleanup cannot remove dependencies before they are hashed.
    driver = REPO / "tools/lean/ci.py"
    data = driver.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if blob != COMMON_DRIVER_BLOB_SHA1:
        raise ValueError("Common driver differs from the reviewed namespace-aware pin")
    spec = importlib.util.spec_from_file_location("jain_common_ci", driver)
    if spec is None or spec.loader is None:
        raise ValueError("Missing common build driver")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def commit() -> str:
    return output(["git", "rev-parse", "HEAD"])


def plan(base: str) -> None:
    manifests = sorted((REPO / "ci/lean/contributions").glob("*f409.json"))
    if len(manifests) != 1:
        raise ValueError("This proof branch must contain exactly one *f409.json contribution")
    spec = json.loads(manifests[0].read_text())
    actions = {
        "ordinary-low-dimensional-compactification--native-geometry": PREFIXES[0],
        "ordinary-low-dimensional-compactification--base-index-two-breaking": PREFIXES[1],
    }
    prefix = actions.get(spec.get("action"))
    if prefix is None:
        raise ValueError("Contribution is outside the two reviewed mathematical actions")
    roots = spec["roots"] + spec["audits"]
    if not all(m.startswith(prefix) for m in roots):
        raise ValueError("Action label does not match its owned module package")
    if len(set(roots)) != len(roots) or not roots:
        raise ValueError("Duplicate or empty contribution roots")
    if not all(any(m.startswith(p) for p in PREFIXES) for m in roots):
        raise ValueError("Contribution is outside the two reviewed session packages")
    if len({next(p for p in PREFIXES if m.startswith(p)) for m in roots}) != 1:
        raise ValueError("Independent actions must remain on separate proof branches")
    if not any(m.endswith(".Audit") for m in spec["audits"]):
        raise ValueError("An exhaustive Audit module is required")
    if not any(m.endswith(".Consumer") for m in spec["audits"]):
        raise ValueError("An independent expanded-contract Consumer module is required")
    ci = common()
    value = ci.plan(REPO, base=base, contribution=manifests[0])
    if set(value["roots"]) != set(roots) or value["whole_project"]:
        raise ValueError("Changed-source scope differs from the one reviewed contribution")
    # The independent Consumer executes after implementation and exhaustive audits.
    value["roots"] = sorted(m for m in roots if not m.endswith(".Consumer")) + sorted(
        m for m in roots if m.endswith(".Consumer"))
    write(STATE / "plan.json", value)
    write(EVIDENCE / "scope.json", {"source_commit": commit(), "contribution": str(manifests[0].relative_to(REPO)),
                                  "contribution_sha256": digest(manifests[0]), "plan": value})
    print(json.dumps(value, indent=2))


def fetch_checkpoint() -> None:
    ci = common()
    run = json.loads(output(["gh", "api", f"repos/{REPOSITORY}/actions/runs/{PIN['run']}"]))
    if (run["head_sha"] != PIN["head_sha"] or run["event"] != "pull_request"
            or run["head_repository"]["full_name"] != REPOSITORY
            or run["path"] != ".github/workflows/lean-ci.yml"):
        raise ValueError("Pinned checkpoint producer identity changed")
    artifacts = json.loads(output(["gh", "api", f"repos/{REPOSITORY}/actions/runs/{PIN['run']}/artifacts"]))
    candidates = [a for a in artifacts["artifacts"] if a["name"] == "lean-checkpoint-1"]
    if len(candidates) != 1 or candidates[0]["id"] != PIN["artifact"] or candidates[0]["expired"]:
        raise ValueError("Pinned checkpoint artifact is missing, replaced, or expired")
    restore = ci.restore

    def pinned_restore(repo, state, archive, expected_sha=None):
        if expected_sha != PIN["archive_sha256"] or digest(archive) != PIN["archive_sha256"]:
            raise ValueError("Pinned checkpoint archive checksum mismatch")
        with tarfile.open(archive, "r:gz") as tar:
            metadata = json.load(tar.extractfile("checkpoint.json"))
            unpacked = sum(member.size for member in tar.getmembers())
        free = shutil.disk_usage(STATE).free
        if free < unpacked + 3 * 1024**3:
            raise ValueError(f"Insufficient disk to verify checkpoint safely: {free} free, {unpacked} unpacked plus 3 GiB reserve required")
        if metadata["source_commit"] != PIN["source_commit"]:
            raise ValueError("Pinned checkpoint source commit mismatch")
        restore(repo, state, archive, PIN["archive_sha256"])
        write(EVIDENCE / "checkpoint.json", {"pin": PIN, "identity": metadata["identity"],
                                            "producer": metadata["producer"],
                                            "acceptance": "dependency-progress-only"})

    ci.restore = pinned_restore
    ci.fetch(REPO, STATE, REPOSITORY, PIN["run"], allow_pr=True, attempt=PIN["attempt"])


def source_inventory() -> dict[str, str]:
    paths = set()
    # Full source inventories overapproximate the recursive dependency closure.
    # This avoids a parser approximation to Lean's public/private import syntax.
    for root in [REPO, *sorted((REPO / ".lake/packages").glob("*"))]:
        if not root.is_dir():
            continue
        tracked = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"], cwd=root)
        for name in tracked.decode().split("\0"):
            if name:
                paths.add(root / name)
    for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/lean/ci.py", "tools/lean/lean_gate.py"]:
        paths.add(REPO / name)
    paths.add(Path(__file__).resolve())
    paths.update((REPO / "ci/lean/contributions").glob("*f409.json"))
    paths.update((REPO / ".github/workflows").glob("*f409*.yml"))
    return {str(p.relative_to(REPO)): digest(p) for p in sorted(paths) if p.is_file()}


def compiled_inventory(search_paths: list[Path]) -> dict[str, str]:
    paths = set()
    for root in search_paths:
        if not root.is_dir():
            continue
        files = [p for p in root.rglob("*") if p.is_file()]
        olean_stems = {(p.parent, p.stem) for p in files if p.suffix == ".olean"}
        # Current common receipts include every imported basename.* companion,
        # including Lake's trace/hash metadata. Bind all of those bytes as well.
        for path in files:
            companion = any((path.parent, path.name[:i]) in olean_stems
                            for i, char in enumerate(path.name) if char == ".")
            if companion or path.name.endswith(ARTIFACT_SUFFIXES):
                paths.add(path)
    return {str(p): digest(p) for p in sorted(paths)}

def shards(name: str, values: dict[str, str], source_commit: str) -> None:
    entries = sorted(values.items())
    for n, offset in enumerate(range(0, len(entries), 500)):
        write(EVIDENCE / name / f"part-{n:04d}.json", {
            "source_commit": source_commit, "inventory": name, "sha256": dict(entries[offset:offset + 500])})


def review_receipts(records: list[dict], private: Path, run: Path, roots: list[str]) -> dict:
    by_module = {record["module"]: record for record in records}
    if set(by_module) != set(roots) or len(by_module) != len(records):
        raise ValueError("Fresh receipt inventory does not equal the owned scope")
    details = {}
    for module, record in by_module.items():
        if record["status"] != "passed":
            continue
        stem = private / Path(*module.split("."))
        for suffix in OUTPUT_SUFFIXES:
            artifact = Path(str(stem) + suffix)
            if not artifact.is_file() or artifact.is_symlink():
                raise ValueError(f"Passed owned root lacks a fresh compiler output: {artifact}")
            key = str(artifact.relative_to(run))
            if record["outputs_sha256"].get(key) != digest(artifact):
                raise ValueError(f"Owned output receipt mismatch: {artifact}")
        dependencies = {}
        for name, recorded_hash in record["imports_sha256"].items():
            path = Path(name)
            path = (path if path.is_absolute() else REPO / path).resolve()
            if digest(path) != recorded_hash:
                raise ValueError(f"Compiler dependency changed after its receipt: {path}")
            if not str(path).endswith(".olean"):
                continue
            for owner in roots:
                relative = str(Path(*owner.split("."))) + ".olean"
                if str(path).endswith("/" + relative):
                    expected = private / relative
                    prior = by_module[owner]
                    key = str(expected.relative_to(run))
                    if (path != expected or prior["status"] != "passed"
                            or prior["outputs_sha256"].get(key) != recorded_hash):
                        raise ValueError(f"An owned import did not use its exact fresh output: {path}")
            stem_name = str(path)[:-len(".olean")]
            companions = {}
            for suffix in OUTPUT_SUFFIXES:
                companion = Path(stem_name + suffix)
                companions[suffix] = ({"path": str(companion), "sha256": digest(companion),
                                       "bytes": companion.stat().st_size} if companion.is_file() else None)
            dependencies[str(path)] = companions
        details[module] = dependencies
    return details


def strict_with_receipt_review(ci, value: dict, plan_path: Path, run: Path, memory: int) -> int:
    # This is the pinned common strict_check orchestration, with our receipt
    # review before its context closes. The common worker and seeder are unchanged.
    with ci.fresh_project_namespace(REPO, run, value["roots"]) as borrowed:
        provenance = {"owned_roots": value["roots"], "borrowed": borrowed,
                      "inputs_stable": None, "acceptance": "dependency-progress-only"}
        ci.write_json(run / "strict-inherited.json", provenance)
        code = ci._strict_check_seeded(REPO, STATE, plan_path, run, memory)
        stable = all(Path(v["source"]).is_file() and digest(Path(v["source"])) == v["sha256"]
                     and Path(p).is_file() and digest(Path(p)) == v["sha256"]
                     for p, v in borrowed.items())
        provenance["inputs_stable"] = stable
        ci.write_json(run / "strict-inherited.json", provenance)
        records = json.loads((run / "strict-results.json").read_text())["records"]
        companions = review_receipts(records, run / "strict", run, value["roots"])
        write(EVIDENCE / "dependency-companions.json", {"source_commit": value["source_commit"],
                                                      "required_output_parts": OUTPUT_SUFFIXES,
                                                      "modules": companions})
        return code if stable else 1


def fresh_check(memory: int) -> int:
    ci = common()
    plan_path = STATE / "plan.json"
    value = json.loads(plan_path.read_text())
    ci.check_sources(REPO, value)
    if commit() != value["source_commit"]:
        raise ValueError("Checkout commit changed after planning")
    latest = json.loads((STATE / "latest.json").read_text())
    if latest["status"] != "incremental-build-passed":
        raise ValueError("A successful current incremental build is required before fresh checks")
    run = Path(latest["run"])
    incremental = json.loads((run / "summary.json").read_text())
    if incremental["plan"] != value or incremental["identity"] != ci.identity(REPO):
        raise ValueError("Incremental build does not match the current plan/toolchain")
    private = run / "strict"
    if private.exists():
        raise ValueError("Refusing to reuse a previous fresh-check directory")
    compiler = Path(output(["lean", "--print-prefix"])) / "bin/lean"
    search = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    search.append(compiler.parent.parent / "lib/lean")
    source_before = source_inventory()
    compiled_before = compiled_inventory(search)
    shards("source-inputs", source_before, value["source_commit"])
    shards("compiled-inputs", compiled_before, value["source_commit"])
    result = {"source_commit": value["source_commit"], "compiler_identity": ci.identity(REPO),
              "search_paths": list(map(str, search)), "memory_mib": memory,
              "required_roots": value["roots"], "started_unix": time.time(),
              "acceptance": "none", "status": "running"}
    write(EVIDENCE / "fresh-summary.json", result)
    code = 1
    try:
        # Single sequential compiler on this isolated runner; exact compiler and
        # -j1/-M limits are recorded by the unchanged common strict driver.
        os.environ["JAIN_REAL_LEAN"] = str(compiler)
        os.environ["LEAN"] = str(compiler)
        code = strict_with_receipt_review(ci, value, plan_path, run, memory)
        stable = (source_inventory() == source_before and compiled_inventory(search) == compiled_before
                  and ci.identity(REPO) == result["compiler_identity"])
        result["all_source_and_compiled_inputs_stable"] = stable
        if not stable:
            code = 1
        records = json.loads((run / "strict-results.json").read_text())["records"]
        if [r["module"] for r in records][-1:] != [m for m in value["roots"] if m.endswith(".Consumer")][-1:]:
            raise ValueError("Independent Consumer did not execute last")
        result["status"] = "fresh-compiler-pass-review-required" if code == 0 else "failed"
        return code
    except BaseException as error:
        code = 1
        result.update(status="failed", error=str(error))
        raise
    finally:
        result.update(finished_unix=time.time(), exit_code=code)
        if result["status"] == "running":
            result["status"] = "interrupted-or-invalidated"
        write(EVIDENCE / "fresh-summary.json", result)


def export() -> None:
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    if (STATE / "plan.json").is_file():
        value = json.loads((STATE / "plan.json").read_text())
        shutil.copy2(STATE / "plan.json", EVIDENCE / "plan.json")
        for module in value["roots"]:
            path = Path(*module.split(".")).with_suffix(".lean")
            target = EVIDENCE / "sources" / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(REPO / path, target)
    if (STATE / "latest.json").is_file():
        latest = json.loads((STATE / "latest.json").read_text())
        run = Path(latest["run"])
        for name in ["summary.json", "strict-results.json", "strict-inherited.json", "plan.json"]:
            if (run / name).is_file():
                shutil.copy2(run / name, EVIDENCE / ("run-" + name))
        if (run / "logs").is_dir():
            shutil.copytree(run / "logs", EVIDENCE / "logs", dirs_exist_ok=True)
        if (run / "strict").is_dir() and (STATE / "plan.json").is_file():
            # Whitelist owned prefixes even after a hard interruption that did
            # not run cleanup. Never export the borrowed dependency namespace.
            for module in value["roots"]:
                stem = Path(*module.split("."))
                for source in (run / "strict" / stem.parent).glob(stem.name + ".*"):
                    if not source.is_file() or source.is_symlink():
                        raise ValueError(f"Invalid owned output: {source}")
                    target = EVIDENCE / "outputs" / source.relative_to(run / "strict")
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(source, target)
    for path in STATE.glob("*f409*.log"):
        shutil.copy2(path, EVIDENCE / path.name)
    write(EVIDENCE / "producer.json", {"source_commit": commit(), "checkpoint_pin": PIN,
          "producer": {k: os.environ.get(k) for k in ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_REF")},
          "acceptance": "compiler-evidence-only-independent-contract-and-audit-review-required"})
    files = {str(p.relative_to(EVIDENCE)): {"sha256": digest(p), "bytes": p.stat().st_size}
             for p in sorted(EVIDENCE.rglob("*")) if p.is_file() and p.name != "inventory.json"}
    write(EVIDENCE / "inventory.json", {"source_commit": commit(), "files": files})
    print(json.dumps({"evidence": str(EVIDENCE), "files": len(files), "bytes": sum(x["bytes"] for x in files.values())}))


def space(minimum_gib: int) -> None:
    usage = shutil.disk_usage(REPO)
    record = {"source_commit": commit(), "unix": time.time(), "free_bytes": usage.free,
              "total_bytes": usage.total, "minimum_free_gib": minimum_gib}
    path = EVIDENCE / "storage.json"
    records = json.loads(path.read_text()) if path.is_file() else []
    write(path, records + [record])
    print(json.dumps(record))
    if usage.free < minimum_gib * 1024**3:
        raise ValueError(f"Runner needs {minimum_gib} GiB free before continuing; observed {usage.free / 1024**3:.2f} GiB")


def self_test() -> None:
    ci = common()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        built, run = root / ".lake/build/lib/lean", root / "run"
        fresh = run / "strict"
        leaf = built / "JainFirst/Example"
        leaf.mkdir(parents=True)
        for name in ["Dependency.olean", "Dependency.olean.hash", "Dependency.trace",
                     "Owned.olean", "Owned.olean.private", "Owned.olean.server", "Owned.ilean",
                     "Owned.ir", "Owned.ir.sig", "Owned.olean.hash"]:
            (leaf / name).write_bytes(b"old-cache")
        before = compiled_inventory([built])
        assert str(leaf / "Dependency.olean.hash") in before
        assert str(leaf / "Dependency.trace") in before
        with ci.fresh_project_namespace(root, run, ["JainFirst.Example.Owned"]) as borrowed:
            assert len(borrowed) == 3
            assert not list((fresh / "JainFirst/Example").glob("Owned.*"))
            (fresh / "JainFirst/Example/Owned.olean").write_bytes(b"fresh-proof")
            assert (leaf / "Owned.olean").read_bytes() == b"old-cache"
            assert all(Path(path).read_bytes() == b"old-cache" for path in borrowed)
        assert not any(Path(path).exists() for path in borrowed)
        assert compiled_inventory([built]) == before
        assert (fresh / "JainFirst/Example/Owned.olean").read_bytes() == b"fresh-proof"
    with tempfile.TemporaryDirectory() as directory:
        run = Path(directory) / "run"
        private = run / "strict"
        roots = ["JainFirst.Example.One", "JainFirst.Example.Two"]
        records = []
        for module in roots:
            stem = private / Path(*module.split("."))
            stem.parent.mkdir(parents=True, exist_ok=True)
            outputs = {}
            for suffix in OUTPUT_SUFFIXES:
                path = Path(str(stem) + suffix)
                path.write_bytes(b"checked-proof")
                outputs[str(path.relative_to(run))] = digest(path)
            records.append({"module": module, "status": "passed", "outputs_sha256": outputs,
                            "imports_sha256": {}})
        owned = private / "JainFirst/Example/One.olean"
        records[1]["imports_sha256"] = {str(owned): digest(owned)}
        review_receipts(records, private, run, roots)
        stale = Path(directory) / "cached/JainFirst/Example/One.olean"
        stale.parent.mkdir(parents=True)
        stale.write_bytes(owned.read_bytes())
        records[1]["imports_sha256"] = {str(stale): digest(stale)}
        try:
            review_receipts(records, private, run, roots)
        except ValueError:
            pass
        else:
            raise AssertionError("Accepted byte-identical cached owned import")
        records[1]["imports_sha256"] = {str(owned): digest(owned)}
        (private / "JainFirst/Example/One.ir.sig").unlink()
        try:
            review_receipts(records, private, run, roots)
        except ValueError:
            pass
        else:
            raise AssertionError("Accepted incomplete six-part compiler output")
    print("Private namespace and receipt tests passed: originals preserved; cached owned imports and incomplete outputs rejected.")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["plan", "fetch", "fresh", "export", "self-test", "space"])
    parser.add_argument("--base", default="origin/main")
    parser.add_argument("--memory-mib", type=int, default=8192)
    parser.add_argument("--minimum-gib", type=int, default=24)
    args = parser.parse_args()
    if not 0 < args.memory_mib <= 8192:
        raise ValueError("This runner is capped at 8192 MiB per sequential compiler")
    STATE.mkdir(exist_ok=True)
    expected_source = os.environ.get("JAIN_PROOF_SHA")
    if expected_source and commit() != expected_source:
        raise ValueError("Checkout does not equal the immutable workflow proof pin")
    if args.command == "plan":
        plan(args.base)
    elif args.command == "fetch":
        fetch_checkpoint()
    elif args.command == "fresh":
        return fresh_check(args.memory_mib)
    elif args.command == "export":
        export()
    elif args.command == "space":
        space(args.minimum_gib)
    else:
        self_test()
    return 0


if __name__ == "__main__":
    sys.exit(main())
