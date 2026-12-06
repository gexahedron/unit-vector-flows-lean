#!/usr/bin/env python3
"""Independent read-only recovery checks; only source headers are parsed by Lean."""
import collections
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
REPO = ROOT / "unit-vector-flows-lean"
ORIGINAL = ROOT / "build/original-final-artifacts"
EVIDENCE = ORIGINAL / "blueprint/evidence/cylindrical-rigid"
CLOSURE = ROOT / "build/recovery-source-closure"
RECOVERY_COMMIT = "dcca9715f0f20170b252f81d71812a34761b285d"
SOURCE_COMMIT = "481df1b25d8aded0a1f9bfd00cad92abd284899d"
EXPECTED_COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
ENV = dict(os.environ, GIT_OPTIONAL_LOCKS="0")
SUFFIXES = {".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig"}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root, env=ENV)


def tree(root, ref):
    result = {}
    for row in git(root, "ls-tree", "-rz", "--full-tree", ref).split(b"\0"):
        if row:
            header, path = row.split(b"\t", 1)
            mode, kind, value = header.split()
            if kind == b"blob":
                result[path.decode()] = value.decode()
    return result


def blob_sha(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


def main():
    head = git(REPO, "rev-parse", "HEAD").decode().strip()
    raw = (CLOSURE / "source-closure.json").read_bytes()
    manifest = json.loads(raw)
    summary = json.loads((CLOSURE / "summary.json").read_bytes())
    assert sha(raw) == summary["sourceManifestSha256"]
    assert gzip.decompress((CLOSURE / "source-closure.json.gz").read_bytes()) == raw
    assert sha((CLOSURE / "source-closure.json.gz").read_bytes()) == summary["compressedSourceManifestSha256"]
    assert manifest["projectHeadBefore"] == manifest["projectHeadAfter"] == head
    assert manifest["originalPublishedSourceCommit"] == SOURCE_COMMIT
    assert manifest["columns"] == ["module", "origin", "sourceSha256", "directImportSha256"]
    rows = {r[0]: r for r in manifest["rows"]}
    assert len(rows) == len(manifest["rows"])
    origins = manifest["origins"]
    compiler = Path(manifest["compiler"]["path"])
    assert sha(compiler.read_bytes()) == manifest["compiler"]["sha256"] == EXPECTED_COMPILER
    helper = CLOSURE / "ImportHeaders.lean"
    assert sha(helper.read_bytes()) == manifest["parser"]["helperSha256"] == summary["parserHelperSha256"]
    assert sha((CLOSURE / "collect_source_closure.py").read_bytes()) == summary["collectorSha256"]
    assert (CLOSURE / "parser-stderr.log").read_bytes() == b""
    references = {}
    for name, origin in origins.items():
        if origin["kind"] in {"project", "package"}:
            references[name] = tree(Path(origin["sourceRoot"]), origin["referenceCommit"])
    for pin in manifest["packagePins"]:
        root = Path(origins[pin["name"]]["sourceRoot"])
        assert git(root, "rev-parse", "HEAD").decode().strip() == pin["revision"]
        assert git(root, "status", "--porcelain", "--untracked-files=no") == b""
    lake_manifest = json.loads((REPO / "lake-manifest.json").read_bytes())
    assert {x["name"]: x["rev"] for x in lake_manifest["packages"]} == {
        x["name"]: x["revision"] for x in manifest["packagePins"]}
    for name, value in manifest["configurationSha256"].items():
        assert sha((REPO / name).read_bytes()) == value

    parser_env = dict(ENV, LEAN_PATH=str(compiler.parent.parent / "lib/lean"))
    proc = subprocess.Popen([str(compiler), "--run", str(helper)], cwd=CLOSURE,
                            env=parser_env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True, bufsize=1)

    def parse(path):
        proc.stdin.write(str(path) + "\n")
        proc.stdin.flush()
        result = json.loads(proc.stdout.readline())
        assert result["ok"] is True
        return result["imports"]

    graph = {}
    paths = {}
    try:
        for module, origin, source_hash, import_hash in manifest["rows"]:
            rel = module.replace(".", "/") + ".lean"
            path = Path(origins[origin]["sourceRoot"]) / rel
            data = path.read_bytes()
            assert sha(data) == source_hash, module
            if origin in references:
                assert blob_sha(data) == references[origin][rel], module
            imports = parse(path)
            assert sha(json.dumps(imports, separators=(",", ":"), ensure_ascii=False).encode()) == import_hash, module
            assert path.read_bytes() == data, module
            graph[module] = {i[0] for i in imports}
            paths[module] = path
        assert all(deps <= rows.keys() for deps in graph.values())
        roots = manifest["roots"]["primary"] + manifest["roots"]["auxiliary"]
        assert len(roots) == 15 and len(set(roots)) == 15
        reached = set()
        stack = list(roots)
        while stack:
            module = stack.pop()
            if module not in reached:
                reached.add(module)
                stack.extend(graph[module])
        assert reached == rows.keys()
        project_graph = {m: graph[m] for m, r in rows.items() if r[1] == "project"}
        for rel in subprocess.check_output(["rg", "--files", "-g", "*.lean", "-g", "!.lake/**"],
                                           cwd=REPO, text=True).splitlines():
            module = rel[:-5].replace("/", ".")
            if module not in project_graph:
                project_graph[module] = {i[0] for i in parse(REPO / rel)}
        sphere = "JainFirst.Unconditional.CrossBlock.Mass.BubbleCostSphere"
        reverse = {sphere}
        while True:
            addition = {m for m, ds in project_graph.items() if ds & reverse} - reverse
            if not addition:
                break
            reverse.update(addition)
        assert sorted(reverse) == manifest["sphereReverseConsumers"] == summary["sphereReverseConsumers"]
        proc.stdin.close()
        assert proc.wait(timeout=30) == 0
        assert proc.stderr.read() == ""
    finally:
        if proc.poll() is None:
            proc.terminate()
            proc.wait(timeout=10)
    by_origin = dict(sorted(collections.Counter(r[1] for r in rows.values()).items()))
    assert by_origin == manifest["counts"]["byOrigin"]
    assert manifest["counts"]["allReachableSourceModules"] == len(rows) == 12605
    assert manifest["counts"]["project"] == by_origin["project"] == 1881
    assert manifest["counts"]["core"] == by_origin["core"] + by_origin["lake-core"] == 2425
    assert manifest["counts"]["externalPackages"] == len(rows) - 1881 - 2425 == 8299
    for module, path in paths.items():
        assert sha(path.read_bytes()) == rows[module][2]

    plan_path = ROOT / "build/rigid-recovered-publication-plan.json"
    plan = json.loads(plan_path.read_bytes())
    immutable_plan = json.loads(git(REPO, "show", RECOVERY_COMMIT +
        ":blueprint/evidence/cylindrical-rigid-upload-recovery/plan.json"))
    assert plan == immutable_plan
    recovery_tree = tree(REPO, RECOVERY_COMMIT)
    restored_count = 0
    for file in ORIGINAL.rglob("*"):
        if file.is_file():
            value = blob_sha(file.read_bytes())
            assert recovery_tree["blueprint/evidence/cylindrical-rigid-upload-recovery/objects/" + value] == value
            assert next(e for e in plan["entries"] if e["path"] == str(file.relative_to(ORIGINAL)))["sha"] == value
            restored_count += 1
    assert restored_count == 47
    receipts = {j["module"]: j for f in (EVIDENCE / "strict").glob("*.json") for j in [json.loads(f.read_bytes())]}
    assert set(receipts) == set(roots)
    project_bindings = set()
    external_bindings = set()
    empty_logs = 0
    recorded_links = 0
    for module, receipt in receipts.items():
        assert receipt["exit_code"] == 0 and receipt["stable"] is True
        assert receipt["warningAsError"] is True and "-DwarningAsError=true" in receipt["command"]
        assert receipt["compiler_sha256"] == EXPECTED_COMPILER
        assert receipt["inputs_before"] == receipt["inputs_after"]
        source_inputs = {k[7:]: v for k, v in receipt["inputs_before"].items() if k.startswith("source:")}
        expected = {module} | {m for m in graph[module] if origins[rows[m][1]]["kind"] != "core"}
        assert set(source_inputs) == expected, module
        for imported, value in source_inputs.items():
            assert value == rows[imported][2]
            (project_bindings if rows[imported][1] == "project" else external_bindings).add(imported)
        for key, value in receipt["inputs_before"].items():
            if key.startswith("config:"):
                assert value == manifest["configurationSha256"][key[7:]]
            if key.startswith("artifact:"):
                item = key[9:]
                for dependency, producer in receipts.items():
                    if item.startswith(dependency + "."):
                        suffix = item[len(dependency):]
                        output = "/workspace/scratch/e351f6a4b9b5/build/lib/lean/" + dependency.replace(".", "/") + suffix
                        assert producer["artifacts"][output] == value
                        recorded_links += 1
        base = "/workspace/scratch/e351f6a4b9b5/build/lib/lean/" + module.replace(".", "/")
        assert set(receipt["artifacts"]) == {base + suffix for suffix in SUFFIXES}
        assert receipt["all_six_artifacts"] is True
        log = REPO / "blueprint/evidence/cylindrical-rigid/strict" / (module + ".log")
        assert sha(log.read_bytes()) == receipt["log_sha256"]
        if log.read_bytes() == b"":
            assert next(e for e in plan["entries"] if e["path"] == str(log.relative_to(REPO)))["sha"] == blob_sha(b"")
            empty_logs += 1
    assert len(project_bindings) == 46 and len(external_bindings) == 5
    assert recorded_links == 108 and empty_logs == 13
    assert git(REPO, "rev-parse", "HEAD").decode().strip() == head
    assert sha(compiler.read_bytes()) == EXPECTED_COMPILER
    assert (CLOSURE / "source-closure.json").read_bytes() == raw
    print(json.dumps({"status": "passed", "sourceHead": head, "sourceClosureSha256": sha(raw),
        "sourceSummarySha256": sha((CLOSURE / "summary.json").read_bytes()),
        "publicationPlanSha256": sha(plan_path.read_bytes()), "restoredOriginalObjects": 47,
        "historicalStrictReceipts": 15, "currentProjectDirectSourceBindings": 46,
        "currentExternalDirectSourceBindings": 5, "consistentRecordedArtifactLinks": 108,
        "canonicalEmptyLogsReconstructed": 13, "sourceModulesIndependentlyHashedAndParsed": 12605,
        "projectSourcesEqualPublishedGitBlobs": 1881, "externalSourcesEqualPinnedGitBlobs": 8299,
        "installedCoreSourcesHashed": 2425, "currentSphereReverseConsumers": len(reverse),
        "allSourceGraphEdgesAndReachabilityIndependentlyVerified": True,
        "projectProofCompilationPerformed": False, "compiledArtifactBytesRevalidated": False,
        "missingHistoricalTransitiveManifestReconstructed": False}, indent=2))


if __name__ == "__main__":
    main()
