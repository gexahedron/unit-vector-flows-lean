#!/usr/bin/env python3
"""Read-only project-source closure for the frozen initial-readout sources.

No Lean, lake, network, worktree, ref, index, Git-object or cache write occurs.
Only derived records under --out are written. This is source dependency
evidence, not compiler acceptance or a generated-declaration audit.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from types import SimpleNamespace

BASE = "5ceb6c9142e135eea4224b002142c639a39c1206"
BASE_TREE = "eb9bf51e66a11ca875727f281a661ea73103bd29"
PARSER_OWNER = "tools/lean/disc_scale_frames_cache_export_2b0b.py"
PARSER_SHA = "659e1508b05839d256b912ad46410504912d8f8c17a0269fd15721eb63670919"
PARSER_FUNCTION_SHA = "49b874963f4280cace266d495e4517e264869f4f9a85c9f34e92eff943ed5d9c"
# The same MODULE grammar as exact base tools/lean/ci.py (8acf5bb0).
ci = SimpleNamespace(MODULE=re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*"))

def project_imports(source: str) -> list[str]:
    """Read only Lean's import header, respecting nested block and line comments."""
    depth = 0
    result = []
    for line in source.splitlines():
        plain, position = [], 0
        while position < len(line):
            markers = [(line.find(token, position), token) for token in ("/-", "-/", "--")]
            markers = [(p, token) for p, token in markers if p >= 0]
            if not markers:
                if depth == 0:
                    plain.append(line[position:])
                break
            offset, token = min(markers)
            if depth == 0:
                plain.append(line[position:offset])
            if token == "/-":
                if depth == 0:
                    plain.append(" ")
                depth += 1
            elif token == "-/" and depth:
                depth -= 1
                if depth == 0:
                    plain.append(" ")
            elif token == "--" and depth == 0:
                break
            position = offset + len(token)
        text = "".join(plain).strip()
        if not text or text in ("module", "prelude"):
            continue
        match = re.fullmatch(r"(?:public\s+|private\s+)?import\s+(?:all\s+)?(.+)", text)
        if not match:
            break
        for module in match.group(1).split():
            if module == "JainFirst" or module.startswith("JainFirst."):
                if not ci.MODULE.fullmatch(module):
                    raise ValueError(f"Unsupported project import syntax: {text}")
                result.append(module)
    return result

def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def blob_id(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def encoded(value) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n").encode()

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--git-repo", type=Path, required=True)
    ap.add_argument("--bundle", type=Path, required=True)
    ap.add_argument("--adoption", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    def git(*a: str) -> bytes:
        return subprocess.check_output(["git", "-C", str(args.git_repo), *a], env=env)
    assert git("rev-parse", BASE + "^{tree}").decode().strip() == BASE_TREE
    original_parser = git("show", BASE + ":" + PARSER_OWNER)
    assert digest(original_parser) == PARSER_SHA
    import ast
    parsed = ast.parse(original_parser.decode())
    node = next(n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name == "project_imports")
    function = "\n".join(original_parser.decode().splitlines()[node.lineno - 1:node.end_lineno]) + "\n"
    assert digest(function.encode()) == PARSER_FUNCTION_SHA
    own_source = Path(__file__).read_text()
    own_ast = ast.parse(own_source)
    own_node = next(n for n in own_ast.body if isinstance(n, ast.FunctionDef) and n.name == "project_imports")
    own_function = "\n".join(own_source.splitlines()[own_node.lineno - 1:own_node.end_lineno]) + "\n"
    assert own_function == function
    # A bounded parser fixture covers the syntax used in this exact bundle.
    assert project_imports("module\n/- outer /- nested -/ comment -/\npublic import JainFirst.A\nimport all JainFirst.B\n-- import JainFirst.Bad\ndef x := 0\nimport JainFirst.Bad") == ["JainFirst.A", "JainFirst.B"]

    paths = {}
    for item in git("ls-tree", "-rz", BASE, "--", "JainFirst").split(b"\0"):
        if not item: continue
        head, path = item.split(b"\t", 1)
        mode, typ, oid = head.decode().split()
        p = path.decode()
        if p.endswith(".lean"):
            assert mode == "100644" and typ == "blob"
            paths[p[:-5].replace("/", ".")] = (p, oid)
    reg = json.loads((args.bundle / "SOURCE-REGISTRY.json").read_text())
    assert reg["base"]["sha"] == BASE and reg["base"]["tree"] == BASE_TREE and len(reg["sources"]) == 9
    overlays = {}
    for row in reg["sources"]:
        module = row["logical_module"]
        assert module not in paths
        p = module.replace(".", "/") + ".lean"
        b = (args.bundle / p).read_bytes()
        assert len(b) == row["bytes"] and digest(b) == row["sha256"] and blob_id(b) == row["git_blob"]
        overlays[module] = (p, b, row)
    adoption_module = "JainFirst.Unconditional.ContinuationClassLocalConstancy.InitialReadoutConsumer"
    adoption = args.adoption.read_bytes()
    assert len(adoption) == 5984 and digest(adoption) == "cc3d1b3dd9d8f98ecc627273bb2651dab0b99874fca443bf9d74efde703e8237"
    assert adoption_module not in paths and adoption_module not in overlays

    process = subprocess.Popen(["git", "-C", str(args.git_repo), "cat-file", "--batch"], env=env,
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    assert process.stdin and process.stdout
    cache = {}
    def read_blob(oid):
        if oid in cache: return cache[oid]
        process.stdin.write((oid + "\n").encode()); process.stdin.flush()
        header = process.stdout.readline().decode().strip().split()
        if len(header) != 3 or header[1] != "blob":
            raise RuntimeError("Missing immutable blob: " + oid + " / " + repr(header))
        actual, _, size = header
        b = process.stdout.read(int(size))
        assert process.stdout.read(1) == b"\n"
        assert actual == oid and blob_id(b) == oid
        cache[oid] = b
        return b

    rows = {}
    def visit(module):
        if module in rows: return
        if module in overlays:
            p, b, regrow = overlays[module]
            oid = regrow["git_blob"]; origin = "frozen-research-owner"
        elif module == adoption_module:
            p = module.replace(".", "/") + ".lean"; b = adoption
            oid = blob_id(b); origin = "separate-prospective-adoption-owner"
        else:
            if module not in paths: raise RuntimeError("Unresolved project import: " + module)
            p, oid = paths[module]; b = read_blob(oid); origin = "exact-base-inherited"
        imports = sorted(set(project_imports(b.decode("utf-8", errors="strict"))))
        rows[module] = {"module": module, "path": p, "git_blob": oid,
                        "bytes": len(b), "sha256": digest(b), "origin": origin, "imports": imports}
        for child in imports: visit(child)
    for m in sorted(overlays): visit(m)
    core_modules = set(rows)
    visit(adoption_module)
    combined_modules = set(rows)
    # Detect a genuine project import cycle, not merely repeated edges.
    finished, active = set(), set()
    def cycle(m):
        if m in finished: return
        assert m not in active, "Project import cycle: " + m
        active.add(m)
        for d in rows[m]["imports"]: cycle(d)
        active.remove(m); finished.add(m)
    for m in sorted(rows): cycle(m)
    process.stdin.close()
    assert process.wait() == 0

    args.out.mkdir(parents=True, exist_ok=True)
    graph = b"".join(encoded(rows[m]) for m in sorted(rows))
    (args.out / "project-source-closure.jsonl").write_bytes(graph)
    core_graph = b"".join(encoded(rows[m]) for m in sorted(core_modules))
    inherited = sorted(m for m in core_modules if m not in overlays)
    adoption_added = sorted(combined_modules - core_modules)
    direct = sorted({d for m in overlays for d in rows[m]["imports"] if d not in overlays})
    contracts = []
    for module, (_, b, _) in sorted(overlays.items()):
        s = b.decode()
        declarations = [{"visibility": "private" if m.group(1) else "public",
                         "kind": m.group(2), "name": m.group(3),
                         "line": s[:m.start()].count("\n") + 1}
                        for m in re.finditer(r"^(private\s+)?(theorem|def)\s+(\S+)", s, re.M)]
        instances = [{"line": i, "text": line.strip()} for i, line in enumerate(s.splitlines(), 1)
                     if re.match(r"local\s+instance\b", line)]
        lets = [{"line": i, "text": line.strip()} for i, line in enumerate(s.splitlines(), 1)
                if re.match(r"\s*let(?:I\s+|\s+_\s*:)", line)]
        contracts.append({"module": module, "declarations": declarations,
                          "source_local_instance_commands": instances, "proof_local_let_instance_bindings": lets})
    counts = {"public_theorems": sum(d["visibility"] == "public" and d["kind"] == "theorem" for c in contracts for d in c["declarations"]),
              "public_definitions": sum(d["visibility"] == "public" and d["kind"] == "def" for c in contracts for d in c["declarations"]),
              "private_helpers": sum(d["visibility"] == "private" for c in contracts for d in c["declarations"]),
              "source_local_instance_commands": sum(len(c["source_local_instance_commands"]) for c in contracts),
              "proof_local_let_instance_bindings": sum(len(c["proof_local_let_instance_bindings"]) for c in contracts)}
    assert counts == {"public_theorems": 36, "public_definitions": 10, "private_helpers": 5,
                      "source_local_instance_commands": 38, "proof_local_let_instance_bindings": 76}, counts
    public_names = [d["name"] for c in contracts for d in c["declarations"] if d["visibility"] == "public"]
    assert len(public_names) == len(set(public_names))
    # Every imported base module is checked independently; names are in the
    # single NativeSelectedContinuationRegularity namespace for the nine owners.
    collisions = []
    pattern = re.compile(r"^(?:private\s+)?(?:theorem|def)\s+(" + "|".join(re.escape(n) for n in public_names) + r")(?:\s|$)", re.M)
    for m in sorted(combined_modules - set(overlays) - {adoption_module}):
        _, oid = paths[m]
        for found in pattern.finditer(cache[oid].decode()):
            collisions.append({"module": m, "name": found.group(1)})
    assert not collisions, collisions

    (args.out / "source-written-inventory.json").write_bytes(encoded({
        "schema": "initial-readout-source-written-inventory-v1", "core_owner_count": 9,
        "counts": counts, "owners": contracts,
        "generated_declaration_count": None, "compiler_audit_executed": False,
        "proposed_audit_scope": "46 public heads, all 10 public definition bodies, all 5 private helpers, and every actual generated owner-origin declaration; enumerate actual module origins during the fresh audit."}))
    controls = []
    for path in ["lean-toolchain", "lake-manifest.json", "lakefile.toml", "tools/lean/ci.py",
                 "tools/lean/local_ci.py", "tools/lean/lean_gate.py", ".github/workflows/lean-ci.yml"]:
        b = git("show", BASE + ":" + path)
        controls.append({"path": path, "bytes": len(b), "sha256": digest(b), "git_blob": blob_id(b)})
    summary = {
        "schema": "initial-readout-source-closure-v1", "source_only": True,
        "base": BASE, "base_tree": BASE_TREE, "core_owners": 9,
        "core_project_module_count": len(core_modules),
        "core_inherited_module_count": len(inherited), "core_graph_sha256": digest(core_graph),
        "combined_with_adoption_module_count": len(combined_modules),
        "combined_graph_sha256": digest(graph), "combined_graph_bytes": len(graph),
        "combined_graph_file": "project-source-closure.jsonl",
        "adoption_additional_modules": adoption_added,
        "direct_inherited_dependencies": [rows[m] for m in direct],
        "new_source_collision_with_base": False, "cycles": False, "unresolved_project_imports": [],
        "source_written_counts": counts, "all_original_blob_oids_rehashed": True,
        "all_inherited_sources_read_from_exact_base": True,
        "external_dependency_closure": "Not traversed; exact package/toolchain metadata pinned below.",
        "production_controls": controls,
        "import_parser": {"owner": PARSER_OWNER, "sha256": PARSER_SHA,
                          "function_sha256": PARSER_FUNCTION_SHA,
                          "function_body_exact": True},
        "no_lean_lake_compiler_or_cache_execution": True, "no_git_mutation": True,
        "no_compiler_acceptance_claim": True,
    }
    (args.out / "dependency-summary.json").write_bytes(encoded(summary))
    print(json.dumps({k: summary[k] for k in ["core_project_module_count","core_inherited_module_count",
          "combined_with_adoption_module_count","combined_graph_sha256","combined_graph_bytes","source_written_counts"]}, sort_keys=True))

if __name__ == "__main__":
    main()
