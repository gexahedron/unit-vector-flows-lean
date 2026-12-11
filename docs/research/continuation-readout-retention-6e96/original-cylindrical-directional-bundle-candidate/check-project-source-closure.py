#!/usr/bin/env python3
"""Read-only exact-base source closure and source-written inventory.

This traverses every repository-owned JainFirst import of the four frozen
implementations and the prospective audit. External packages such as TauCeti
are pinned by the unchanged Lake/toolchain controls, not re-traversed here.
No Lean, lake, network, checkout, ref, index, object or cache writes occur.
Only derived records under --out are written.
"""
from __future__ import annotations
import argparse
import ast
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


def digest(b):
    return hashlib.sha256(b).hexdigest()

def blob_id(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def encoded(x):
    return (json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n").encode()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--git-repo", type=Path, required=True)
    ap.add_argument("--bundle", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    def git(*argv):
        return subprocess.check_output(["git", "-C", str(args.git_repo), *argv], env=env)
    assert git("rev-parse", BASE + "^{tree}").decode().strip() == BASE_TREE
    original_parser = git("show", BASE + ":" + PARSER_OWNER)
    assert digest(original_parser) == PARSER_SHA
    original_ast = ast.parse(original_parser.decode())
    n = next(n for n in original_ast.body if isinstance(n, ast.FunctionDef) and n.name == "project_imports")
    original_fn = "\n".join(original_parser.decode().splitlines()[n.lineno-1:n.end_lineno]) + "\n"
    assert digest(original_fn.encode()) == PARSER_FUNCTION_SHA
    script = Path(__file__).read_text()
    n = next(n for n in ast.parse(script).body if isinstance(n, ast.FunctionDef) and n.name == "project_imports")
    own_fn = "\n".join(script.splitlines()[n.lineno-1:n.end_lineno]) + "\n"
    assert own_fn == original_fn
    assert project_imports("module\n/- a /- b -/ c -/\npublic import JainFirst.A\nimport all JainFirst.B\n-- import JainFirst.Bad\ndef x := 0\nimport JainFirst.Bad") == ["JainFirst.A", "JainFirst.B"]

    paths = {}
    for item in git("ls-tree", "-rz", BASE, "--", "JainFirst").split(b"\0"):
        if not item:
            continue
        head, path = item.split(b"\t", 1)
        mode, typ, oid = head.decode().split()
        path = path.decode()
        if path.endswith(".lean"):
            assert mode == "100644" and typ == "blob"
            paths[path[:-5].replace("/", ".")] = (path, oid)
    pins = json.loads((args.bundle / "SOURCE-PINS.json").read_text())
    inventory = json.loads((args.bundle / "INVENTORY.json").read_text())
    assert pins["base"] == BASE and len(pins["sources"]) == 4
    expected_owners = inventory["owners"]
    assert expected_owners == [r["module"] for r in pins["sources"]]
    overlays = {}
    for row in pins["sources"]:
        module = row["module"]
        assert module not in paths, "Existing source collision: " + module
        p = row["logical_path"]
        b = (args.bundle / "source" / p).read_bytes()
        assert len(b) == row["bytes"] and digest(b) == row["sha256"] and blob_id(b) == row["git_blob"]
        overlays[module] = (p, b, row)
    audit_module = "JainFirst.Pairwise.NativeCylindricalOriginalDirectionalAudit"
    audit_path = audit_module.replace(".", "/") + ".lean"
    audit = (args.bundle / "source" / audit_path).read_bytes()
    assert audit_module not in paths and audit_module not in overlays

    process = subprocess.Popen(["git", "-C", str(args.git_repo), "cat-file", "--batch"], env=env,
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    assert process.stdin and process.stdout
    cache = {}
    def read_blob(oid):
        if oid in cache:
            return cache[oid]
        process.stdin.write((oid + "\n").encode()); process.stdin.flush()
        header = process.stdout.readline().decode().strip().split()
        assert len(header) == 3 and header[1] == "blob", "Missing exact blob: " + repr(header)
        actual, _, size = header
        b = process.stdout.read(int(size))
        assert process.stdout.read(1) == b"\n"
        assert actual == oid and blob_id(b) == oid
        cache[oid] = b
        return b

    rows = {}
    def visit(module):
        if module in rows:
            return
        if module in overlays:
            p, b, row = overlays[module]
            oid = row["git_blob"]; origin = "frozen-research-owner"
        elif module == audit_module:
            p = audit_path; b = audit; oid = blob_id(b); origin = "prospective-audit-owner"
        else:
            assert module in paths, "Unresolved project import: " + module
            p, oid = paths[module]; b = read_blob(oid); origin = "exact-accepted-base-inherited"
        imports = sorted(set(project_imports(b.decode("utf-8", errors="strict"))))
        rows[module] = {"module": module, "path": p, "git_blob": oid,
            "bytes": len(b), "sha256": digest(b), "origin": origin, "imports": imports}
        for child in imports:
            visit(child)
    for module in expected_owners:
        visit(module)
    implementation_set = set(rows)
    visit(audit_module)
    all_set = set(rows)
    assert all_set == implementation_set | {audit_module}
    finished, active = set(), set()
    def acyclic(module):
        if module in finished:
            return
        assert module not in active, "Import cycle: " + module
        active.add(module)
        for child in rows[module]["imports"]:
            acyclic(child)
        active.remove(module); finished.add(module)
    for module in sorted(rows):
        acyclic(module)

    # Recount the exact source-written declaration forms independently of the
    # emitted Lean audit. Generated names/counts are deliberately not predicted.
    contract_rows = []
    for module, (path, b, _) in overlays.items():
        s = b.decode()
        namespaces = re.findall(r"^namespace (\S+)$", s, re.M)
        assert len(namespaces) == 1
        namespace = namespaces[0]
        declarations = []
        for m in re.finditer(r"^(?:(private|public)\s+)?(?:(?:noncomputable|unsafe|partial)\s+)?(theorem|def|abbrev|structure|inductive|opaque|axiom)\s+(\S+)", s, re.M):
            declarations.append({"visibility": "private" if m.group(1) == "private" else "public",
                "kind": m.group(2), "name": namespace + "." + m.group(3),
                "line": s[:m.start()].count("\n") + 1})
        local_instances = [{"line": i, "text": line} for i, line in enumerate(s.splitlines(), 1)
                           if re.match(r"local instance\b", line)]
        proof_instances = [{"line": i, "text": line} for i, line in enumerate(s.splitlines(), 1)
                           if re.match(r"\s*let(?:I\s+|\s+_\s*:)", line)]
        expected = next(r for r in inventory["owner_details"] if r["module"] == module)
        assert declarations == expected["declarations"]
        assert local_instances == expected["source_local_instance_commands"]
        assert proof_instances == expected["proof_local_instance_bindings"]
        contract_rows.append({"module": module, "declarations": declarations,
            "source_local_instance_commands": local_instances,
            "proof_local_instance_bindings": proof_instances})
    all_contracts = [r for c in contract_rows for r in c["declarations"]]
    assert len(all_contracts) == 6 and all(r["kind"] == "theorem" and r["visibility"] == "public" for r in all_contracts)
    assert len({r["name"] for r in all_contracts}) == 6
    short_names = [r["name"].rsplit(".", 1)[1] for r in all_contracts]
    pattern = re.compile(r"^(?:(?:private|public)\s+)?(?:(?:noncomputable|unsafe|partial)\s+)?(?:theorem|def|abbrev|structure|inductive|opaque|axiom)\s+(?:" + "|".join(re.escape(n) for n in short_names) + r")(?:\s|$)", re.M)
    collisions = []
    for module in sorted(implementation_set - set(overlays)):
        _, oid = paths[module]
        for m in pattern.finditer(cache[oid].decode()):
            collisions.append({"module": module, "declaration_text": m.group(0)})
    assert not collisions, collisions

    # The caller was read against later main954. Recheck all its production
    # API pins at the chosen accepted base, including its bounded non-imported
    # caller locators, rather than silently assuming old-base compatibility.
    comparison = json.loads((args.bundle / "inputs" / "caller-provenance.json").read_text())
    compat = []
    for row in comparison["dependencies"]:
        p = row["path"]
        if not p.startswith("JainFirst/"):
            continue
        m = p[:-5].replace("/", ".")
        assert m in paths
        expected_path, oid = paths[m]
        b = read_blob(oid)
        assert expected_path == p and len(b) == row["bytes"] and digest(b) == row["sha256"] and oid == row["git_blob"], "Production API differs at accepted base: " + p
        compat.append({"path": p, "read_against": row["ref"], "base": BASE,
                       "bytes": len(b), "sha256": digest(b), "git_blob": oid})
    process.stdin.close()
    assert process.wait() == 0

    controls = []
    for p in ["lean-toolchain", "lake-manifest.json", "lakefile.toml",
              "tools/lean/ci.py", "tools/lean/local_ci.py", "tools/lean/lean_gate.py",
              ".github/workflows/lean-ci.yml"]:
        b = git("show", BASE + ":" + p)
        controls.append({"path": p, "bytes": len(b), "sha256": digest(b), "git_blob": blob_id(b)})
    manifest_path = args.bundle / "ci/lean/contributions/continuation-original-cylindrical-directional-20261211-6e96.json"
    manifest = json.loads(manifest_path.read_text())
    assert manifest["roots"] == expected_owners and manifest["audits"] == [audit_module]
    assert manifest["action"] == "continuation-maps--breaking-sliced-inverse" and "actions" not in manifest

    graph = b"".join(encoded(rows[m]) for m in sorted(rows))
    implementation_graph = b"".join(encoded(rows[m]) for m in sorted(implementation_set))
    direct = sorted({c for m in overlays for c in rows[m]["imports"] if c not in overlays})
    inherited = sorted(implementation_set - set(overlays))
    summary = {
        "schema": "original-cylindrical-directional-source-closure-v1",
        "status": "PASS-source-dependency-only",
        "accepted_base": BASE, "accepted_base_tree": BASE_TREE,
        "implementation_owners": len(overlays), "prospective_audit_owners": 1,
        "implementation_closure_modules": len(implementation_set),
        "inherited_modules": len(inherited),
        "with_audit_closure_modules": len(all_set),
        "implementation_graph_sha256": digest(implementation_graph),
        "graph_sha256": digest(graph), "graph_bytes": len(graph),
        "graph_file": "project-source-closure.jsonl",
        "all_original_git_blob_oids_rehashed": True,
        "all_inherited_sources_read_from_exact_base": True,
        "new_source_collision": False, "declaration_short_name_collision_in_inherited_closure": False,
        "cycles": False, "unresolved_project_imports": [],
        "all_four_frozen_source_hashes_unchanged": True,
        "direct_inherited_dependencies": [rows[m] for m in direct],
        "new_caller_production_pin_compatibility": compat,
        "source_written_inventory": inventory["source_written"],
        "generated_declaration_count": None, "actual_audit_executed": False,
        "import_parser": {"owner": PARSER_OWNER, "sha256": PARSER_SHA,
            "function_sha256": PARSER_FUNCTION_SHA, "exact_accepted_function": True},
        "production_controls": controls,
        "external_packages": "Not traversed: TauCeti/Mathlib/Lean and other external sources remain pinned by Lake/toolchain metadata.",
        "no_lean_lake_compiler_cache_or_git_mutation": True,
        "no_compiler_or_mathematical_acceptance_claim": True,
    }
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "project-source-closure.jsonl").write_bytes(graph)
    (args.out / "dependency-summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n")
    (args.out / "independent-source-census.json").write_text(json.dumps(contract_rows, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({k: summary[k] for k in ["status", "implementation_closure_modules", "inherited_modules",
        "with_audit_closure_modules", "graph_sha256", "graph_bytes", "source_written_inventory"]}, sort_keys=True))

if __name__ == "__main__":
    main()
