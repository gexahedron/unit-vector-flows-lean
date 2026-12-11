"""Read-only, fail-closed replay of the accepted root contribution's imports."""
import argparse
import hashlib
import json
import pathlib
import re
import subprocess

def sha256(b):
    return hashlib.sha256(b).hexdigest()

def mask_noncode(text):
    """Keep positions/newlines; ignore nested comments, strings and quoted identifiers."""
    out = list(text)
    i, depth = 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                out[i:i+2] = "  "; depth += 1; i += 2
            elif text.startswith("-/", i):
                out[i:i+2] = "  "; depth -= 1; i += 2
            else:
                if text[i] != "\n": out[i] = " "
                i += 1
        elif text.startswith("/-", i):
            out[i:i+2] = "  "; depth = 1; i += 2
        elif text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                out[i] = " "; i += 1
        elif text[i] == '"':
            out[i] = " "; i += 1
            while i < len(text):
                c = text[i]
                if c == "\\":
                    out[i] = " "; i += 1
                    if i < len(text):
                        if text[i] != "\n": out[i] = " "
                        i += 1
                    continue
                if c != "\n": out[i] = " "
                i += 1
                if c == '"': break
            else: raise AssertionError("Unclosed string")
        elif text[i] == "«":
            while i < len(text) and text[i] != "»":
                if text[i] != "\n": out[i] = " "
                i += 1
            assert i < len(text), "Unclosed quoted identifier"
            out[i] = " "; i += 1
        else:
            i += 1
    assert depth == 0, "Unclosed nested block comment"
    return "".join(out)

IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
IMPORT = re.compile(r"(?:(?:public|private|meta)\s+)*import(?:\s+(.*))?")
CLOSERS = set(("namespace section end open export universe universes variable variables "
    "noncomputable set_option attribute def theorem lemma abbrev axiom opaque "
    "instance inductive structure class syntax macro elab example initialize "
    "builtin_initialize deriving register_option local scoped unsafe protected "
    "include omit mutual partial public private meta").split())

def imports_of(content, module):
    code = mask_noncode(content.decode("utf-8-sig"))
    imports, header, after_import, keyword_count, commands = [], True, False, 0, 0
    for lineno, line in enumerate(code.splitlines(), 1):
        s = line.strip()
        if not s: continue
        words = re.findall(r"(?<![A-Za-z_0-9.])import(?![A-Za-z_0-9.])", s)
        keyword_count += len(words)
        m = IMPORT.fullmatch(s)
        if m:
            assert header, (module, lineno, "Import after body")
            tokens = (m.group(1) or "").split()
            if tokens and tokens[0] == "all": tokens = tokens[1:]
            assert tokens and all(IDENT.fullmatch(t) for t in tokens), (
                module, lineno, "Unparsed/continued/quoted import", s)
            assert not any(t in CLOSERS or t in {"all", "import", "module", "prelude"}
                           for t in tokens), (module, lineno, "Keyword in module list", s)
            imports.extend(tokens); commands += 1; after_import = True
            continue
        assert not words, (module, lineno, "Unparsed import keyword", s)
        if header and s in {"module", "prelude"}:
            after_import = False
            continue
        first = s.split()[0]
        if header and after_import and first not in CLOSERS:
            assert not all(IDENT.fullmatch(t) for t in s.split()), (
                module, lineno, "Unsupported bare import continuation", s)
        header = False
    assert keyword_count == commands, (module, "Import-keyword coverage mismatch")
    return imports, commands

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--input", required=True)
    ap.add_argument("--original-report", required=True)
    ap.add_argument("--output", required=True)
    args = ap.parse_args()
    repo = pathlib.Path(args.repo)
    def git(*xs):
        return subprocess.check_output(["git", "-C", str(repo), *xs])
    inp_bytes = pathlib.Path(args.input).read_bytes()
    inp = json.loads(inp_bytes)
    assert git("rev-parse", "HEAD").decode().strip() == inp["main"]
    def tree(ref):
        out = {}
        for record in git("ls-tree", "-rz", ref).split(b"\0"):
            if not record: continue
            meta, path = record.split(b"\t", 1)
            mode, kind, oid = meta.decode().split()
            if kind == "blob": out[path.decode()] = (mode, oid)
        return out
    mt, st = tree(inp["main"]), tree(inp["source"])
    files = {p[:-5].replace("/", "."): {"path": p, "sha": oid, "ref": inp["main"]}
             for p, (mode, oid) in mt.items() if p.endswith(".lean")}
    assert len(inp["roots"]) == len({r["module"] for r in inp["roots"]}) == 27
    for r in inp["roots"]:
        assert r["path"] == r["module"].replace(".", "/") + ".lean"
        assert st[r["path"]][1] == r["sha"], (r["module"], "Overlay differs from accepted tree")
        files[r["module"]] = {**r, "ref": inp["source"]}
    assert len(inp["modified"]) == 2 and all(m in files for m in inp["modified"])
    batch = subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    def blob(oid):
        batch.stdin.write((oid + "\n").encode()); batch.stdin.flush()
        header = batch.stdout.readline().decode().strip().split()
        assert header[:2] == [oid, "blob"], header
        b = batch.stdout.read(int(header[2]))
        assert batch.stdout.read(1) == b"\n"
        assert hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest() == oid
        return b
    seen, external, pending, total_commands = {}, set(), [r["module"] for r in inp["roots"]], 0
    while pending:
        module = pending.pop()
        if module in seen or module in external: continue
        if module not in files:
            assert module == "Lean" or module.startswith(("Mathlib.", "TauCeti.")), (
                module, "Unresolved project or unknown external import")
            external.add(module)
            continue
        r = files[module]
        b = blob(r["sha"])
        digest = sha256(b)
        if "sha256" in r: assert digest == r["sha256"], module
        deps, count = imports_of(b, module)
        total_commands += count
        seen[module] = {"path": r["path"], "blob_sha": r["sha"], "sha256": digest,
                        "imports": deps, "source_ref": r["ref"]}
        pending.extend(deps)
    batch.stdin.close(); assert batch.wait() == 0
    mismatch = [m for m, r in seen.items()
                if r["path"] not in st or st[r["path"]][1] != r["blob_sha"]]
    assert not mismatch, ("Reachable blob differs from accepted tree", mismatch)
    assert not set(inp["modified"]).intersection(seen)
    pin_paths = [p for p in ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean")
                 if p in mt or p in st]
    assert all(p in mt and p in st and mt[p] == st[p] for p in pin_paths), "Pin/config drift"
    original_bytes = pathlib.Path(args.original_report).read_bytes()
    original = json.loads(original_bytes)
    assert original["main"] == inp["main"] and original["executed_source"] == inp["source"]
    assert set(original["modules"]) == set(seen), "Repository closure differs"
    for m, r in seen.items():
        old = original["modules"][m]
        assert all(old[k] == r[k] for k in ("path", "blob_sha", "sha256", "source_ref")), m
        assert [x for x in old["imports"] if x != "all"] == r["imports"], (m, "Import edge mismatch")
    assert set(original["external_imports"]) - {"all"} == external
    graph_bytes = (json.dumps({"modules": seen, "external": sorted(external)},
                            sort_keys=True, separators=(",", ":"), ensure_ascii=False)+"\n").encode()
    result = {
        "schema": "independent-b88d-root-import-compatibility-v1", "verdict": "PASS",
        "main": inp["main"], "executed_source": inp["source"],
        "main_tree": git("rev-parse", inp["main"]+"^{tree}").decode().strip(),
        "executed_tree": git("rev-parse", inp["source"]+"^{tree}").decode().strip(),
        "overlay_count": len(inp["roots"]), "repository_modules": len(seen),
        "actual_import_commands": total_commands, "genuine_external_imports": len(external),
        "external_namespaces": {prefix:sum(m == prefix or m.startswith(prefix+".") for m in external)
                                for prefix in ("Lean", "Mathlib", "TauCeti")},
        "unknown_external_imports": [], "unparsed_imports": [],
        "modified_modules": inp["modified"], "modified_modules_reachable": [],
        "accepted_tree_blob_mismatches": [], "unchanged_pin_config_paths": pin_paths,
        "input_sha256": sha256(inp_bytes), "script_sha256": sha256(pathlib.Path(__file__).read_bytes()),
        "original_report_sha256": sha256(original_bytes), "original_report_bytes": len(original_bytes),
        "original_external_modifier_all_removed": "all" in original["external_imports"],
        "canonical_independent_graph_sha256": sha256(graph_bytes),
        "canonical_independent_graph_bytes": len(graph_bytes),
        "scope": "Repository import closure with unchanged accepted external package/toolchain boundary; not a new compiler run."
    }
    pathlib.Path(args.output).write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    main()
