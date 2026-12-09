#!/usr/bin/env python3
"""Refresh this contribution's explicit source-origin and public-head inventory.

This only maintains the inventory. The Lean audit independently checks actual
module ownership, public visibility, kinds, full types and recursive axioms.
It does not certify any source or promote a blueprint action.
"""

from pathlib import Path
import json
import re


def without_comments(source: str) -> str:
    out = []
    i = depth = 0
    while i < len(source):
        if source[i:i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth and source[i:i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if not depth and source[i:i + 2] == "--":
            j = source.find("\n", i)
            i = len(source) if j < 0 else j
            continue
        if not depth or source[i] == "\n":
            out.append(source[i])
        i += 1
    return "".join(out)


def main() -> None:
    repo = Path(__file__).resolve().parents[2]
    root = repo / "JainFirst/Unconditional/ContinuationActualIndexAttachment"
    prefix = "JainFirst.Unconditional.ContinuationActualIndexAttachment."
    modules = sorted(p.stem for p in root.glob("*.lean") if p.stem != "Audit")
    scopes, names = [], []
    for module in modules:
        namespace, heads = None, []
        for line in without_comments((root / (module + ".lean")).read_text()).splitlines():
            match = re.match(r"^namespace (\S+)\s*$", line)
            if match:
                assert match[1].startswith("JainFirst."), (module, line)
                namespace = match[1]
            # An inline attribute is part of the declaration header, as in
            # ``@[simp] theorem finiteHTaperedClock_apply``.  Keep that public
            # head in the required-type inventory; private headers still do
            # not match this contribution's public-head pattern.
            match = re.match(
                r"^(?:@\[[^\]\n]*\]\s*)*(?:noncomputable\s+)?"
                r"(theorem|lemma|def|structure)\s+([\w.']+)", line)
            if match:
                assert namespace, (module, line)
                kind = {"def": "definition", "structure": "inductive"}.get(match[1], "theorem")
                name = namespace + "." + match[2]
                assert name not in names, (module, name)
                names.append(name)
                heads.append((name, kind))
        assert heads, module
        scopes.append("    (`" + prefix + module + ", #[\n" + ",\n".join(
            "      (`" + name + ', "' + kind + '")' for name, kind in heads) + "])")
    audit = root / "Audit.lean"
    source = audit.read_text()
    start, end = source.index("public import "), source.index("import Lean")
    imports = "".join("public import " + prefix + m + "\nimport all " + prefix + m + "\n"
                      for m in modules)
    source = source[:start] + imports + source[end:]
    start, end = source.index("  let scopes :"), source.index("  let kindOf")
    source = (source[:start] + "  let scopes : Array (Name × Array (Name × String)) := #[\n" +
              ",\n".join(scopes) + "]\n  unless scopes.size == " + str(len(modules)) +
              ' do\n    throwError "Continuation actual index must audit exactly ' +
              str(len(modules)) + ' implementation origins"\n' + source[end:])
    source = re.sub(
        r'unless checkedPublic.size == \d+ do\n    throwError "Continuation actual index attachment must audit exactly \d+ required public heads"',
        "unless checkedPublic.size == " + str(len(names)) +
        ' do\n    throwError "Continuation actual index attachment must audit exactly ' +
        str(len(names)) + ' required public heads"', source)
    audit.write_text(source)
    manifest = repo / "ci/lean/contributions/continuation-actual-index-20261209-1d3d.json"
    data = json.loads(manifest.read_text())
    data["roots"] = [prefix + m for m in modules]
    manifest.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({"implementation_origins": len(modules), "required_public_heads": len(names)}))


if __name__ == "__main__":
    main()
