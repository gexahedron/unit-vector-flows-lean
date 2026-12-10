#!/usr/bin/env python3
"""Prepare a reviewed adoption candidate outside every active source/manifest path.

This performs source-level checks only; it never runs Lean or changes a checkout.
"""
from __future__ import annotations
import ast
from collections import Counter
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
REPO = Path("/workspace/scratch/aa863d75ef25/recovered-repo")
BASE = "193c60d08219743fc2ba860c5f354a3ea880b15f"
PEER = "d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231"
PREFIX = "JainFirst.Unconditional.RelativeIdentityRegularity."
SPEC = "ci/lean/contributions/relative-identity-regularity-20261210-aa86.json"
INVENTORY = "docs/validation/relative-identity-aa86/public-inventory.json"
AUDIT = PREFIX.replace(".", "/") + "Audit.lean"
VERIFIER = "docs/validation/relative-identity-aa86/verify_identity_evidence.py"
ADDED = [
    PREFIX + "ReferenceGeometry",
    PREFIX + "ReferenceAdoption",
    PREFIX + "SelectedIdentityAdoption",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment",
]
KINDS = {"theorem": 97, "definition": 29, "inductive": 3, "constructor": 3}
DECLARATION_RENAMES = {
    "Adoption173": "Adoption",
    "NativeSectionChosen173": "NativeSectionChosen",
    "genericChosen173": "genericChosen",
    "zeroNeckChord173": "zeroNeckChord",
    "zeroNeckOrdinaryStrip173": "zeroNeckOrdinaryStrip",
    "zeroChosen173": "zeroChosen",
    "exists_identityCompatibleChosen173": "exists_identityCompatibleChosen",
    "exists_startingProfileRegular173": "exists_startingProfileRegular",
    "exists_retainedStageChoice173": "exists_retainedStageChoice",
    "select_retainedStageSection173": "select_retainedStageSection",
    "selectedSection173_identity_stateDerivative": "selectedSection_identity_stateDerivative",
}

def require(test, message):
    if not test:
        raise ValueError(message)

def git_bytes(ref, path):
    return subprocess.check_output(
        ["git", "--no-optional-locks", "-C", str(REPO), "show", ref + ":" + path])

def digest(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def read_baseline(path):
    return (ROOT / "baseline" / path).read_bytes()

def write_candidate(path, data):
    target = ROOT / "candidate" / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data if isinstance(data, bytes) else data.encode())

# Reuse the existing source lexer unchanged, without importing its CLI.
helper_source = git_bytes(BASE, "tools/lean/continuation_limit_uniqueness_audit_268b.py").decode()
lexer = next(n for n in ast.parse(helper_source).body
             if isinstance(n, ast.FunctionDef) and n.name == "strip_comments_and_strings")
scope = {"require": require}
exec(compile(ast.Module(body=[lexer], type_ignores=[]), "<existing-source-lexer>", "exec"), scope)
strip_comments_and_strings = scope["strip_comments_and_strings"]

def normalize_reviewed_source(path, text):
    for stem in ("ReferenceGeometry", "ReferenceAdoption", "SelectedIdentityAdoption"):
        path = path.replace("/" + stem + "173.lean", "/" + stem + ".lean")
        text = text.replace(PREFIX + stem + "173", PREFIX + stem)
    for old, new in DECLARATION_RENAMES.items():
        text = text.replace(old, new)
    text = text.replace("open Floer Floer.V4 Analysis NativeInterface.V2 Pairwise",
                        "open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise")
    text = text.replace("  Pairwise.NativeRelativeContinuationMoving",
                        "  JainFirst.Pairwise.NativeRelativeContinuationMoving")
    return path, text

# Reconstruct the reviewed five-file patch and compare its program tokens after
# only the recorded module/declaration/namespace normalization. New explanatory
# comments do not alter these checks; quoted source literals are checked too.
reviewed_patch = (ROOT / "source-adoption-candidate.patch").read_bytes()
require(digest(reviewed_patch) ==
        "7e16b5fb5961c104870238f154b9f8b83e0122c795319b7bd39503a1a5dc54e4",
        "Wrong independently reviewed source patch")
reviewed_normalization_checks = []
for segment in re.split(r"(?=^diff --git )", reviewed_patch.decode(), flags=re.M):
    if not segment.startswith("diff --git "):
        continue
    lines = segment.splitlines(keepends=True)
    path = re.match(r"diff --git a/(.+) b/(.+)\n", lines[0])[2]
    source_path = ROOT / "baseline" / path
    original = source_path.read_text().splitlines(keepends=True) if source_path.exists() else []
    position, output, index = 0, [], 0
    while index < len(lines):
        match = re.match(r"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", lines[index])
        if not match:
            index += 1
            continue
        start = max(0, int(match[1]) - 1)
        output.extend(original[position:start])
        position = start
        index += 1
        while index < len(lines) and not lines[index].startswith("@@ "):
            line = lines[index]
            if line[:1] in (" ", "-"):
                require(position < len(original) and original[position] == line[1:],
                        "Reviewed patch context mismatch: " + path)
                position += 1
            if line[:1] in (" ", "+"):
                output.append(line[1:])
            index += 1
    output.extend(original[position:])
    normalized_path, normalized = normalize_reviewed_source(path, "".join(output))
    current = (ROOT / "candidate" / normalized_path).read_text()
    tokens = lambda s: re.sub(r"\s+", " ", strip_comments_and_strings(s)).strip()
    require(tokens(normalized) == tokens(current),
            "Program tokens changed beyond reviewed normalization: " + normalized_path)
    literals = lambda s: re.findall(r'"(?:\\.|[^"\\])*"', s)
    require(literals(normalized) == literals(current),
            "Quoted source literal changed: " + normalized_path)
    reviewed_normalization_checks.append(normalized_path)
require(len(reviewed_normalization_checks) == 5, "Incomplete reviewed source normalization")

def public_heads(owner, text):
    stack, result = [], []
    source = strip_comments_and_strings(text)
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|partial)\b", source),
            "Prohibited source token: " + owner)
    for line in source.splitlines():
        match = re.match(r"\s*(namespace|section)\b(?:\s+([\w.]+))?", line)
        if match:
            stack.append((match[1], match[2] or ""))
            continue
        if re.match(r"\s*end(?:\s|$)", line):
            require(bool(stack), "Unmatched end: " + owner)
            stack.pop()
            continue
        match = re.match(r"\s*(?:@\[[^\]]+\]\s*)*"
                         r"(?:(public|protected|noncomputable|nonrec)\s+)*"
                         r"(def|theorem|structure)\s+([\w.]+)", line)
        if match:
            name = ".".join(n for kind, n in stack if kind == "namespace") + "." + match[3]
            kind = {"def": "definition", "theorem": "theorem", "structure": "inductive"}[match[2]]
            result.append({"name": name, "module": owner, "kind": kind})
            if kind == "inductive":
                result.append({"name": name + ".mk", "module": owner, "kind": "constructor"})
    require(not stack, "Unclosed named source scope: " + owner)
    require(len({r["name"] for r in result}) == len(result), "Duplicate source head")
    return result

inventory = json.loads(read_baseline(INVENTORY))
manifest = json.loads(read_baseline(SPEC))
require(len(inventory["origins"]) == len(manifest["roots"]) == 19, "Wrong baseline origins")
require(len(inventory["required_public"]) == 105, "Wrong baseline public count")
require(len(inventory["expanded_definitions"]) == 23, "Wrong baseline body count")
require(set(manifest["roots"]).isdisjoint(ADDED), "New module name already owned")
for module in ADDED[:3]:
    path = module.replace(".", "/") + ".lean"
    for ref in (BASE, PEER):
        result = subprocess.check_output(
            ["git", "--no-optional-locks", "-C", str(REPO), "ls-tree", ref, "--", path])
        require(not result, "Semantic module name occupied at " + ref + ": " + path)

source_bytes = {}
baseline_hash_updates = []
for row in inventory["origins"]:
    data = git_bytes(BASE, row["path"])
    source_bytes[row["module"]] = data
    if row["sha256"] != digest(data):
        baseline_hash_updates.append({"module": row["module"], "old": row["sha256"], "new": digest(data)})
    row["sha256"] = digest(data)
    expected = [r for r in inventory["required_public"] if r["module"] == row["module"]]
    require(public_heads(row["module"], data.decode()) == expected, "Baseline public head drift")

added_heads = []
for owner in ADDED:
    path = owner.replace(".", "/") + ".lean"
    data = (ROOT / "candidate" / path).read_bytes()
    source_bytes[owner] = data
    inventory["origins"].append({"module": owner, "path": path, "sha256": digest(data)})
    added_heads.extend(public_heads(owner, data.decode()))
require(len(added_heads) == 27, "Expected 24 new and three retained peer public heads")
existing_peer = {
    "JainFirst.Pairwise.NativeRelativeContinuationSection.exists_movingRelative_nativeContinuationSection",
    "JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingNativeSectionAt",
    "JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_retainedMovingRelative_nativeContinuationSection",
}
require(existing_peer <= {r["name"] for r in added_heads}, "Missing old peer contract")
inventory["required_public"].extend(added_heads)
inventory["expanded_definitions"].extend(r["name"] for r in added_heads if r["kind"] == "definition")
manifest["roots"].extend(ADDED)
require(len(inventory["origins"]) == len(manifest["roots"]) == 24, "Wrong new origin count")
require(len(inventory["required_public"]) == 132, "Wrong new public count")
require(len(inventory["expanded_definitions"]) == 29, "Wrong new expanded body count")
require(dict(Counter(r["kind"] for r in inventory["required_public"])) == KINDS,
        "Wrong reviewed declaration kinds")

# Exact old theorem statement bytes and old native predicate bytes are retained.
def theorem_statement(text, name):
    begin = text.index("theorem " + name)
    end = text.index(":= by", begin)
    return text[begin:end]

old_types = []
for owner, name in [
    (ADDED[3], "exists_movingRelative_nativeContinuationSection"),
    (ADDED[4], "exists_retainedMovingRelative_nativeContinuationSection"),
]:
    path = owner.replace(".", "/") + ".lean"
    original = read_baseline(path).decode()
    candidate = source_bytes[owner].decode()
    require(theorem_statement(original, name) == theorem_statement(candidate, name),
            "Original peer theorem statement changed: " + name)
    old_types.append(name)
selected_path = ADDED[4].replace(".", "/") + ".lean"
old_selected = read_baseline(selected_path).decode()
new_selected = source_bytes[ADDED[4]].decode()
def native_predicate(text):
    begin = text.index("def RetainedMovingNativeSectionAt")
    end = text.index("\n/-- Construct the actual selected moving section", begin)
    return text[begin:end]
require(native_predicate(old_selected) == native_predicate(new_selected),
        "Original nine-property native predicate changed")

# Keep the exhaustive audit engine unchanged; alter only roots, public inventory,
# expanded-body inventory and exact expected counts.
audit = read_baseline(AUDIT).decode()
owners = manifest["roots"]
preamble = "module\n\n" + "\n".join("public import " + m for m in owners) + "\n"
preamble += "\n".join("import all " + m for m in owners) + "\nimport Lean"
audit = preamble + audit.split("import Lean", 1)[1]
def replace_array(text, begin, end, rows):
    start = text.index(begin)
    stop = text.index(end, start) + len(end)
    return text[:start] + begin + "\n" + ",\n".join(rows) + end + text[stop:]
audit = replace_array(audit, "  let owners : Array Name := #[", "]",
                      ["    `" + m for m in owners])
audit = replace_array(audit, "  let required : Array (Name × Name × String) := #[", "]",
    ['    (`' + r["name"] + ', `' + r["module"] + ', "' + r["kind"] + '")'
     for r in inventory["required_public"]])
audit = audit.replace("owners.size == 19 && required.size == 105",
                      "owners.size == 24 && required.size == 132")
audit = audit.replace("expected 19 origins and 105 public heads",
                      "expected 24 origins and 132 public heads")
audit = replace_array(audit, "  let contractDefinitions : Array Name := #[", "]",
                      ["    `" + n for n in inventory["expanded_definitions"]])
audit = audit.replace("contractDefinitions.size == 23", "contractDefinitions.size == 29")
audit = audit.replace("expected 23 definitions", "expected 29 definitions")
write_candidate(AUDIT, audit)
write_candidate(SPEC, json.dumps(manifest, indent=2) + "\n")
write_candidate(INVENTORY, json.dumps(inventory, indent=2) + "\n")

# This lane-specific verifier has hardcoded reviewed counts. No common controller,
# source/receipt check, axiom check or compiler command rule is changed.
verifier = read_baseline(VERIFIER).decode()
verifier = verifier.replace(
    '{"theorem": 78, "definition": 23, "inductive": 2, "constructor": 2}',
    '{"theorem": 97, "definition": 29, "inductive": 3, "constructor": 3}')
for old, new in [
    ("== 19", "== 24"), ('"origins": 19', '"origins": 24'),
    ("Expected nineteen roots", "Expected twenty-four roots"),
    ("== 105", "== 132"), ('"required_public": 105', '"required_public": 132'),
    ("Expected 105 distinct", "Expected 132 distinct"),
    ("== 23", "== 29"), ('"expanded_definitions": 23', '"expanded_definitions": 29'),
    ("Expected 23 distinct", "Expected 29 distinct"),
]:
    verifier = verifier.replace(old, new)
ast.parse(verifier)
write_candidate(VERIFIER, verifier)

# Static cycle check on all 19 identity roots, all eleven peer roots and the
# three new roots. The external sources were not changed by this candidate.
graph = {}
for module, data in source_bytes.items():
    graph[module] = re.findall(r"^(?:public )?import (?:all )?(\S+)", data.decode(), re.M)
peer_imports = json.loads((ROOT / "peer-imports.json").read_text())
for row in peer_imports["origins"]:
    graph.setdefault(row["module"], row["imports"])
active, done, order = [], set(), []
def visit(module):
    require(module not in active, "Static import cycle: " + " -> ".join(active + [module]))
    if module in done:
        return
    active.append(module)
    for target in graph[module]:
        if target in graph:
            visit(target)
    active.pop()
    done.add(module)
    order.append(module)
for module in graph:
    visit(module)

# A combined patch applies to 193c merged with d053; it is never applied here.
paths = sorted(p.relative_to(ROOT / "candidate").as_posix()
               for p in (ROOT / "candidate").rglob("*") if p.is_file())
patch = []
file_rows = []
for path in paths:
    target = (ROOT / "candidate" / path).read_bytes()
    old_path = ROOT / "baseline" / path
    old = old_path.read_bytes() if old_path.exists() else b""
    is_new = not old_path.exists()
    patch.append("diff --git a/" + path + " b/" + path + "\n")
    if is_new:
        patch.append("new file mode 100644\n")
    patch.extend(difflib.unified_diff(old.decode().splitlines(keepends=True),
        target.decode().splitlines(keepends=True),
        fromfile="/dev/null" if is_new else "a/" + path, tofile="b/" + path))
    file_rows.append({"path": path, "bytes": len(target), "sha256": digest(target),
                      "git_blob": blob(target), "new": is_new})
patch_text = "".join(patch)
(ROOT / "integration-candidate.patch").write_text(patch_text)
delta = {
    "status": "prepared-source-candidate-not-compiler-acceptance",
    "identity_base": BASE, "moving_section_base": PEER,
    "original_handoff": "61256cf4c587cfba05628fc5ee1ff358a7de44ae",
    "original_patch_blob": "db569c5481c64721289b0f7a562e9b881863acce",
    "renames": {PREFIX + n + "173": PREFIX + n
                for n in ("ReferenceGeometry", "ReferenceAdoption", "SelectedIdentityAdoption")},
    "old_peer_existing_names_unchanged": True,
    "new_declaration_renames": DECLARATION_RENAMES,
    "reviewed_source_normalization_checks": reviewed_normalization_checks,
    "old_peer_theorem_statement_bytes_unchanged": old_types,
    "old_nine_property_predicate_bytes_unchanged": True,
    "active_checkouts_modified": False,
    "compiler_invoked": False,
    "origins": 24, "required_public": 132, "expanded_definitions": 29,
    "public_kinds": KINDS,
    "new_public": [r for r in added_heads if r["name"] not in existing_peer],
    "retained_peer_public": [r for r in added_heads if r["name"] in existing_peer],
    "new_expanded_definitions": [r["name"] for r in added_heads
                               if r["kind"] == "definition" and r["name"] not in existing_peer],
    "retained_peer_expanded_definition":
        "JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingNativeSectionAt",
    "baseline_source_hashes_refreshed": baseline_hash_updates,
    "static_import_graph": graph,
    "static_topological_order": order,
    "patch_sha256": digest(patch_text.encode()),
    "files": file_rows,
}
(ROOT / "integration-plan.json").write_text(json.dumps(delta, indent=2) + "\n")
print(json.dumps({k: delta[k] for k in (
    "status", "origins", "required_public", "expanded_definitions", "public_kinds",
    "baseline_source_hashes_refreshed", "patch_sha256")}, indent=2))
