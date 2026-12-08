#!/usr/bin/env python3
"""Derive a fixed S2 project-header closure and compare pinned local Git checkouts.

This program has no network client and performs no Git mutation, Lean invocation,
proof acceptance, blueprint promotion, or external publication. Its only writes
are new local JSON files under the separately supplied, initially absent report
directory. Final fresh integration CI and external evidence review remain required.
"""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, re, stat, subprocess

REPO = "gexahedron/unit-vector-flows-lean"
PROOF = "890379ceab7bd9013f77a38ec42615c137fe38ae"
PROOF_TREE = "d3181cfe77f35230180419872c2d57fdba464643"
ACTION = "ordinary-low-dimensional-compactification--trine-compactness-selection"
PACKAGE = "JainFirst/Unconditional/NativeTrineCompactnessSelection/"
REUSED_HELPER_GIT_BLOB = "b0b9821bf9477863feed98d6076ea7b01e51374a"
REUSED_HELPER_SHA256 = "a9f17c7cd13006caaa0f52de52a313ad9b27e616af7ee7a895cac911dd687d38"
# The utility block and imports() below are copied byte-for-byte from that helper.
OWNED = {
    "JainFirst/Unconditional/NativeTrineCompactnessSelection/Caps.lean": {
        "sha256": "c8f0db293a44441f36680d778311db1231fb88168c854a2b1b53a3c2b3ce3c87",
        "gitBlobSha": "101d080eb1c683d817e02504905fd1dea5ab93a9",
        "mode": "100644",
        "bytes": 3374
    },
    "JainFirst/Unconditional/NativeTrineCompactnessSelection/Selection.lean": {
        "sha256": "6b23a59555ee0ef65ad1e6ba2c62190f22476698b673ac809dee26126d1d7880",
        "gitBlobSha": "0e64693c2c96c167385369410661b123e42a566f",
        "mode": "100644",
        "bytes": 7735
    },
    "JainFirst/Unconditional/NativeTrineCompactnessSelection/Consumers.lean": {
        "sha256": "b1b14eeda2927c94856618ac44c34ff4fdccec89b48dae35c8f0a7d4d01f842a",
        "gitBlobSha": "0bd578b50dd45666b568412f1dd076713c7aecf4",
        "mode": "100644",
        "bytes": 6173
    },
    "JainFirst/Unconditional/NativeTrineCompactnessSelection/Audit.lean": {
        "sha256": "f86d98ea49797df6e78b5356dc0aaa1c2db776ddc0a7a6d98acf4cc5d43e6fc9",
        "gitBlobSha": "0e807935e680689a1f6560e2ef14a907b1dbc298",
        "mode": "100644",
        "bytes": 12197
    },
    "JainFirst/Unconditional/NativeTrineCompactnessSelection/Check.lean": {
        "sha256": "ad6cdd9b4be28a47f847920560d244c198a0905c7f589aaa84ba97d95f20549f",
        "gitBlobSha": "9f5c1d2f74d4605f0c6e528172917cca184e38b3",
        "mode": "100644",
        "bytes": 5203
    }
}
CONFIG = {
    "lean-toolchain": {
        "sha256": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
        "gitBlobSha": "00f848359b1cdaf7c12cd6b7acc5b4364752e154",
        "mode": "100644",
        "bytes": 25
    },
    "lakefile.toml": {
        "sha256": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
        "gitBlobSha": "8ca984471b85e5b56644f7aa12d55f988beb7f58",
        "mode": "100644",
        "bytes": 342
    },
    "lake-manifest.json": {
        "sha256": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
        "gitBlobSha": "91cb985e775b02a98ea5f72c4c696893702c6e03",
        "mode": "100644",
        "bytes": 3474
    }
}
ROOTS = (
    "JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps",
    "JainFirst.Unconditional.NativeTrineCompactnessSelection.Selection",
    "JainFirst.Unconditional.NativeTrineCompactnessSelection.Consumers",
    "JainFirst.Unconditional.NativeTrineCompactnessSelection.Audit",
    "JainFirst.Unconditional.NativeTrineCompactnessSelection.Check",
)

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def canonical(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()

def js(data):
    def pairs(rows):
        result = {}
        for key, value in rows:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=pairs)

def safe(root, name):
    q = PurePosixPath(name)
    require(str(q) == name and not q.is_absolute() and q.parts and
            not any(p in (".", "..", ".git") for p in q.parts) and
            "\\" not in name and all(ord(c) >= 32 for c in name), "Unsafe path: " + name)
    target = root / name
    for parent in (target, *target.parents):
        if parent == root:
            break
        require(not parent.is_symlink(), "Symlink path: " + name)
    require(target.resolve().is_relative_to(root.resolve()), "Escaping path: " + name)
    return target

def write(root, name, data):
    p = safe(root, name)
    require(not p.exists(), "Output already exists: " + name)
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open("xb") as stream:
        stream.write(data)

def dump(root, name, value):
    data = canonical(value)
    write(root, name, data)
    return sha(data)

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], timeout=120)

def tree(root, commit, expected_tree):
    require(git(root, "rev-parse", "HEAD").decode().strip() == commit, "Checkout commit mismatch")
    require(git(root, "rev-parse", commit + "^{tree}").decode().strip() == expected_tree,
            "Checkout tree mismatch")
    files = {}
    for raw in git(root, "ls-tree", "-r", "-z", "--full-tree", commit).split(b"\0"):
        if not raw:
            continue
        head, name = raw.split(b"\t", 1)
        mode, kind, oid = head.decode().split()
        name = name.decode("utf-8")
        safe(root, name)
        require(mode in ("100644", "100755") and kind == "blob" and
                re.fullmatch("[0-9a-f]{40}", oid), "Non-regular Git entry: " + name)
        require(name not in files, "Duplicate Git path")
        files[name] = {"gitBlobSha": oid, "mode": mode}
    require(1 <= len(files) <= 30000, "Tracked inventory bound")
    return files

def actual_files(root, exclude=()):
    names = set()
    def visit(directory):
        for p in directory.iterdir():
            if p.parent == root and p.name in exclude:
                continue
            require(not p.is_symlink(), "Unexpected symlink: " + str(p))
            if p.is_dir():
                visit(p)
            else:
                require(p.is_file(), "Unexpected special file: " + str(p))
                names.add(p.relative_to(root).as_posix())
    visit(root)
    return names

def verified_bytes(root, name, entry):
    p = safe(root, name)
    st = p.lstat()
    require(stat.S_ISREG(st.st_mode) and bool(st.st_mode & 0o111) ==
            (entry["mode"] == "100755"), "Worktree file mode mismatch: " + name)
    require(st.st_size <= 64 * 1024**2, "Tracked file exceeds bound: " + name)
    data = p.read_bytes()
    require(blob(data) == entry["gitBlobSha"], "Worktree/Git bytes differ: " + name)
    return data

def imports(data):
    """Parse only the Lean header; refuse unsupported quoted/Unicode module names."""
    text = data.decode("utf-8")
    i, size = 0, len(text)
    def skip(pos):
        while pos < size:
            if text[pos].isspace():
                pos += 1
            elif text.startswith("--", pos):
                end = text.find("\n", pos + 2)
                pos = size if end < 0 else end + 1
            elif text.startswith("/-", pos):
                depth, pos = 1, pos + 2
                while depth:
                    require(pos < size, "Unclosed Lean header comment")
                    if text.startswith("/-", pos):
                        depth, pos = depth + 1, pos + 2
                    elif text.startswith("-/", pos):
                        depth, pos = depth - 1, pos + 2
                    else:
                        pos += 1
            else:
                break
        return pos
    def keyword(pos, word):
        end = pos + len(word)
        if text.startswith(word, pos) and (end == size or
                not (text[end].isalnum() or text[end] in "_'.«")):
            return skip(end)
        return None
    i = skip(i)
    nxt = keyword(i, "module")
    if nxt is not None:
        i = nxt
    nxt = keyword(i, "prelude")
    prelude = nxt is not None
    if prelude:
        i = nxt
    result = []
    while i < size:
        start = i
        public = keyword(i, "public")
        if public is not None:
            i = public
        meta = keyword(i, "meta")
        if meta is not None:
            i = meta
        imported = keyword(i, "import")
        if imported is None:
            i = start
            break
        i = imported
        all_ = keyword(i, "all")
        require(not (public is not None and all_ is not None), "Invalid public import all")
        if all_ is not None:
            i = all_
        match = re.match(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", text[i:])
        require(match is not None, "Unsupported Lean module identifier")
        name = match.group()
        end = i + len(name)
        require(end == size or text[end].isspace() or text.startswith("--", end) or
                text.startswith("/-", end), "Unsupported trailing module syntax: " + name)
        result.append(name)
        i = skip(end)
    return result, not prelude

def project(module):
    return module == "JainFirst" or module.startswith("JainFirst.")

def regular_root(path):
    require(not path.is_symlink() and not any(p.is_symlink() for p in path.parents),
            "Symlink workspace root or ancestor")
    return path.resolve()

def clean_checkout(root):
    require(root.is_dir(), "Missing checkout directory")
    require(not git(root, "diff", "--no-ext-diff", "--no-textconv",
                    "HEAD", "--exit-code", "--").strip(),
            "Tracked checkout changes")

def input_row(data, entry):
    return dict(entry, sha256=sha(data), bytes=len(data))

def checked_data(root, name, files, expected):
    require(name in files, "Missing fixed input: " + name)
    entry = files[name]
    require(entry["mode"] == expected["mode"] and
            entry["gitBlobSha"] == expected["gitBlobSha"],
            "Fixed input Git identity differs: " + name)
    data = verified_bytes(root, name, entry)
    require(sha(data) == expected["sha256"] and len(data) == expected["bytes"],
            "Fixed input bytes differ: " + name)
    return data

def stable_inputs(root, commit, tree_sha, files, checked):
    clean_checkout(root)
    require(tree(root, commit, tree_sha) == files, "Git inventory changed during observation")
    require(actual_files(root, (".git",)) == set(files),
            "Worktree path inventory differs from complete Git tree")
    for name, expected in checked.items():
        data = verified_bytes(root, name, files[name])
        require(input_row(data, files[name]) == expected,
                "Read input changed during observation: " + name)

def derive(proof, main, proof_files, main_files):
    require(len(ROOTS) == len(set(ROOTS)) == 5, "Fixed five-root inventory")
    require({m.replace(".", "/") + ".lean" for m in ROOTS} == set(OWNED),
            "Fixed roots and source pins disagree")
    require({n for n in proof_files if n.startswith(PACKAGE) and n.endswith(".lean")}
            == set(OWNED), "Owned Lean package inventory changed")
    proof_checked, main_checked, owned_on_main, configuration = {}, {}, {}, {}
    for name, expected in CONFIG.items():
        data = checked_data(proof, name, proof_files, expected)
        current = checked_data(main, name, main_files, expected)
        require(data == current and proof_files[name] == main_files[name],
                "Locked compiler/package configuration differs: " + name)
        proof_checked[name] = input_row(data, proof_files[name])
        main_checked[name] = input_row(current, main_files[name])
        configuration[name] = dict(proof_checked[name], identicalOnPinnedMain=True)
    for name, expected in OWNED.items():
        data = checked_data(proof, name, proof_files, expected)
        proof_checked[name] = input_row(data, proof_files[name])
        if name in main_files:
            current = checked_data(main, name, main_files, expected)
            require(current == data, "Existing owned root differs on pinned main: " + name)
            main_checked[name] = input_row(current, main_files[name])
            owned_on_main[name] = "identical"
        else:
            require(not safe(main, name).exists(), "Untracked owned-path shadow: " + name)
            owned_on_main[name] = "absent"
    modules, graph, implicit_init = {}, {}, []
    pending = list(ROOTS)
    project_count = sum(n == "JainFirst.lean" or
                        (n.startswith("JainFirst/") and n.endswith(".lean"))
                        for n in proof_files)
    require(project_count >= len(ROOTS), "Incomplete project source inventory")
    total_bytes = 0
    while pending:
        module = pending.pop()
        if module in modules:
            continue
        require(project(module), "Traversal crossed the declared project boundary")
        name = module.replace(".", "/") + ".lean"
        require(name in proof_files, "Missing proof project import: " + module)
        data = verified_bytes(proof, name, proof_files[name])
        row = input_row(data, proof_files[name])
        total_bytes += len(data)
        require(total_bytes <= 512 * 1024**2, "Project closure input byte bound")
        if name in OWNED:
            require(row == OWNED[name], "Owned root changed during traversal: " + name)
        else:
            require(name in main_files, "Inherited project import absent from pinned main: " + module)
            require(main_files[name] == proof_files[name],
                    "Inherited project Git blob or mode changed: " + name)
            current = verified_bytes(main, name, main_files[name])
            require(current == data, "Inherited project bytes changed: " + name)
            main_checked[name] = input_row(current, main_files[name])
        proof_checked[name] = row
        deps, init = imports(data)
        require(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", d)
                    for d in deps), "Unsupported parsed import identifier: " + module)
        for dep in deps:
            dep_path = dep.replace(".", "/") + ".lean"
            if project(dep):
                require(dep_path in proof_files, "Unresolved project import: " + dep)
            else:
                require(dep_path not in proof_files and dep_path not in main_files,
                        "External/project import classification is ambiguous: " + dep)
        graph[module] = deps
        modules[module] = dict(row, path=name, imports=deps, implicitInit=init,
                               owned=name in OWNED)
        if init:
            implicit_init.append(module)
        pending.extend(d for d in deps if project(d))
        require(len(modules) <= project_count, "Project closure exceeds complete source inventory")
    require({row["path"] for row in modules.values() if row["owned"]} == set(OWNED),
            "Not all five fixed roots were traversed")
    inherited = {row["path"]: {k: v for k, v in row.items() if k not in ("path", "owned")}
                 for row in modules.values() if not row["owned"]}
    inherited_sha = {name: row["sha256"] for name, row in inherited.items()}
    external = sorted({d for deps in graph.values() for d in deps if not project(d)})
    boundary = sorted(set(external) | ({"Init"} if implicit_init else set()))
    closure = {
        "schema": "trine-selection-static-project-header-closure/v1",
        "scope": "Restricted Lean header traversal through tracked JainFirst sources only",
        "sourceCommit": PROOF, "sourceTree": PROOF_TREE, "roots": list(ROOTS),
        "modules": modules, "imports": graph,
        "explicitExternalBoundary": external,
        "externalBoundaryIncludingImplicitInit": boundary,
        "implicitInitModules": sorted(implicit_init),
        "externalPackageFilesRecursivelyInspected": False,
        "actualRecursiveCompilerImportClosureClaimed": False,
        "firstInheritedMapDerivedFromThisTraversal": True,
        "historicalCitationMapOrEquationClosureUsedAsExpectedMap": False,
    }
    return (closure, inherited, inherited_sha, configuration, owned_on_main,
            proof_checked, main_checked, total_bytes)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", type=Path, required=True,
                        help="Fresh source-only checkout of the fixed S2 commit")
    parser.add_argument("--main", type=Path, required=True,
                        help="Separate fresh source-only checkout of the explicitly pinned main commit")
    parser.add_argument("--main-commit", required=True)
    parser.add_argument("--main-tree", required=True)
    parser.add_argument("--report", type=Path, required=True,
                        help="New local report directory outside both checkouts")
    args = parser.parse_args()
    require(re.fullmatch("[0-9a-f]{40}", args.main_commit) is not None and
            re.fullmatch("[0-9a-f]{40}", args.main_tree) is not None,
            "Explicit full main commit and tree pins are required")
    proof, current, out = [regular_root(p) for p in (args.proof, args.main, args.report)]
    roots = (proof, current, out)
    require(len(set(roots)) == 3 and
            all(not a.is_relative_to(b) for a in roots for b in roots if a != b),
            "Overlapping workspaces")
    require(not out.exists(), "Report directory already exists")
    clean_checkout(proof)
    clean_checkout(current)
    # Read initial HEAD/tree directly, then separately verify the supplied pins
    # through the unchanged complete ls-tree utility.
    observed_main_head = git(current, "rev-parse", "HEAD").decode().strip()
    observed_main_tree = git(current, "rev-parse", "HEAD^{tree}").decode().strip()
    require(observed_main_head == args.main_commit and observed_main_tree == args.main_tree,
            "Independently observed main HEAD/tree differ from supplied immutable pins")
    proof_files = tree(proof, PROOF, PROOF_TREE)
    main_files = tree(current, args.main_commit, args.main_tree)
    require(actual_files(proof, (".git",)) == set(proof_files),
            "Proof source-only checkout path inventory differs from Git")
    require(actual_files(current, (".git",)) == set(main_files),
            "Main source-only checkout path inventory differs from Git")
    (closure, inherited, inherited_sha, configuration, owned_on_main,
     proof_checked, main_checked, total_bytes) = derive(proof, current, proof_files, main_files)
    closure.update(mainCommit=args.main_commit, mainTree=args.main_tree)
    stable_inputs(proof, PROOF, PROOF_TREE, proof_files, proof_checked)
    stable_inputs(current, args.main_commit, args.main_tree, main_files, main_checked)
    documents = {
        "selection-static-project-header-closure.json": closure,
        "selection-inherited-sources.json": inherited,
        "selection-inherited-source-sha256.json": inherited_sha,
        "selection-locked-configuration.json": configuration,
        "proof-complete-git-paths.json": proof_files,
        "main-complete-git-paths.json": main_files,
    }
    payloads = {name: canonical(value) for name, value in documents.items()}
    require(all(len(data) <= 16 * 1024**2 for data in payloads.values()) and
            sum(map(len, payloads.values())) <= 48 * 1024**2,
            "Local source report bound")
    inventory = {name: {"bytes": len(data), "sha256": sha(data)}
                 for name, data in payloads.items()}
    receipt = {
        "schema": "trine-selection-static-project-compatibility/v1",
        "state": "SOURCE_ONLY_STATIC_OBSERVATION_NOT_ACCEPTANCE",
        "repository": REPO, "action": ACTION,
        "sourceCommit": PROOF, "sourceTree": PROOF_TREE,
        "mainCommit": args.main_commit, "mainTree": args.main_tree,
        "independentlyObservedInitialMainHead": observed_main_head,
        "independentlyObservedInitialMainTree": observed_main_tree,
        "reusedUtilitySource": {"gitBlobSha": REUSED_HELPER_GIT_BLOB,
                               "sha256": REUSED_HELPER_SHA256},
        "roots": list(ROOTS), "ownedSourcePins": OWNED,
        "ownedPathsOnPinnedMain": owned_on_main,
        "completeGitPathInventory": {
            "proofEntries": len(proof_files), "mainEntries": len(main_files),
            "method": "Non-truncated local git ls-tree -r -z --full-tree at explicit commit/tree pins",
            "sourceOnlyWorktreePathInventoriesEqualGitTrees": True,
        },
        "traversedProjectModules": len(closure["modules"]),
        "ownedProjectModules": len(OWNED), "inheritedProjectModules": len(inherited),
        "projectSourceBytesInspected": total_bytes,
        "explicitExternalModules": len(closure["explicitExternalBoundary"]),
        "boundaryModulesIncludingImplicitInit": len(closure["externalBoundaryIncludingImplicitInit"]),
        "implicitInitModulesRecorded": len(closure["implicitInitModules"]),
        "allInheritedBytesGitBlobsAndModesEqualPinnedMain": True,
        "allLockedCompilerPackageConfigBytesAndModesEqual": True,
        "lockedConfiguration": configuration,
        "initialAndFinalSourceChecksPassed": True,
        "files": inventory,
        "firstInheritedMapDerivedHere": True,
        "historicalCitationMapChanged": False,
        "historicalEquationClosureMapUsed": False,
        "externalPackageFilesRecursivelyInspected": False,
        "actualRecursiveCompilerImportClosureClaimed": False,
        "leanExecuted": False, "proofAccepted": False, "promotionPerformed": False,
        "networkAccessPerformed": False, "gitWritesPerformed": False,
        "finalFreshIntegrationCIRequired": True,
        "limitations": [
            "The unchanged restricted header parser records only its supported Lean import syntax.",
            "External Mathlib, TauCeti, Lean and other package imports are a named boundary, not traversed package source.",
            "Implicit Init is explicitly included at that boundary for each non-prelude project module.",
            "This is neither actual compiler import discovery nor a mathematical acceptance decision.",
            "A later main change requires a new comparison; final fresh integration and its audits remain mandatory.",
        ],
    }
    receipt_data = canonical(receipt)
    require(len(receipt_data) <= 32 * 1024, "Compact receipt bound")
    # No input checkout or Git object/reference is written.
    out.mkdir()
    for name, data in payloads.items():
        write(out, name, data)
    write(out, "selection-static-project-compatibility.json", receipt_data)
    print("TRINE_SELECTION_STATIC_PROJECT_COMPATIBILITY=" +
          json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
