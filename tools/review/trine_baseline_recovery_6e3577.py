#!/usr/bin/env python3
"""Fixed Git baseline and static equation observation; no acceptance or promotion."""
from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, json, os, re, stat, subprocess, time
from urllib.request import Request, urlopen

REPO = "gexahedron/unit-vector-flows-lean"
BASE = "0459d9fc1e41b383bf0ac921a631e878813883a6"
BASE_TREE = "60b3a3ea8690f712ead9f8bb0215691579b7b3a9"
PROOF = "e0c3591d69ed3b004d06b60526d035153b4f7655"
PROOF_TREE = "0ef832f93398ac1f534243fbd861fa59191333b3"
RECORDS = "a1f35a62caf2da9ea9706d65765c1120a5d5bd91"
PREFIX = "blueprint/evidence/trine-validation-6e3577/"
BRANCH = "codex/trine-baseline-recovery-20261208-6e3577"
WORKFLOW = ".github/workflows/trine-baseline-recovery-6e3577.yml"
HELPER = "tools/review/trine_baseline_recovery_6e3577.py"
ACTION = "ordinary-low-dimensional-compactification--trine-equation-passage"
OUTPUTS = ("blueprint/index.html", "blueprint/dependency_graph.svg",
           "blueprint/archived.html", "blueprint/bundled.html")
PUBLISHED = OUTPUTS + ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
                       "blueprint/evidence/complete-source-audit.json")
FROZEN = tuple("blueprint/" + p for p in (
    "frozen.json", "frozen_layout.json", "frozen.lock.json", "layout_areas.json",
    "archived.json", "atomic/before-milestones.json", "pruning/manifest.json",
    "pruning/catalogue.json", "pruning/decisions.json", "pruning/before-milestones.json"))
CONFIG = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
CONTROLS = {
    "blueprint/build.py": "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    ".github/workflows/lean-ci.yml": "1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45",
}
REMOTE = {
    "actions.json": ("preparation/publication-mechanics/actions.json",
        "c73d82eae9a0065f518c8c04ffa752a6e54c6bbf2af8356696ca48145a66091e"),
    "prior-inherited-sources.json": (
        "preparation/baseline-aaf01c4/equation-compatibility/inherited-source-sha256.json",
        "fa63e5234f07451f989dbb0bc56a75ecb343a62cb254c9be6b3bb25b2cef9f16"),
    "original-citation-map.json": ("upstream-reviewed-sources.json",
        "a008fbdb350df84efd7a9af3ae4568f22355b42356e1e4a76c8841ad5adb8343"),
}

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

def fetch(url, limit, token=False):
    headers = {"User-Agent": "trine-fixed-baseline-review"}
    if token:
        headers["Authorization"] = "Bearer " + os.environ["GH_TOKEN"]
        headers["X-GitHub-Api-Version"] = "2022-11-28"
    with urlopen(Request(url, headers=headers), timeout=60) as response:
        data = response.read(limit + 1)
    require(len(data) <= limit, "Remote response exceeds bound")
    return data

def control_identity(root):
    event = js(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    pr = event["pull_request"]
    require(os.environ["GITHUB_EVENT_NAME"] == "pull_request" and
            os.environ["GITHUB_REPOSITORY"] == REPO and pr["draft"] is True and
            pr["head"]["repo"]["full_name"] == pr["base"]["repo"]["full_name"] == REPO and
            pr["head"]["ref"] == BRANCH and pr["base"]["ref"] == "main",
            "Not the fixed owned draft PR")
    require(isinstance(event["number"], int) and event["number"] > 0 and
            pr["number"] == event["number"], "Pull request number mismatch")
    event_ref = "refs/pull/" + str(event["number"]) + "/merge"
    require(os.environ["GITHUB_REF"] == event_ref and
            os.environ["GITHUB_WORKFLOW_REF"] == REPO + "/" + WORKFLOW + "@" + event_ref,
            "Executed workflow/event ref mismatch")
    require(git(root, "rev-parse", "HEAD").decode().strip() == pr["head"]["sha"],
            "Control checkout differs from event head")
    require(not git(root, "status", "--porcelain", "--untracked-files=all").strip(),
            "Control checkout changed")
    changed = git(root, "diff", "--name-status", BASE, "HEAD").decode().splitlines()
    require(set(changed) == {"A\t" + WORKFLOW, "A\t" + HELPER} and len(changed) == 2,
            "Control branch must add exactly the helper and its workflow")
    require(git(root, "merge-base", BASE, "HEAD").decode().strip() == BASE,
            "Control branch has wrong base")
    control = os.environ["GITHUB_WORKFLOW_SHA"]
    require(re.fullmatch("[0-9a-f]{40}", control), "Invalid executed control commit")
    result = js(fetch(f"https://api.github.com/repos/{REPO}/contents/{WORKFLOW}?ref={control}",
                      1024**2, token=True))
    require(result["path"] == WORKFLOW and result["encoding"] == "base64",
            "Executed control contents identity")
    data = base64.b64decode(result["content"].replace("\n", ""), validate=True)
    require(blob(data) == result["sha"] and data == safe(root, WORKFLOW).read_bytes(),
            "Executed workflow differs from reviewed control checkout")
    helper = safe(root, HELPER).read_bytes()
    require(sha(helper) == os.environ["BASELINE_HELPER_SHA256"], "Helper pin mismatch")
    return {"repository": REPO, "runId": int(os.environ["GITHUB_RUN_ID"]),
            "runAttempt": int(os.environ["GITHUB_RUN_ATTEMPT"]), "headCommit": pr["head"]["sha"],
            "eventCommit": os.environ["GITHUB_SHA"], "eventBaseCommit": pr["base"]["sha"],
            "eventRef": event_ref, "pullRequest": event["number"],
            "workflowRef": os.environ["GITHUB_WORKFLOW_REF"], "controlCommit": control,
            "controlBlob": result["sha"], "controlSha256": sha(data), "helperSha256": sha(helper),
            "baselineCommit": BASE, "baselineTree": BASE_TREE, "proofSourceCommit": PROOF,
            "scope": "direct-Git baseline and static compatibility observation only"}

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

def equation(base, proof, base_tree, proof_tree, remote, out):
    registry = js(remote["actions.json"])
    spec = registry["actions"][ACTION]
    require(spec["sourceCommit"] == PROOF and spec["validationSourceCommits"] == [PROOF],
            "Registry proof pin differs")
    expected = js(remote["prior-inherited-sources.json"])
    require(len(expected) == 1319 and len(js(remote["original-citation-map.json"])) == 2313,
            "Historical map inventory differs")
    owned = {}
    for name, digest in spec["filesSha256"].items():
        require(name not in base_tree and not safe(base, name).exists(), "Owned file already on fixed main")
        data = verified_bytes(proof, name, proof_tree[name])
        require(sha(data) == digest, "Owned proof bytes differ: " + name)
        owned[name] = data
        write(out, "source-snapshot/" + name, data)
    require(len(owned) == 6 and js(owned[spec["manifestPath"]]) == spec["manifest"],
            "Owned publication scope differs")
    # The frozen promotion helper also requires its original small source-review document.
    for name, oid in spec["pinnedReviewsGitBlobs"].items():
        require(name.startswith(spec["evidencePrefix"]) and name not in base_tree and
                proof_tree[name]["gitBlobSha"] == oid, "Pinned source-review identity changed")
        data = fetch(f"https://raw.githubusercontent.com/{REPO}/{PROOF}/{name}", 256 * 1024)
        require(blob(data) == oid, "Pinned source-review bytes changed")
        write(out, "source-snapshot/" + name, data)
    roots = spec["manifest"]["roots"] + spec["manifest"]["audits"]
    require(len(roots) == len(set(roots)) == 4, "Wrong equation root inventory")
    graph, modules, implicit_init = {}, {}, []
    pending = list(roots)
    while pending:
        module = pending.pop()
        if module in modules:
            continue
        require(module == "JainFirst" or module.startswith("JainFirst."), "Non-project traversal")
        name = module.replace(".", "/") + ".lean"
        require(name in proof_tree, "Missing proof project import: " + module)
        data = verified_bytes(proof, name, proof_tree[name])
        if name in owned:
            require(data == owned[name], "Owned overlay drift")
        else:
            require(name in base_tree and name in expected, "Unreviewed inherited import: " + module)
            require(base_tree[name] == proof_tree[name] and
                    verified_bytes(base, name, base_tree[name]) == data and sha(data) == expected[name],
                    "Inherited source changed: " + module)
        deps, init = imports(data)
        graph[module] = deps
        modules[module] = {"path": name, "sha256": sha(data),
                           "gitBlobSha": proof_tree[name]["gitBlobSha"], "mode": proof_tree[name]["mode"]}
        if init:
            implicit_init.append(module)
        pending.extend(m for m in deps if m == "JainFirst" or m.startswith("JainFirst."))
        require(len(modules) <= 2000, "Project closure bound")
    inherited = {r["path"]: r["sha256"] for r in modules.values() if r["path"] not in owned}
    require(inherited == expected and len(modules) == 1323, "Recursive closure differs from reviewed map")
    external = sorted({m for deps in graph.values() for m in deps
                       if not (m == "JainFirst" or m.startswith("JainFirst."))})
    external_boundary = sorted(set(external) | ({"Init"} if implicit_init else set()))
    require(len(external_boundary) == 920, "External boundary differs; investigate, do not trim")
    config = {}
    for name, digest in CONFIG.items():
        data = verified_bytes(proof, name, proof_tree[name])
        require(sha(data) == digest and base_tree[name] == proof_tree[name] and
                verified_bytes(base, name, base_tree[name]) == data, "Configuration changed: " + name)
        config[name] = {"sha256": digest, "gitBlobSha": blob(data), "sameAsProofPin": True}
    node = next(n for n in js((base / "blueprint/milestones.json").read_bytes())["nodes"] if n["id"] == ACTION)
    for key in ("id", "title", "statement", "assumptions", "needs"):
        require(node.get(key) == spec["originalContract"].get(key), "Original action drift: " + key)
    require(node["status"] == "open", "Original action no longer Open")
    source_checks = []
    for leaf, line, declaration in (
            ("Main.lean", 61, "smallEnergyGradient"), ("Main.lean", 84, "equationPassageAt"),
            ("Consumer.lean", 41, "retained_equationPassageAt"),
            ("Consumer.lean", 50, "retained_principalEquationPassage"),
            ("Check.lean", 29, "Check.original_action_expanded")):
        name = spec["packagePrefix"] + leaf
        head = declaration.split(".")[-1]
        require(owned[name].decode().splitlines()[line - 1].startswith("theorem " + head + " "),
                "Frozen theorem source line drift: " + declaration)
        source_checks.append({"path": name, "line": line, "declaration":
            spec["packagePrefix"].rstrip("/").replace("/", ".") + "." + declaration})
    closure = {"sourceCommit": PROOF, "baselineCommit": BASE, "roots": roots,
               "modules": modules, "imports": graph, "explicitExternalBoundary": external,
               "externalBoundary": external_boundary, "implicitInitModules": sorted(implicit_init),
               "actualRecursiveCompilerImportClosureClaimed": False}
    graph_hash = dump(out, "equation-static-closure.json", closure)
    map_hash = dump(out, "equation-inherited-source-sha256.json", inherited)
    report = {"schema": "trine-fixed-main-equation-compatibility/v1",
              "state": "READ_ONLY_OBSERVATION_NOT_ACCEPTANCE", "decision": "PENDING",
              "action": ACTION, "sourceCommit": PROOF, "baselineCommit": BASE,
              "baselineTree": BASE_TREE, "originalContractUnchanged": True, "actionStatus": "open",
              "reviewedFilesSha256": spec["filesSha256"], "configuration": config,
              "sourceChecks": source_checks,
              "inheritedSourceMap": {"path": "equation-inherited-source-sha256.json",
                                     "sha256": map_hash, "entries": len(inherited)},
              "sourceClosure": {"path": "equation-static-closure.json", "sha256": graph_hash,
                                "projectModules": len(modules), "ownedModules": 4,
                                "inheritedModules": len(inherited), "explicitExternalModules": len(external),
                                "externalBoundaryModules": len(external_boundary), "implicitInitRecorded": True},
              "allInheritedSourceSha256AndGitBlobsEqual": True,
              "allSixRegisteredFilesAbsentFromPinnedMain": True,
              "allSixRegisteredFilesMatchProofPin": True,
              "actualRecursiveCompilerImportClosureClaimed": False,
              "externalPackageFilesRecursivelyInspected": False,
              "publicationCIRequired": True, "leanExecuted": False,
              "originalCitationInventorySha256": REMOTE["original-citation-map.json"][1],
              "originalCitationInventoryPreserved": True,
              "basis": "Fresh static header traversal, exact proof/main bytes and reviewed inherited-map equality; locked package/compiler configuration unchanged. Independent acceptance, main freshness, and final publication CI remain separate."}
    return report, inherited, closure

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("control", "baseline", "proof", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    require(all(not getattr(args, n).is_symlink() for n in ("control", "baseline", "proof", "report")),
            "Symlink workspace root")
    roots = [getattr(args, n).resolve() for n in ("control", "baseline", "proof", "report")]
    require(len(set(roots)) == 4 and all(not a.is_relative_to(b) for a in roots for b in roots if a != b),
            "Overlapping workspaces")
    control, base, proof, out = roots
    require(not out.exists(), "Report root already exists")
    meta = base / "snapshot-provenance"
    require(not meta.exists() and not meta.is_symlink(), "Baseline provenance already exists")
    identity = control_identity(control)
    base_tree = tree(base, BASE, BASE_TREE)
    proof_tree = tree(proof, PROOF, PROOF_TREE)
    require(actual_files(base, (".git",)) == set(base_tree), "Baseline worktree inventory incomplete")
    records = {}
    total = 0
    for name, entry in base_tree.items():
        data = verified_bytes(base, name, entry)
        total += len(data)
        require(total <= 1024**3, "Baseline input byte bound")
        records[name] = dict(entry, bytes=len(data), sha256=sha(data),
                             copiedFrom="Git checkout " + BASE + ":" + name)
    for name, digest in CONTROLS.items():
        require(records[name]["sha256"] == digest, "Pinned current control changed: " + name)
    out.mkdir()
    meta.mkdir()
    dump(out, "execution-identity.json", identity)
    print("TRINE_BASELINE_IDENTITY=" + json.dumps(identity, sort_keys=True), flush=True)
    remote = {}
    for name, (path, digest) in REMOTE.items():
        data = fetch(f"https://raw.githubusercontent.com/{REPO}/{RECORDS}/{PREFIX}{path}", 2 * 1024**2)
        require(sha(data) == digest, "Frozen record checksum mismatch: " + name)
        remote[name] = data
        write(out, "frozen-records/" + name, data)
    published = {}
    for name in PUBLISHED:
        data = verified_bytes(base, name, base_tree[name])
        write(meta, "published/" + name, data)
        published[name] = {"bytes": len(data), "sha256": sha(data), "gitBlobSha": blob(data),
                           "savedPath": str(meta / "published" / name)}
    published_hash = dump(meta, "published/manifest.json", {"baseCommit": BASE, "files": published})
    inputs = {n: row for n, row in records.items() if n not in OUTPUTS}
    materialization = {"baseCommit": BASE, "rootTreeSha": BASE_TREE,
        "method": "Direct fixed Git checkout; exhaustive tracked regular bytes and modes verified. No historical local snapshot is asserted to have been rechecked.",
        "fileCount": len(inputs), "totalInputBytes": sum(r["bytes"] for r in inputs.values()),
        "files": inputs, "missing": {}}
    for group in ("JainFirst", "blueprint", "paper"):
        materialization[group + "TreeSha"] = git(base, "rev-parse", BASE + ":" + group).decode().strip()
    mat_hash = dump(meta, "materialization.json", materialization)
    dump(meta, "expected-git-blobs.json", {n: r["gitBlobSha"] for n, r in records.items()})
    dump(meta, "expected-git-modes.json", {n: r["mode"] for n, r in records.items()})
    compatibility, inherited, closure = equation(base, proof, base_tree, proof_tree, remote, out)
    protected_meta = {n: sha(safe(meta, n).read_bytes()) for n in actual_files(meta)}
    started = time.monotonic()
    log = meta / "baseline-build.log"
    with log.open("xb") as stream:
        result = subprocess.run(["python3", "blueprint/build.py"], cwd=base,
            env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONOPTIMIZE=""),
            stdout=stream, stderr=subprocess.STDOUT, timeout=300)
    require(log.stat().st_size <= 1024**2, "Builder log exceeds bound")
    write(out, "baseline-build.log", log.read_bytes())
    print(log.read_text(), end="", flush=True)
    require(result.returncode == 0, "Normal blueprint builder failed; no success receipt")
    require(actual_files(base, (".git", "snapshot-provenance")) == set(base_tree),
            "Builder changed file inventory")
    require(actual_files(meta) == set(protected_meta) | {"baseline-build.log"},
            "Builder changed provenance inventory")
    for name, digest in protected_meta.items():
        require(sha(safe(meta, name).read_bytes()) == digest, "Published/provenance bytes changed")
    for name, row in inputs.items():
        data = verified_bytes(base, name, base_tree[name])
        require(sha(data) == row["sha256"], "Builder changed input: " + name)
    outputs, diffs = {}, []
    for name in OUTPUTS:
        p = safe(base, name)
        require(stat.S_ISREG(p.lstat().st_mode) and bool(p.stat().st_mode & 0o111) ==
                (base_tree[name]["mode"] == "100755"), "Generated output mode changed")
        data = p.read_bytes()
        saved = (meta / "published" / name).read_bytes()
        row = {"sha256": sha(data), "gitBlobSha": blob(data), "bytes": len(data),
               "publishedSha256": sha(saved), "matchesPinnedPublishedBytes": data == saved}
        if name == "blueprint/index.html":
            pattern = rb'"generated": "[^"]+"'
            left, n = re.subn(pattern, b'"generated": "<timestamp>"', data)
            right, m = re.subn(pattern, b'"generated": "<timestamp>"', saved)
            require(n == m == 1 and left == right, "Regenerated index differs beyond timestamp")
            row.update(matchesPinnedExceptGeneratedTimestamp=True, normalizedSha256=sha(left))
        else:
            require(data == saved, "Unexpected generated output difference: " + name)
        outputs[name] = row
        if data != saved:
            data.decode("utf-8")
            write(out, "generated/" + name, data)
            diffs.append({"path": name, "beforeSha256": sha(saved), "beforeGitBlobSha": blob(saved),
                          "afterSha256": sha(data), "afterGitBlobSha": blob(data),
                          "bytes": len(data), "encoding": "utf-8", "payload": "generated/" + name})
    milestones = js((base / "blueprint/milestones.json").read_bytes())
    nodes = {n["id"]: n for n in milestones["nodes"]}
    cat_rows = js((base / "blueprint/atomic/catalogue.json").read_bytes())["nodes"]
    catalogue = {n["id"]: n for n in cat_rows}
    require(len(nodes) == len(milestones["nodes"]) and len(catalogue) == len(cat_rows)
            and set(nodes) <= set(catalogue) and
            all(catalogue[key] == node for key, node in nodes.items()),
            "Active catalogue/node mismatch")
    audit = js((base / "blueprint/evidence/complete-source-audit.json").read_bytes())
    for name, digest in audit["sourceSha256"].items():
        require(name in records and records[name]["sha256"] == digest, "Source-audit fingerprint mismatch")
    claimed = ["ordinary-low-dimensional-compactification--trine-" + suffix
               for suffix in ("equation-passage", "compactness-selection", "index-two-breaking")]
    require(all(nodes[n]["status"] == "open" for n in claimed), "Claimed action status changed")
    receipt = {"baseCommit": BASE, "rootTreeSha": BASE_TREE,
        "method": "Direct authenticated Git checkout; normal builder invoked exactly once.",
        "command": "python3 blueprint/build.py", "exitCode": result.returncode,
        "elapsedSeconds": round(time.monotonic() - started, 3),
        "scope": "Baseline only; no proof acceptance, promotion, or status editing.",
        "materializationManifestSha256": mat_hash, "publishedManifestSha256": published_hash,
        "trackedRegularFiles": len(records), "materializedInputFiles": len(inputs),
        "materializedInputBytes": materialization["totalInputBytes"],
        "activeSourceSha256Entries": len(audit["sourceSha256"]), "inputChangesAfterBuild": [],
        "completeTrackedByteAndModeInventoryVerified": True,
        "allPeerMetadataPreservedByteForByte": True,
        "frozenLayoutAndArchiveBytePreservation": {n: records[n]["sha256"] for n in FROZEN},
        "nodes": len(nodes), "catalogueNodes": len(catalogue),
        "cataloguePreserveOnlyNodes": len(set(catalogue) - set(nodes)),
        "arrows": sum(len(n["needs"]) for n in nodes.values()),
        "statusCounts": {s: sum(n["status"] == s for n in nodes.values())
                         for s in ("proved", "open", "conditional", "partial")},
        "claimedActionStatuses": {n: nodes[n]["status"] for n in claimed},
        "buildLogSha256": sha(log.read_bytes()), "outputs": outputs}
    receipt_hash = dump(meta, "baseline-verification.json", receipt)
    compatibility["baselineReceiptSha256"] = receipt_hash
    dump(out, "equation-compatibility-observation.json", compatibility)
    dump(out, "baseline-output-differences.json", {"baselineCommit": BASE, "changes": diffs,
        "publishedFilesRecoverableFromFixedGitCommit": published,
        "standaloneRunnableBaseline": False,
        "reconstruction": "Verify a fresh exact BASE checkout, restore the hash-bound provenance files and exported generated bytes, and recover all seven authentic published files from BASE under snapshot-provenance/published. Recheck every receipt hash; no second baseline build is needed.",
        "gitModePreservation": "Preserve expected-git-modes.json when exporting a later publication. Frozen promote_one copies content with copyfile, so do not infer Git executable modes from its staged filesystem.",
        "oldRefreshLimitation": "Do not pass a live checkout containing .git to frozen refresh_baseline.py; first use a verified source-only reconstruction.",
        "promotionPerformed": False, "acceptance": "PENDING",
        "laterPromotionExport": "Only after separate acceptance: invoke unchanged promote_one.py, then export its verified changed regular-file bytes with before/after hashes. This producer does not perform that operation."})
    for name in ("baseline-verification.json", "materialization.json", "expected-git-blobs.json",
                 "expected-git-modes.json", "published/manifest.json"):
        write(out, "snapshot-provenance/" + name, (meta / name).read_bytes())
    require(actual_files(base, (".git", "snapshot-provenance")) == set(base_tree), "Final baseline inventory drift")
    for name, row in inputs.items():
        require(sha(safe(base, name).read_bytes()) == row["sha256"], "Final baseline input drift")
    files = {n: {"bytes": safe(out, n).stat().st_size, "sha256": sha(safe(out, n).read_bytes())}
             for n in sorted(actual_files(out))}
    require(len(files) <= 39 and sum(v["bytes"] for v in files.values()) <= 32 * 1024**2 and
            all(v["bytes"] <= 12 * 1024**2 for v in files.values()), "Report artifact exceeds bound")
    inventory = {"schema": "trine-direct-git-baseline-reports/v1", "baselineCommit": BASE,
                 "baselineTree": BASE_TREE, "files": files, "decision": "PENDING",
                 "proofAcceptance": False, "promotionPerformed": False,
                 "existingLocalSnapshotsAccessed": False, "gitHubWrites": False}
    dump(out, "inventory.json", inventory)
    complete_files = actual_files(out)
    require(len(complete_files) <= 40 and
            sum(safe(out, n).stat().st_size for n in complete_files) <= 32 * 1024**2,
            "Complete report artifact exceeds bound")
    for marker, value in (("TRINE_BASELINE_RECEIPT", receipt),
                          ("TRINE_EQUATION_COMPATIBILITY", compatibility),
                          ("TRINE_BASELINE_REPORT_INVENTORY", inventory)):
        print(marker + "=" + json.dumps(value, sort_keys=True), flush=True)
    # Bounded raw-file JSON chunks survive console line limits and preserve exact bytes.
    for name in ("equation-inherited-source-sha256.json", "equation-static-closure.json"):
        data = safe(out, name).read_bytes()
        require(len(data) <= 3 * 1024**2, "Log JSON export bound")
        parts = [data[i:i + 24 * 1024] for i in range(0, len(data), 24 * 1024)]
        header = {"name": name, "bytes": len(data), "sha256": sha(data),
                  "parts": len(parts), "encoding": "base64-of-raw-utf8"}
        print("TRINE_BASELINE_JSON_BEGIN=" + json.dumps(header, sort_keys=True), flush=True)
        for i, part in enumerate(parts):
            print("TRINE_BASELINE_JSON_PART=" + json.dumps({
                "name": name, "index": i, "data": base64.b64encode(part).decode("ascii")
            }, sort_keys=True), flush=True)
        print("TRINE_BASELINE_JSON_END=" + json.dumps(header, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
