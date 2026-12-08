#!/usr/bin/env python3
"""Authenticate a fixed main baseline, run its normal builder, and observe S2 static compatibility.
No proof acceptance, promotion, prior CI evidence copying, or GitHub writes.
"""
from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, json, os, re, stat, subprocess, time

REPO = "gexahedron/unit-vector-flows-lean"
BASE = "56b94510a418eed1af1cb4c2f237ffb8e237fb3f"
BASE_TREE = "660e474f5490b97325e1b5f01bc153303f6d76ad"
PROOF = "890379ceab7bd9013f77a38ec42615c137fe38ae"
PROOF_TREE = "d3181cfe77f35230180419872c2d57fdba464643"
BRANCH = "codex/trine-selection-baseline-20261208-6e3577"
HELPER = "tools/review/trine_selection_baseline_6e3577.py"
WORKFLOW = ".github/workflows/trine-selection-baseline-6e3577.yml"
ACTION = "ordinary-low-dimensional-compactification--trine-compactness-selection"
BUILD_SHA = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
REGISTRY_PIN = {"gitBlobSha": "cc08f9f71fad82023e7d5b0fd34a459552748555",
    "sha256": "e743afe450b98202c0018eab191fc214dd7f725501bac579ad859d022429e9db",
    "bytes": 21489}
CLOSURE_PIN = {"gitBlobSha": "d531b8e4600f357abe95618aa0ca3b9b61256f03",
    "sha256": "6d6e7a7e5a52eafede6f77375486eebb736fbf60d6215e0a88e1d389347a89e1",
    "bytes": 23098}
REUSED_UTILITY_SOURCE = {"gitBlobSha": "b0b9821bf9477863feed98d6076ea7b01e51374a",
    "sha256": "a9f17c7cd13006caaa0f52de52a313ad9b27e616af7ee7a895cac911dd687d38"}
OUTPUTS = ("blueprint/index.html", "blueprint/dependency_graph.svg",
           "blueprint/archived.html", "blueprint/bundled.html")
PUBLISHED = OUTPUTS + ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
                      "blueprint/evidence/complete-source-audit.json")
FROZEN = tuple("blueprint/" + p for p in (
    "frozen.json", "frozen_layout.json", "frozen.lock.json", "layout_areas.json",
    "archived.json", "atomic/before-milestones.json", "pruning/manifest.json",
    "pruning/catalogue.json", "pruning/decisions.json", "pruning/before-milestones.json"))
CLOSURE_FILES = {
    "selection-static-project-header-closure.json", "selection-inherited-sources.json",
    "selection-inherited-source-sha256.json", "selection-locked-configuration.json",
    "proof-complete-git-paths.json", "main-complete-git-paths.json",
    "selection-static-project-compatibility.json"}
TOKEN_NAMES = ("GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN",
               "ACTIONS_ID_TOKEN_REQUEST_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_URL")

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

def regular_root(path):
    require(not path.is_symlink() and not any(p.is_symlink() for p in path.parents),
            "Symlink root or ancestor")
    return path.resolve()

def pinned_file(path, pin):
    path = regular_root(path)
    require(path.is_file() and path.stat().st_size == pin["bytes"], "Pinned input size/type differs")
    data = path.read_bytes()
    require(sha(data) == pin["sha256"] and blob(data) == pin["gitBlobSha"],
            "Pinned input Git/hash identity differs")
    return data

def control_identity(control):
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_HEAD_REF") == BRANCH
            and os.environ.get("GITHUB_EVENT_NAME") == "pull_request",
            "Wrong owned baseline workflow context")
    event_path = regular_root(Path(os.environ["GITHUB_EVENT_PATH"]))
    require(event_path.is_file() and event_path.stat().st_size <= 2 * 1024**2,
            "Invalid event file")
    event = js(event_path.read_bytes())
    pr = event["pull_request"]
    require(pr["head"]["repo"]["full_name"] == REPO and pr["head"]["ref"] == BRANCH
            and pr["base"]["repo"]["full_name"] == REPO, "Fork or unrelated control branch")
    control_commit = os.environ.get("BASELINE_CONTROL_COMMIT", "")
    head = pr["head"]["sha"]
    require(all(re.fullmatch("[0-9a-f]{40}", x) for x in (control_commit, head)),
            "Missing actual control/head commit")
    control_tree = git(control, "rev-parse", control_commit + "^{tree}").decode().strip()
    entries = tree(control, control_commit, control_tree)
    git(control, "merge-base", "--is-ancestor", BASE, head)
    changes = git(control, "diff", "--no-renames", "--name-status", BASE, head, "--").decode().splitlines()
    require(sorted(changes) == sorted("A\t" + p for p in (HELPER, WORKFLOW)),
            "Owned control branch changes more than its two added source files")
    source = verified_bytes(control, HELPER, entries[HELPER])
    workflow = verified_bytes(control, WORKFLOW, entries[WORKFLOW])
    require(entries[HELPER]["mode"] == entries[WORKFLOW]["mode"] == "100644",
            "Owned control file mode differs")
    require(source == Path(__file__).read_bytes()
            and sha(source) == os.environ.get("BASELINE_HELPER_SHA256"),
            "Actually loaded helper differs from reviewed workflow/source")
    require(git(control, "show", head + ":" + HELPER) == source
            and git(control, "show", head + ":" + WORKFLOW) == workflow,
            "Executed control files differ from the owned head")
    require(os.environ["GITHUB_RUN_ID"].isdigit() and os.environ["GITHUB_RUN_ATTEMPT"].isdigit(),
            "Invalid run identity")
    return {"schema": "trine-selection-baseline-execution/v1", "repository": REPO,
        "runId": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "controlCommit": control_commit, "controlTree": control_tree, "headCommit": head,
        "eventCommit": os.environ["GITHUB_SHA"], "workflowRef": os.environ["GITHUB_WORKFLOW_REF"],
        "workflowPath": WORKFLOW, "workflowGitBlobSha": blob(workflow),
        "workflowSha256": sha(workflow), "helperGitBlobSha": blob(source),
        "helperSha256": sha(source), "baseCommit": BASE, "baseTree": BASE_TREE,
        "proofSourceCommit": PROOF, "proofSourceTree": PROOF_TREE,
        "registryPin": REGISTRY_PIN, "closureHelperPin": CLOSURE_PIN,
        "reusedUtilitySource": REUSED_UTILITY_SOURCE,
        "priorActionsArtifactsOrJobLogsDownloaded": False, "proofAccepted": False, "gitHubWrites": False}

def run_closure(helper, proof, base, out, base_tree, proof_tree):
    target = out / "selection-compatibility"
    command = ["python3", str(helper), "--proof", str(proof), "--main", str(base),
               "--main-commit", BASE, "--main-tree", BASE_TREE, "--report", str(target)]
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONOPTIMIZE=""),
                            timeout=300)
    require(len(result.stdout) <= 128 * 1024 and len(result.stderr) <= 128 * 1024,
            "Static-closure command output exceeds bound")
    if result.returncode:
        messages = [line for line in result.stderr.decode("utf-8", errors="replace").splitlines()
                    if line.startswith("ValueError: ") and len(line) <= 2048
                    and all(32 <= ord(c) < 127 for c in line)]
        detail = messages[-1] if messages else "No bounded source-only diagnosis"
        require(False, "Pinned static-closure observation failed: " + detail)
    require(actual_files(target) == CLOSURE_FILES, "Static-closure output inventory differs")
    receipt = js(safe(target, "selection-static-project-compatibility.json").read_bytes())
    require(receipt["schema"] == "trine-selection-static-project-compatibility/v1"
            and receipt["state"] == "SOURCE_ONLY_STATIC_OBSERVATION_NOT_ACCEPTANCE"
            and receipt["repository"] == REPO and receipt["action"] == ACTION
            and receipt["sourceCommit"] == PROOF and receipt["sourceTree"] == PROOF_TREE
            and receipt["mainCommit"] == BASE and receipt["mainTree"] == BASE_TREE,
            "Static-closure receipt identity differs")
    require(receipt["proofAccepted"] is False and receipt["promotionPerformed"] is False
            and receipt["actualRecursiveCompilerImportClosureClaimed"] is False
            and receipt["externalPackageFilesRecursivelyInspected"] is False
            and receipt["finalFreshIntegrationCIRequired"] is True
            and receipt["allInheritedBytesGitBlobsAndModesEqualPinnedMain"] is True
            and receipt["allLockedCompilerPackageConfigBytesAndModesEqual"] is True
            and receipt["initialAndFinalSourceChecksPassed"] is True,
            "Static-project scope or comparison differs")
    require(set(receipt["files"]) == CLOSURE_FILES - {"selection-static-project-compatibility.json"},
            "Static-closure payload inventory differs")
    for name, pin in receipt["files"].items():
        data = safe(target, name).read_bytes()
        require(len(data) == pin["bytes"] and sha(data) == pin["sha256"],
                "Static-closure payload changed: " + name)
    require(js(safe(target, "main-complete-git-paths.json").read_bytes()) == base_tree
            and js(safe(target, "proof-complete-git-paths.json").read_bytes()) == proof_tree,
            "Closure and baseline tracked inventories differ")
    dump(out, "closure-execution.json", {"sourcePin": CLOSURE_PIN, "exitCode": result.returncode,
        "stdoutSha256": sha(result.stdout), "stderrSha256": sha(result.stderr),
        "scope": "Pinned S2 static project-header traversal on separate clean immutable checkouts.",
        "ranBeforeBaselineProvenanceWasCreated": True, "proofAccepted": False})
    return receipt

def emit(out, name):
    data = safe(out, name).read_bytes()
    require(len(data) <= 32 * 1024, "Inline compact report exceeds bound")
    print("TRINE_SELECTION_BASELINE_REPORT=" + json.dumps({"name": name, "bytes": len(data),
        "sha256": sha(data), "base64": base64.b64encode(data).decode("ascii")},
        sort_keys=True), flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("control", "baseline", "proof", "report", "closure-helper", "registry"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch("[0-9a-f]{40}", BASE) and re.fullmatch("[0-9a-f]{40}", BASE_TREE),
            "Explicit reviewed main commit/tree pins are required")
    for key in TOKEN_NAMES:
        os.environ.pop(key, None)
    roots = [regular_root(getattr(args, n)) for n in ("control", "baseline", "proof", "report")]
    require(len(set(roots)) == 4 and
            all(not a.is_relative_to(b) for a in roots for b in roots if a != b),
            "Overlapping workspaces")
    control, base, proof, out = roots
    require(not out.exists(), "Report root already exists")
    meta = base / "snapshot-provenance"
    require(not meta.exists() and not meta.is_symlink(), "Baseline provenance already exists")
    registry = js(pinned_file(args.registry, REGISTRY_PIN))
    require(registry["actions"][ACTION]["sourceCommit"] == PROOF
            and registry["actions"][ACTION]["validationSourceCommits"] == [PROOF],
            "Corrected selection registry identity differs")
    pinned_file(args.closure_helper, CLOSURE_PIN)
    identity = control_identity(control)
    base_tree = tree(base, BASE, BASE_TREE)
    proof_tree = tree(proof, PROOF, PROOF_TREE)
    for root, entries in ((base, base_tree), (proof, proof_tree)):
        require(actual_files(root, (".git",)) == set(entries), "Initial source-only inventory differs")
        require(not git(root, "status", "--porcelain", "--untracked-files=all").strip(),
                "Initial checkout is not clean")
    records, total = {}, 0
    for name, entry in base_tree.items():
        data = verified_bytes(base, name, entry)
        total += len(data)
        require(total <= 2 * 1024**3, "Baseline tracked input byte bound")
        records[name] = dict(entry, bytes=len(data), sha256=sha(data),
                             copiedFrom="Git checkout " + BASE + ":" + name)
    require(records["blueprint/build.py"]["sha256"] == BUILD_SHA, "Normal builder source differs")
    out.mkdir()
    dump(out, "execution-identity.json", identity)
    compatibility = run_closure(regular_root(args.closure_helper), proof, base, out, base_tree, proof_tree)
    require(actual_files(base, (".git",)) == set(base_tree), "Closure changed baseline inventory")
    for name, entry in base_tree.items():
        require(sha(verified_bytes(base, name, entry)) == records[name]["sha256"],
                "Closure changed baseline input: " + name)
    meta.mkdir()
    published = {}
    for name in PUBLISHED:
        data = verified_bytes(base, name, base_tree[name])
        write(meta, "published/" + name, data)
        published[name] = {"bytes": len(data), "sha256": sha(data), "gitBlobSha": blob(data),
                           "mode": base_tree[name]["mode"],
                           "savedPath": "snapshot-provenance/published/" + name}
    published_hash = dump(meta, "published/manifest.json", {"baseCommit": BASE, "files": published})
    inputs = {n: row for n, row in records.items() if n not in OUTPUTS}
    materialization = {"baseCommit": BASE, "rootTreeSha": BASE_TREE,
        "method": "Fresh fixed Git checkout; exhaustive tracked regular bytes and modes verified.",
        "fileCount": len(inputs), "totalInputBytes": sum(r["bytes"] for r in inputs.values()),
        "files": inputs, "missing": {}}
    for group in ("JainFirst", "blueprint", "paper"):
        materialization[group + "TreeSha"] = git(base, "rev-parse", BASE + ":" + group).decode().strip()
    mat_hash = dump(meta, "materialization.json", materialization)
    dump(meta, "expected-git-blobs.json", {n: r["gitBlobSha"] for n, r in records.items()})
    dump(meta, "expected-git-modes.json", {n: r["mode"] for n, r in records.items()})
    protected_meta = {n: sha(safe(meta, n).read_bytes()) for n in actual_files(meta)}
    started = time.monotonic()
    log = meta / "baseline-build.log"
    with log.open("xb") as stream:
        result = subprocess.run(["python3", "blueprint/build.py"], cwd=base,
            env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONOPTIMIZE=""),
            stdout=stream, stderr=subprocess.STDOUT, timeout=300)
    require(log.stat().st_size <= 1024**2, "Builder log exceeds bound")
    write(out, "baseline-build.log", log.read_bytes())
    require(result.returncode == 0, "Normal baseline builder failed; no success receipt")
    require(actual_files(base, (".git", "snapshot-provenance")) == set(base_tree),
            "Builder changed tracked inventory")
    require(actual_files(meta) == set(protected_meta) | {"baseline-build.log"},
            "Builder changed provenance inventory")
    for name, digest in protected_meta.items():
        require(sha(safe(meta, name).read_bytes()) == digest, "Saved provenance bytes changed")
    for name, row in inputs.items():
        require(sha(verified_bytes(base, name, base_tree[name])) == row["sha256"],
                "Builder changed baseline input: " + name)
    outputs, diffs = {}, []
    for name in OUTPUTS:
        path = safe(base, name)
        require(stat.S_ISREG(path.lstat().st_mode) and bool(path.stat().st_mode & 0o111) ==
                (base_tree[name]["mode"] == "100755"), "Generated output mode changed")
        data, saved = path.read_bytes(), safe(meta, "published/" + name).read_bytes()
        row = {"sha256": sha(data), "gitBlobSha": blob(data), "bytes": len(data),
               "mode": base_tree[name]["mode"], "publishedSha256": sha(saved),
               "matchesPinnedPublishedBytes": data == saved}
        if name == "blueprint/index.html":
            pattern = rb'"generated": "[^"]+"'
            left, n = re.subn(pattern, b'"generated": "<timestamp>"', data)
            right, m = re.subn(pattern, b'"generated": "<timestamp>"', saved)
            require(n == m == 1 and left == right, "Index differs beyond generated timestamp")
            row.update(matchesPinnedExceptGeneratedTimestamp=True, normalizedSha256=sha(left))
        else:
            require(data == saved, "Unexpected generated output difference: " + name)
        outputs[name] = row
        if data != saved:
            data.decode("utf-8")
            write(out, "generated/" + name, data)
            diffs.append({"path": name, "beforeSha256": sha(saved), "beforeGitBlobSha": blob(saved),
                          "afterSha256": sha(data), "afterGitBlobSha": blob(data),
                          "bytes": len(data), "mode": base_tree[name]["mode"],
                          "encoding": "utf-8", "payload": "generated/" + name})
    milestones = js(safe(base, "blueprint/milestones.json").read_bytes())
    nodes = {n["id"]: n for n in milestones["nodes"]}
    cat_rows = js(safe(base, "blueprint/atomic/catalogue.json").read_bytes())["nodes"]
    catalogue = {n["id"]: n for n in cat_rows}
    require(len(nodes) == len(milestones["nodes"]) and len(catalogue) == len(cat_rows)
            and set(nodes) <= set(catalogue)
            and all(catalogue[key] == node for key, node in nodes.items()),
            "Active node/catalogue identity differs")
    spec = registry["actions"][ACTION]
    require(nodes[ACTION]["status"] == "open", "Only the target selection action must remain Open")
    require(all(nodes[ACTION].get(k) == spec["originalContract"].get(k)
                for k in ("id", "title", "statement", "assumptions", "needs")),
            "Target original contract changed")
    audit = js(safe(base, "blueprint/evidence/complete-source-audit.json").read_bytes())
    for name, digest in audit["sourceSha256"].items():
        require(name in records and records[name]["sha256"] == digest,
                "Current source-audit fingerprint differs: " + name)
    require(tree(proof, PROOF, PROOF_TREE) == proof_tree
            and actual_files(proof, (".git",)) == set(proof_tree)
            and not git(proof, "status", "--porcelain", "--untracked-files=all").strip(),
            "Proof checkout changed during baseline build")
    closure = js(safe(out, "selection-compatibility/selection-static-project-header-closure.json").read_bytes())
    for row in closure["modules"].values():
        require(sha(verified_bytes(proof, row["path"], proof_tree[row["path"]])) == row["sha256"],
                "Proof closure input changed after builder")
    receipt = {"baseCommit": BASE, "rootTreeSha": BASE_TREE,
        "method": "Fresh authenticated Git checkout; normal baseline builder invoked exactly once.",
        "command": "python3 blueprint/build.py", "exitCode": result.returncode,
        "elapsedSeconds": round(time.monotonic() - started, 3),
        "scope": "Baseline and static source compatibility only; no proof acceptance or promotion.",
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
        "targetActionStatus": nodes[ACTION]["status"],
        "targetOriginalPrerequisiteStatuses": {n: nodes[n]["status"] for n in nodes[ACTION]["needs"]},
        "buildLogSha256": sha(log.read_bytes()), "outputs": outputs}
    receipt_hash = dump(meta, "baseline-verification.json", receipt)
    dump(out, "baseline-output-differences.json", {"baselineCommit": BASE, "changes": diffs,
        "baselineReceiptSha256": receipt_hash, "publishedFiles": published,
        "standaloneRunnableBaseline": False,
        "reconstruction": "Start with the exact BASE Git checkout and modes. Verify and restore the exported provenance, recover seven saved published files from BASE, and apply only hash-bound generated payloads. Check every materialization/output receipt; do not invent a baseline success or substitute compatibility for this actual builder receipt.",
        "gitModePreservation": "All original input/output modes are verified; later staging must preserve them.",
        "promotionPerformed": False, "proofAcceptance": False,
        "staticCompatibilityReceiptSha256": sha(safe(out, "selection-compatibility/selection-static-project-compatibility.json").read_bytes()),
        "finalFreshPublicationCIRequired": True})
    for name in ("baseline-verification.json", "materialization.json", "expected-git-blobs.json",
                 "expected-git-modes.json", "published/manifest.json"):
        write(out, "snapshot-provenance/" + name, safe(meta, name).read_bytes())
    require(actual_files(base, (".git", "snapshot-provenance")) == set(base_tree),
            "Final baseline inventory changed")
    for name, row in inputs.items():
        require(sha(verified_bytes(base, name, base_tree[name])) == row["sha256"],
                "Final baseline input changed")
    files = {n: {"bytes": safe(out, n).stat().st_size, "sha256": sha(safe(out, n).read_bytes())}
             for n in sorted(actual_files(out))}
    require(len(files) <= 32 and sum(r["bytes"] for r in files.values()) <= 96 * 1024**2
            and all(r["bytes"] <= 32 * 1024**2 for r in files.values()),
            "Source-only report artifact exceeds bound")
    inventory = {"schema": "trine-selection-direct-git-baseline-reports/v1",
        "baselineCommit": BASE, "baselineTree": BASE_TREE, "proofSourceCommit": PROOF,
        "state": "BASELINE_BUILT_STATIC_PROJECT_COMPATIBILITY_OBSERVED_NOT_ACCEPTED",
        "files": files, "proofAcceptance": False, "promotionPerformed": False,
        "previousCIArtifactsOrLogsCopied": False, "gitHubWrites": False}
    dump(out, "inventory.json", inventory)
    require(len(actual_files(out)) <= 33 and
            sum(safe(out, n).stat().st_size for n in actual_files(out)) <= 97 * 1024**2,
            "Complete source-only artifact exceeds bound")
    for name in ("execution-identity.json", "snapshot-provenance/baseline-verification.json",
                 "selection-compatibility/selection-static-project-compatibility.json", "inventory.json"):
        emit(out, name)

if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        print("Selection baseline preparation refused: " + str(error), flush=True)
        raise SystemExit(1)
