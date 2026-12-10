#!/usr/bin/env python3
"""Export fixed b048 dependency bytes for diagnosis, without a mathematical build.

The complete standard checkpoint is authenticated by the unchanged controller.
Pinned Lake --no-build chooses exact source-compatible native cache recipes.
Configuration loading is separate from mathematical source compilation.
Nothing here establishes proof, fresh-root, or action acceptance.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
SOURCE = "b04852ffd796549a1ed70b2445fc0f5987f8464c"
REVIEWED_EXPORT = "cc5c3524879ece74f830523f1fec31c4ef5c6c71"
PROOF = "3407bd78eb57402ce7494bef59ce6c4c443e9353"
WORKFLOW_BLOB = "7e81aef1116a9f1b981ebf039586227ca393db9a"
WORKFLOW_PATH = ".github/workflows/relative-parameter-fredholm-validation-23c584.yml"
TRIGGER_BRANCH = "codex/23c584-fredholm-diagnostic-cache"
ABI = "46bc52e7df9951794fac271d46a5013a"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PROVIDER = {
    "run_id": 48616803581, "run_attempt": 1, "job_id": 149403859764,
    "workflow_id": 448439328, "artifact_id": 16444574827,
    "source_commit": SOURCE, "proof_commit": PROOF,
    "outer_bytes": 3912493799,
    "outer_sha256": "aa67eeb7bfd694657696ac6537daf59bf9311c95be338102b06686dae534e312",
    "inner_bytes": 3912493441,
    "inner_sha256": "d6135e7b55ae768197f7bba18897322fb6fcfbc61e1680ff9853dceb14fea590",
    "inventory_files": 107399,
}
INVENTORIES = {
    "project-import-modules.txt": (2334, 106039, "bf4780ba2e9ad3ef297a53d3a0e26f554f0087507aec12e2fe4a130d8d941b45"),
    "missing-package-import-modules.txt": (44, 2226, "f17f287b3e33a9291dbadf1d082ea952ead4e2d4e604a6a58493e36e0da4bde9"),
}
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
MAX_PART_BYTES = 63 * 1024**2  # Leaves >=1 MiB for the provider ZIP envelope.
MAX_PARTS = 40  # Includes the metadata part00.
GROUP_BUDGET = MAX_PART_BYTES - 1024**2
PREFIX = re.compile(r"(?:JainFirst|Mathlib|TauCeti)(?:/[A-Za-z_][A-Za-z_0-9']*)+")
HEX16 = re.compile(r"[0-9a-f]{16}")
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
SCHEMA = "fredholm-b048-diagnostic-dependency-export-v1"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def canonical(name):
    p = PurePosixPath(name)
    return bool(name) and not p.is_absolute() and ".." not in p.parts and p.as_posix() == name and "\\" not in name


def write_new(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as output:
        output.write(raw)


def read_json(path, limit=64 * 1024**2):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= limit, f"Invalid JSON file: {path.name}")
    return json.loads(path.read_bytes())


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo, text=True, timeout=120).strip()


def api(endpoint):
    raw = subprocess.check_output(["gh", "api", endpoint], timeout=120)
    require(len(raw) <= 16 * 1024**2, "Oversized provider metadata")
    return json.loads(raw)


def run_logged(command, repo, env, log, timeout):
    require(not log.exists(), f"Existing diagnostic log: {log.name}")
    with log.open("xb") as output:
        result = subprocess.run(command, cwd=repo, env=env, stdout=output, stderr=subprocess.STDOUT, timeout=timeout)
    return result.returncode


def load_control(repo, request_path):
    control = read_json(request_path, 256 * 1024)
    require(control["schema"] == SCHEMA and control["acceptance"] == "diagnostic-transport-only", "Unexpected request scope")
    require(control["provider"] == PROVIDER and control["compiler_sha256"] == COMPILER and control["abi_key"] == ABI,
            "Fixed provider/compiler identity differs")
    require(control["trigger_branch"] == TRIGGER_BRANCH and control["max_parts"] == MAX_PARTS
            and control["max_part_bytes"] == MAX_PART_BYTES, "Fixed execution bounds differ")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF_NAME") == TRIGGER_BRANCH
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Not the one reviewed branch execution")
    head = git(repo, "rev-parse", "HEAD")
    require(head == os.environ["GITHUB_SHA"]
            and git(repo, "rev-list", "--parents", "-n", "1", head).split() == [head, REVIEWED_EXPORT]
            and git(repo, "rev-list", "--parents", "-n", "1", REVIEWED_EXPORT).split() == [REVIEWED_EXPORT, SOURCE],
            "Exporter is not the exact sole child of reviewed cc5c, whose sole parent is b048")
    changes = git(repo, "diff", "--name-status", SOURCE, head).splitlines()
    require(sorted(changes) == sorted("A\t" + p for p in control["allowed_added_paths"]), "Unexpected exporter tree delta")
    require(sha(Path(__file__).resolve()) == control["helper_sha256"], "Helper source hash differs")
    require(len(control["source_bindings"]) == 50, "Wrong original source guard count")
    for name, pin in control["source_bindings"].items():
        require(canonical(name), "Unsafe source path")
        raw = (repo / name).read_bytes()
        require(git_blob(raw) == pin["git_blob"] and hashlib.sha256(raw).hexdigest() == pin["sha256"],
                f"Original guarded source changed: {name}")
    selected = []
    for name, (count, size, digest) in INVENTORIES.items():
        path = request_path.parent / name
        raw = path.read_bytes()
        require(len(raw) == size and hashlib.sha256(raw).hexdigest() == digest, f"Inventory bytes differ: {name}")
        rows = raw.decode("ascii").splitlines()
        require(len(rows) == len(set(rows)) == count and rows == sorted(rows), f"Inventory count/order differs: {name}")
        require(all(PREFIX.fullmatch(m) and canonical(m) for m in rows), f"Unsafe module prefix: {name}")
        if name.startswith("project"):
            require(all(m.startswith("JainFirst/") for m in rows), "Non-project prefix in project inventory")
        else:
            require(sum(m.startswith("TauCeti/") for m in rows) == 42
                    and sum(m.startswith("Mathlib/") for m in rows) == 2, "Wrong external inventory scope")
        selected.extend(rows)
    require(len(selected) == len(set(selected)) == 2378, "Overlapping selected inventories")
    require("JainFirst/Unconditional/RelativeContinuationFredholm/MovingProduction" not in selected,
            "The failing source is not a dependency artifact")
    return control, selected


def provider_metadata(control):
    prefix = f"repos/{REPOSITORY}"
    meta = api(f"{prefix}/actions/artifacts/{PROVIDER['artifact_id']}")
    require(meta["id"] == PROVIDER["artifact_id"] and meta["size_in_bytes"] == PROVIDER["outer_bytes"]
            and meta["digest"] == "sha256:" + PROVIDER["outer_sha256"] and not meta["expired"], "Artifact metadata differs")
    require(meta["workflow_run"]["id"] == PROVIDER["run_id"] and meta["workflow_run"]["head_sha"] == SOURCE
            and meta["workflow_run"]["repository_id"] == REPOSITORY_ID, "Artifact producer differs")
    attempt = api(f"{prefix}/actions/runs/{PROVIDER['run_id']}/attempts/1")
    require(attempt["id"] == PROVIDER["run_id"] and attempt["run_attempt"] == 1
            and attempt["head_sha"] == SOURCE and attempt["workflow_id"] == PROVIDER["workflow_id"]
            and attempt["event"] == "push" and attempt["path"] == WORKFLOW_PATH
            and attempt["head_branch"] == "codex/23c584-parameter-fredholm-validation43"
            and attempt["status"] == "completed" and attempt["conclusion"] == "failure", "Producer attempt differs")
    jobs = api(f"{prefix}/actions/runs/{PROVIDER['run_id']}/attempts/1/jobs?per_page=100")
    require(jobs["total_count"] == len(jobs["jobs"]) == 1, "Unexpected producer attempt jobs")
    job = jobs["jobs"][0]
    require(job["id"] == PROVIDER["job_id"] and job["run_id"] == PROVIDER["run_id"]
            and job["status"] == "completed" and job["conclusion"] == "failure", "Producer job differs")
    steps = {s["name"]: s["conclusion"] for s in job["steps"]}
    for name in (
        "Verify the exact proof parent and owned source blobs", "Plan exactly the owned contribution",
        "Restore authenticated failed-build dependency progress",
        "Collect bounded current receipts, errors, and warnings",
        "Upload current diagnostic receipts before checkpoint packaging",
        "Package a portable checkpoint and complete logs", "Upload checkpoint",
    ):
        require(steps.get(name) == "success", f"Producer step did not succeed: {name}")
    require(steps.get("Incremental build and scoped fresh checks") == "failure", "Unexpected producer build result")
    infra = {p: control["source_bindings"][p]["git_blob"] for p in
             (*CONFIGS, "tools/lean/ci.py", "tools/lean/lean_gate.py", ".github/workflows/lean-ci.yml")}
    infra[WORKFLOW_PATH] = WORKFLOW_BLOB
    for path, expected in infra.items():
        body = api(f"{prefix}/contents/{path}?ref={SOURCE}")
        require(body["sha"] == expected, f"Producer infrastructure differs: {path}")
    return {"artifact": meta, "attempt": attempt, "job": job, "infrastructure_blobs": infra}


def restore_checkpoint(repo, state, output, control, provider):
    require(not state.exists(), "Diagnostic state must start empty")
    state.mkdir()
    toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    require(sha(toolchain / "bin/lean") == COMPILER, "Pinned compiler hash differs")
    key = subprocess.check_output([sys.executable, "tools/lean/ci.py", "--state", str(state), "key"],
                                  cwd=repo, text=True).strip()
    require(key == ABI, "Pinned standard-controller ABI differs")
    with tempfile.TemporaryDirectory(prefix="checkpoint-download-", dir=output) as directory:
        outer, inner = Path(directory) / "artifact.zip", Path(directory) / "checkpoint.tar.gz"
        with outer.open("xb") as target:
            subprocess.run(["gh", "api", "--method", "GET",
                            f"repos/{REPOSITORY}/actions/artifacts/{PROVIDER['artifact_id']}/zip"],
                           stdout=target, check=True, timeout=1800)
        require(outer.stat().st_size == PROVIDER["outer_bytes"] and sha(outer) == PROVIDER["outer_sha256"],
                "Complete provider ZIP bytes differ")
        with zipfile.ZipFile(outer) as archive:
            entries = archive.infolist()
            require(len(entries) == 2 and {x.filename for x in entries} == {"checkpoint.tar.gz", "checkpoint.sha256"}
                    and not any(x.is_dir() or stat.S_ISLNK(x.external_attr >> 16) or x.flag_bits & 1 for x in entries),
                    "Unsafe or unexpected checkpoint ZIP")
            fields = archive.read("checkpoint.sha256").decode("ascii").split()
            require(fields == [PROVIDER["inner_sha256"], "checkpoint.tar.gz"], "Inner checksum envelope differs")
            with archive.open("checkpoint.tar.gz") as source, inner.open("xb") as target:
                shutil.copyfileobj(source, target, length=1024 * 1024)
        require(inner.stat().st_size == PROVIDER["inner_bytes"] and sha(inner) == PROVIDER["inner_sha256"],
                "Complete inner archive bytes differ")
        outer.unlink()
        with tarfile.open(inner, "r|gz") as archive:
            entry = archive.next()
            require(entry is not None and entry.name == "checkpoint.json" and entry.isfile()
                    and entry.size <= 64 * 1024**2, "Invalid first checkpoint marker")
            raw_marker = archive.extractfile(entry).read()
        marker = json.loads(raw_marker)
        require(marker["schema"] == "jain-lean-checkpoint-v1" and marker["source_commit"] == SOURCE
                and len(marker["files_sha256"]) == PROVIDER["inventory_files"], "Checkpoint source/inventory differs")
        producer = marker["producer"]
        expected = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(PROVIDER["run_id"]),
                    "GITHUB_RUN_ATTEMPT": "1", "GITHUB_WORKFLOW_SHA": SOURCE,
                    "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": SOURCE}
        require(producer == expected and marker["identity"]["compiler_sha256"] == COMPILER, "Checkpoint producer differs")
        log = output / "standard-restore.log"
        code = run_logged([sys.executable, "tools/lean/ci.py", "--repo", str(repo), "--state", str(state),
                           "restore", str(inner), "--sha256", PROVIDER["inner_sha256"]],
                          repo, os.environ.copy(), log, 1800)
        require(code == 0, "Unchanged standard restore failed; see standard-restore.log")
        write_new(output / "checkpoint.json", raw_marker)
    # The only archive installer above is the unchanged pinned ci.py restore.
    run_tags = {PurePosixPath(n).parts[1] for n in marker["files_sha256"] if n.startswith("runs/")}
    require(len(run_tags) == 1, "Ambiguous checkpoint run tag")
    prior = state / "runs" / next(iter(run_tags))
    expected_receipts = control["producer_receipts_sha256"]
    for name, expected in expected_receipts.items():
        p = prior / name
        require(p.is_file() and sha(p) == expected, f"Original producer receipt differs: {name}")
    plan = read_json(prior / "plan.json")
    summary = read_json(prior / "summary.json")
    require(plan["source_commit"] == SOURCE and len(plan["roots"]) == 43 and len(plan["audits"]) == 6
            and plan["base"] is None and plan["comparison_base"] is None and plan["whole_project"] is False
            and plan["action"] == "continuation-analysis--parameter-fredholm"
            and summary["plan"] == plan and summary["status"] == "failed" and summary["acceptance"] == "none",
            "Original failed producer scope differs")
    return marker


def tree_blobs(repo, revision):
    raw = subprocess.check_output(["git", "ls-tree", "-r", "-z", revision], cwd=repo)
    result = {}
    for entry in raw.split(b"\0"):
        if not entry:
            continue
        left, name = entry.split(b"\t", 1)
        mode, kind, blob = left.decode().split()
        result[name.decode()] = (mode, kind, blob)
    return result


def source_snapshot(repo, selected):
    manifest = read_json(repo / "lake-manifest.json")
    require(manifest["packagesDir"] == ".lake/packages", "Unexpected package source root")
    roots = {"jain_first": (repo, SOURCE)}
    configs = {"lakefile.toml": {"sha256": sha(repo / "lakefile.toml"), "git_blob": git_blob((repo / "lakefile.toml").read_bytes())}}
    for package in manifest["packages"]:
        require(package["type"] == "git" and package.get("subDir") is None, "Unsupported locked package source")
        name, rev = package["name"], package["rev"]
        require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name) is not None, "Unsafe package name")
        directory = repo / manifest["packagesDir"] / name
        require(git(directory, "rev-parse", "HEAD") == rev, f"Locked package revision differs: {name}")
        require(not git(directory, "status", "--porcelain", "--untracked-files=no"), f"Tracked package source changed: {name}")
        roots[name] = directory, rev
        config = directory / package["configFile"]
        raw = config.read_bytes()
        require(b"enableArtifactCache" not in raw, f"Package explicitly mentions artifact-cache override: {name}")
        configs[str(config.relative_to(repo))] = {"sha256": hashlib.sha256(raw).hexdigest(), "git_blob": git_blob(raw), "revision": rev}
    require(b"enableArtifactCache" not in (repo / "lakefile.toml").read_bytes(), "Root cache override is not default read-only")
    trees = {name: tree_blobs(path, rev) for name, (path, rev) in roots.items() if name in ("jain_first", "TauCeti", "mathlib")}
    sources = {}
    for prefix in selected:
        package = "jain_first" if prefix.startswith("JainFirst/") else "TauCeti" if prefix.startswith("TauCeti/") else "mathlib"
        directory, revision = roots[package]
        relative = prefix + ".lean"
        entry = trees[package].get(relative)
        require(entry is not None and entry[0] == "100644" and entry[1] == "blob", f"Missing ordinary locked source: {prefix}")
        path = directory / relative
        require(path.is_file() and not path.is_symlink(), f"Unsafe source file: {prefix}")
        raw = path.read_bytes()
        require(git_blob(raw) == entry[2], f"Source bytes differ from locked Git tree: {prefix}")
        sources[prefix] = {"package": package, "revision": revision, "path": str(path.relative_to(repo)),
                           "git_blob": entry[2], "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
    return {"sources": sources, "package_configs": configs, "package_revisions": {k: v[1] for k, v in roots.items()}}


def expected_cache(marker):
    prefix = f"cache/{ABI}/"
    return {name: value for name, value in marker["files_sha256"].items() if name.startswith(prefix)}


def check_cache(state, marker):
    expected = expected_cache(marker)
    base = state / "cache" / ABI
    seen = set()
    for path in base.rglob("*"):
        require(not path.is_symlink(), "Symlink in original diagnostic cache")
        if path.is_file():
            name = path.relative_to(state).as_posix()
            require(name in expected and sha(path) == expected[name], f"Original cache bytes changed: {name}")
            seen.add(name)
    require(seen == set(expected), "Original cache file inventory changed")
    return len(seen)


def freeze_cache(state):
    root = state / "cache" / ABI
    paths = list(root.rglob("*"))
    for path in paths:
        require(not path.is_symlink(), "Symlink before freezing diagnostic cache")
        if path.is_file():
            path.chmod(0o444)
    for path in sorted((p for p in paths if p.is_dir()), key=lambda p: len(p.parts), reverse=True):
        path.chmod(0o555)
    root.chmod(0o555)


def materialize(repo, state, output, selected):
    env = os.environ.copy()
    for key in ("LAKE_ARTIFACT_CACHE", "LEAN", "LEAN_SYSROOT", "LAKE_OVERRIDE_LEAN", "JAIN_REAL_LEAN"):
        env.pop(key, None)
    env["LAKE_RESTORE_ARTIFACTS"] = "true"
    env["LAKE_CACHE_DIR"] = str(state / "cache" / ABI)
    freeze_cache(state)
    # This loads locked package/configuration sources; it is not a mathematical build.
    code = run_logged(["lake", "--keep-toolchain", "env", "true"], repo, env,
                      output / "configuration-load.log", 1200)
    require(code == 0, "Locked package/configuration loading failed")
    before = source_snapshot(repo, selected)
    command = ["lake", "--no-ansi", "--no-build", "build"] + ["+" + m.replace("/", ".") + ":irArts" for m in selected]
    code = run_logged(command, repo, env, output / "native-no-build.log", 1800)
    require(code == 0, f"Pinned native --no-build could not restore the exact dependency cohort (exit {code})")
    after = source_snapshot(repo, selected)
    require(after == before, "Selected sources or package configurations changed during restoration")
    return before, {"command": command, "exit_code": code, "cache_default": "readable, not writable; no override in any locked configuration",
                    "LAKE_ARTIFACT_CACHE": "unset", "LAKE_RESTORE_ARTIFACTS": "true",
                    "mathematical_build_fallback": False, "configuration_loading_recorded_separately": True,
                    "log_sha256": sha(output / "native-no-build.log")}


def output_descriptors(data):
    o = data["o"]
    require(isinstance(o, list), "Native olean descriptors must be an array")
    if len(o) == 1:
        require(data.get("m") is False, "Non-module tuple must have the native false module flag")
        result = {".olean": o[0]}
    else:
        require(len(o) == 3 and data.get("m") is True, "Invalid three-companion olean tuple")
        result = dict(zip((".olean", ".olean.server", ".olean.private"), o))
    result[".ilean"] = data["i"]
    for key, suffix in (("r", ".ir"), ("rs", ".ir.sig")):
        if data.get(key) is not None:
            result[suffix] = data[key]
    require((".ir" in result) == (".ir.sig" in result), "Incomplete native IR companion pair")
    for suffix, name in result.items():
        require(isinstance(name, str) and re.fullmatch(r"[0-9a-f]{16}" + re.escape(suffix), name),
                f"Unsafe native artifact descriptor: {suffix}")
    return result


def selected_outputs(repo, state, selected, marker, snapshot):
    records, files = {}, []
    cache = state / "cache" / ABI
    for prefix in selected:
        source = snapshot["sources"][prefix]
        package = source["package"]
        package_root = repo if package == "jain_first" else repo / ".lake/packages" / package
        base = package_root / ".lake/build/lib/lean"
        trace_path = base / (prefix + ".trace")
        trace = read_json(trace_path, 4 * 1024**2)
        require(trace.get("synthetic") is True and HEX16.fullmatch(trace["depHash"]), f"Not a native cache fetch trace: {prefix}")
        recipe_member = f"cache/{ABI}/outputs/{package}/{trace['depHash']}.json"
        recipe_path = state / recipe_member
        require(recipe_member in marker["files_sha256"] and sha(recipe_path) == marker["files_sha256"][recipe_member],
                f"Selected native recipe absent from authenticated checkpoint: {prefix}")
        recipe = read_json(recipe_path, 4 * 1024**2)
        require(recipe["schemaVersion"] == "2026-02-25" and trace["outputs"] == recipe["data"],
                f"Native fetch trace/output recipe differs: {prefix}")
        descriptors = output_descriptors(recipe["data"])
        outputs = {}
        for suffix in SUFFIXES:
            path = base / (prefix + suffix)
            if suffix not in descriptors:
                require(not path.exists(), f"Unbound companion appeared: {prefix}{suffix}")
                continue
            member = f"cache/{ABI}/artifacts/{descriptors[suffix]}"
            require(member in marker["files_sha256"], f"Companion absent from original checkpoint: {prefix}{suffix}")
            require(path.is_file() and not path.is_symlink(), f"Required restored companion missing: {prefix}{suffix}")
            digest = sha(path)
            require(digest == marker["files_sha256"][member] == sha(state / member),
                    f"Restored companion differs from authenticated original bytes: {prefix}{suffix}")
            destination = ("overlay/project/" if package == "jain_first" else f"overlay/packages/{package}/") + prefix + suffix
            item = {"path": destination, "bytes": path.stat().st_size, "sha256": digest,
                    "checkpoint_member": member, "module": prefix, "suffix": suffix}
            outputs[suffix] = item
            files.append((item, path))
        ilean = read_json(base / (prefix + ".ilean"), 64 * 1024**2)
        require(ilean["module"] == prefix.replace("/", ".") and ilean["version"] == 5,
                f"Restored ilean module identity differs: {prefix}")
        records[prefix] = {"source": source, "trace_sha256": sha(trace_path), "trace": trace,
                           "recipe_member": recipe_member, "recipe_sha256": marker["files_sha256"][recipe_member],
                           "recipe": recipe, "outputs": outputs,
                           "not_supplied_companions": [s for s in SUFFIXES if s not in outputs]}
    require(len(records) == 2378 and len({r["path"] for r, _ in files}) == len(files), "Incomplete/duplicate export selection")
    return records, files


def allocate_parts(files):
    groups, current, total = [], [], 0
    for item, path in files:
        # Bound PAX headers, tar padding, and the final gzip envelope conservatively.
        cost = ((item["bytes"] + 511) // 512) * 512 + 2048
        require(cost <= GROUP_BUDGET, f"Single selected companion exceeds the bounded part budget: {item['path']}")
        if current and total + cost > GROUP_BUDGET:
            groups.append(current)
            current, total = [], 0
        current.append((item, path))
        total += cost
    if current:
        groups.append(current)
    require(len(groups) + 1 <= MAX_PARTS, "Exact selected companion set exceeds forty bounded parts")
    return groups


def make_part(path, members):
    seen = set()
    with path.open("xb") as target, gzip.GzipFile(filename="", mode="wb", fileobj=target, compresslevel=1, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as archive:
            for name, source in members:
                require(canonical(name) and name not in seen, "Unsafe or duplicate transfer member")
                seen.add(name)
                require(source.is_file() and not source.is_symlink(), f"Unsafe transfer source: {name}")
                entry = tarfile.TarInfo(name)
                entry.size = source.stat().st_size
                entry.mode, entry.mtime, entry.uid, entry.gid = 0o444, 0, 0, 0
                entry.uname = entry.gname = ""
                with source.open("rb") as reader:
                    archive.addfile(entry, reader)
    require(path.stat().st_size <= MAX_PART_BYTES, "Compressed part exceeds the provider-envelope-safe bound")
    return {"file": path.name, "bytes": path.stat().st_size, "sha256": sha(path), "members": sorted(seen)}


def export_parts(repo, output, request_path, control, marker, provider, snapshot, native, records, files, unchanged):
    parts = output / "parts"
    parts.mkdir()
    groups = allocate_parts(files)
    data_parts = []
    for number, group in enumerate(groups, 1):
        result = make_part(parts / f"part{number:02d}.tar.gz", [(item["path"], path) for item, path in group])
        for item, _ in group:
            item["part"] = result["file"]
        data_parts.append(result)
    for item, path in files:
        require(sha(path) == item["sha256"], f"Export source changed while packing: {item['path']}")
    report = {"schema": SCHEMA, "acceptance": "diagnostic-transport-only",
              "status": "complete-authenticated-dependency-export", "proof_acceptance": False,
              "provider": provider, "fixed_provider": PROVIDER, "compiler_sha256": COMPILER, "abi_key": ABI,
              "exporter": {"source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
                           "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "branch": TRIGGER_BRANCH},
              "source_commit": SOURCE, "proof_commit": PROOF, "selected_project_modules": 2334,
              "selected_package_modules": 44, "selected_modules": len(records), "selected_companions": len(files),
              "entire_checkpoint_files_authenticated_by_unchanged_controller": PROVIDER["inventory_files"],
              "original_cache_file_count_unchanged": unchanged,
              "source_and_package_configurations_unchanged": True,
              "mathematical_source_build": False, "configuration_loading_recorded_separately": True,
              "native_restoration": native, "source_snapshot": snapshot, "modules": records,
              "files": {item["path"]: {k: v for k, v in item.items() if k != "path"} for item, _ in files},
              "data_parts": data_parts, "total_parts_including_metadata": len(data_parts) + 1,
              "part_file_limit_bytes": MAX_PART_BYTES, "provider_artifact_limit_bytes": 64 * 1024**2,
              "consumer_requirement": "Use these only in a fresh diagnostic namespace. Do not prepend a partial Mathlib/TauCeti directory or overwrite shared caches; bind all retained donor companions separately."}
    write_new(output / "export-report.json", encode(report))
    metadata = [("metadata/export-report.json", output / "export-report.json"),
                ("metadata/checkpoint.json", output / "checkpoint.json"),
                ("metadata/request.json", request_path),
                ("metadata/standard-restore.log", output / "standard-restore.log"),
                ("metadata/configuration-load.log", output / "configuration-load.log"),
                ("metadata/native-no-build.log", output / "native-no-build.log")]
    metadata.extend(("metadata/" + name, request_path.parent / name) for name in INVENTORIES)
    require(sum(p.stat().st_size for _, p in metadata) < GROUP_BUDGET, "Complete metadata exceeds its bounded part budget")
    meta = make_part(parts / "part00.tar.gz", metadata)
    index = {"schema": SCHEMA, "acceptance": "diagnostic-transport-only", "status": report["status"],
             "parts": [meta, *data_parts], "report_sha256": sha(output / "export-report.json"),
             "module_count": 2378, "companion_count": len(files)}
    write_new(output / "part-index.json", encode(index))
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
            stream.write(f"part_count={len(groups) + 1}\n")
    print("DIAGNOSTIC_EXPORT_INDEX " + json.dumps(index, sort_keys=True))
    return index


def failure_packet(output, error):
    output.mkdir(exist_ok=True)
    report = {"schema": SCHEMA, "acceptance": "none", "status": "incomplete-failed-diagnostic-export",
              "proof_acceptance": False, "error_type": type(error).__name__, "message": str(error)[:16384]}
    path = output / "failure.json"
    path.write_bytes(encode(report))
    parts = output / "parts"
    parts.mkdir(exist_ok=True)
    metadata = parts / "part00.tar.gz"
    if not metadata.exists():
        make_part(metadata, [("metadata/failure.json", path)])
    print("DIAGNOSTIC_EXPORT_FAILED " + json.dumps(report, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", type=Path, required=True)
    args = parser.parse_args()
    repo = Path.cwd().resolve()
    output = repo / ".fredholm-diagnostic-export-23c584"
    require(not output.exists(), "Diagnostic export output must be new")
    output.mkdir()
    state = repo / ".fredholm-diagnostic-state-23c584"
    try:
        request = args.request.resolve()
        control, selected = load_control(repo, request)
        provider = provider_metadata(control)
        marker = restore_checkpoint(repo, state, output, control, provider)
        before_count = check_cache(state, marker)
        snapshot, native = materialize(repo, state, output, selected)
        records, files = selected_outputs(repo, state, selected, marker, snapshot)
        after_count = check_cache(state, marker)
        require(before_count == after_count, "Original cache inventory count changed")
        for name, pin in control["source_bindings"].items():
            require(sha(repo / name) == pin["sha256"], f"Guarded source changed during export: {name}")
        export_parts(repo, output, request, control, marker, provider, snapshot, native, records, files, after_count)
        return 0
    except Exception as error:
        failure_packet(output, error)
        return 1


if __name__ == "__main__":
    sys.exit(main())
