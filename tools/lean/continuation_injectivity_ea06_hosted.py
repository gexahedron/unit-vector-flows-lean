#!/usr/bin/env python3
"""Pinned hosted fallback: native hydration, seven prerequisites, thirteen fresh roots.

No general Lake build is allowed. A native --no-build --rehash probe must
qualify every inherited dependency first. Only seven explicitly named extra
prerequisites may then compile. The unchanged common _strict checks all
thirteen owned implementation/audit roots. Raw failure evidence is preserved.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import inspect
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import traceback
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-injectivity-ea06"
PROOF = "464dd537240853d278e3bb76c383ebbff0ecc14e"
ACTION = "continuation-maps--breaking-injectivity"
PREFIX = "JainFirst.Unconditional.ContinuationInjectivity."
MANIFEST = "ci/lean/contributions/continuation-injectivity-ea06.json"
HELPER = "tools/lean/continuation_injectivity_ea06_hosted.py"
WORKFLOW = ".github/workflows/continuation-injectivity-ea06.yml"
OWNED = sorted(PREFIX + n for n in (
    "Alignment", "Injectivity", "KernelPhase", "ManifoldShiftIntegral", "Paper",
    "PhaseKernel", "PhysicalMaps", "ReferenceDerivative", "RetainedAlignment",
    "RetainedFamilies", "RetainedInjectivity", "SameReference", "Audit"))
EXTRA = sorted((
    "JainFirst.Analysis.SmoothBoundedObservationIntegral",
    "JainFirst.Floer.StripFiniteWindowSeparation",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesAmbient",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesGraph",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical",
    "JainFirst.Unconditional.ContinuationJets.Displacement",
    "JainFirst.Unconditional.Gluing.StripTranslationContinuity"))
BASELINE_ROOT = "JainFirst.Unconditional.ContinuationBreakingFrames.Paper"
BASELINE_COUNT = 3082
# Exactly the package roots directly introduced by OWNED and EXTRA.
EXTERNAL_ROOTS = sorted((
    "Mathlib.Analysis.Calculus.ContDiff.Operations",
    "Mathlib.MeasureTheory.Function.Holder",
    "Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving",
    "Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions",
    "Mathlib.MeasureTheory.Integral.Bochner.Basic",
    "Mathlib.MeasureTheory.Integral.Bochner.L1",
    "Mathlib.Topology.ContinuousMap.Bounded.Normed",
    "TauCeti.Geometry.Manifold.ContMDiff.MFDeriv",
    "TauCeti.Geometry.Manifold.ContMDiffMap.Extension",
    "TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective"))
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
RUN, ATTEMPT, ARTIFACT = 48169698680, 1, 16223281123
DONOR = "8dff0128950400292d98f16e584be93e058ac31e"
ARTIFACT_NAME = "lean-checkpoint-1"
ZIP_BYTES, ARCHIVE_BYTES, CHECKPOINT_FILES = 3599096777, 3599096419, 101476
ZIP_SHA256 = "c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
ARCHIVE_SHA256 = "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
ABI = "46bc52e7df9951794fac271d46a5013a"
COMPILER_SHA256 = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
RUNTIME_SHA256 = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
RUNTIME_BYTES = 607649028
RUNTIME_PREFIX = "lean-4.36.0-linux"
CONTROLS = {
    "AGENTS.md": "403ef4f2862ac2d094e7c4c25f04362bfad9e77d5cf5fd17ffbbfd17b814defc",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
}
HEADROOM = 6 * 1024**3


def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def get(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def load_ci(repo):
    spec = importlib.util.spec_from_file_location("ea06_common_ci", repo / "tools/lean/ci.py")
    ci = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(ci)
    return ci


def validate_scope(spec):
    if (spec.get("action") != ACTION or spec.get("audits") != [PREFIX + "Audit"]
            or sorted(spec.get("roots", [])) != sorted(set(OWNED) - {PREFIX + "Audit"})):
        raise ValueError("The exact twelve implementation roots and exhaustive Audit are required")


def source_pin(repo):
    if get(["git", "rev-parse", "HEAD"], repo) != PROOF:
        raise ValueError("Wrong pinned proof checkout")
    if get(["git", "status", "--porcelain", "--untracked-files=all"], repo):
        raise ValueError("Pinned proof checkout has dirty or untracked nonignored files")
    if (repo / "lakefile.lean").exists() or (repo / "lakefile.lean").is_symlink():
        raise ValueError("Unexpected alternative Lake configuration")
    for name, expected in CONTROLS.items():
        if sha(repo / name) != expected:
            raise ValueError("Original common controller/configuration changed: " + name)
    validate_scope(json.loads((repo / MANIFEST).read_text()))
    actual = sorted(PREFIX + p.stem for p in
        (repo / "JainFirst/Unconditional/ContinuationInjectivity").glob("*.lean"))
    if actual != OWNED:
        raise ValueError("Owned source directory differs from the thirteen-root scope")


def controls(repo, out):
    source_pin(repo)
    controller = Path(__file__).resolve().parents[2]
    head = get(["git", "rev-parse", "HEAD"], controller)
    expected = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted",
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_EVENT_NAME": "push",
        "GITHUB_REF": "refs/heads/" + BRANCH, "GITHUB_SHA": head}
    if any(os.environ.get(k) != v for k, v in expected.items()):
        raise ValueError("Unexpected hosted controller producer")
    for name in (HELPER, WORKFLOW):
        committed = subprocess.check_output(["git", "show", head + ":" + name], cwd=controller)
        if hashlib.sha256(committed).hexdigest() != sha(controller / name):
            raise ValueError("Controller differs from immutable Git source: " + name)
    real = Path(os.environ.get("JAIN_REAL_LEAN") or
        (Path(get(["lean", "--print-prefix"], repo)) / "bin/lean"))
    runtime = Path(os.environ["JAIN_INJECTIVITY_RUNTIME_ROOT"]).resolve()
    if (sha(real) != COMPILER_SHA256 or real.resolve() != (runtime / "bin/lean").resolve()
            or Path(shutil.which("lake") or "").resolve() != (runtime / "bin/lake").resolve()):
        raise ValueError("Wrong official Lean compiler")
    verify_runtime(out)
    write(out / "runner-provenance.json", {
        "acceptance": "none", "proof_commit": PROOF, "controller_commit": head,
        "controller_files": {p: sha(controller / p) for p in (HELPER, WORKFLOW)},
        "common_controls": {p: sha(repo / p) for p in CONTROLS},
        "local_ci_sha256": sha(repo / "tools/lean/local_ci.py"),
        "compiler_sha256": sha(real), "action": ACTION, "owned_roots": OWNED,
        "runtime_qualification_sha256": sha(out / "runtime-qualification.json"),
        "allowed_new_prerequisites": EXTRA, "inherited_project_count": BASELINE_COUNT,
        "cold_project_compilation_permitted": False,
        "prior_native_qualification": {
            "proof": "0ac9ed514b9c7d2f98629ae96fb9babfed430372", "run": 48236704589,
            "manifest_sha256": "9039886e9de6ee88bcc85a40200ea0170920caa40da14abb5064c9850f57491b",
            "use": "historical feasibility only; this job requalifies the original native donor"},
        "workflow": {k: os.environ.get(k) for k in ("GITHUB_REPOSITORY", "GITHUB_SHA",
            "GITHUB_WORKFLOW_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME")}})


def qualify_runtime(out):
    """Bind every installed byte/link to the authenticated official release."""
    archive = Path(os.environ["JAIN_INJECTIVITY_RUNTIME_ARCHIVE"])
    root = Path(os.environ["JAIN_INJECTIVITY_RUNTIME_ROOT"]).resolve()
    if archive.stat().st_size != RUNTIME_BYTES or sha(archive) != RUNTIME_SHA256:
        raise ValueError("Official full runtime archive differs")
    entries = {}
    process = subprocess.Popen(["zstd", "-dc", str(archive)], stdout=subprocess.PIPE)
    assert process.stdout is not None
    try:
        with tarfile.open(fileobj=process.stdout, mode="r|") as tar:
            for member in tar:
                parts = PurePosixPath(member.name).parts
                if not parts or parts[0] != RUNTIME_PREFIX or ".." in parts:
                    raise ValueError("Unexpected official runtime member path")
                relative = PurePosixPath(*parts[1:]).as_posix()
                path = root / relative
                if member.isdir():
                    if not path.is_dir() or path.is_symlink():
                        raise ValueError("Runtime directory differs")
                    continue
                if relative in entries:
                    raise ValueError("Duplicate official runtime member")
                if member.isfile():
                    stream = tar.extractfile(member)
                    assert stream is not None
                    digest = hashlib.file_digest(stream, "sha256").hexdigest()
                    if (not path.is_file() or path.is_symlink() or sha(path) != digest
                            or path.stat().st_mode & 0o777 != member.mode & 0o777):
                        raise ValueError("Installed runtime file differs from official archive: " + relative)
                    entries[relative] = {"kind": "file", "sha256": digest, "mode": member.mode & 0o777}
                elif member.issym():
                    if (not path.is_symlink() or os.readlink(path) != member.linkname
                            or not path.resolve().is_relative_to(root)):
                        raise ValueError("Official runtime symbolic link differs or escapes")
                    entries[relative] = {"kind": "symlink", "target": member.linkname}
                elif member.islnk():
                    target = PurePosixPath(member.linkname)
                    if not target.parts or target.parts[0] != RUNTIME_PREFIX or ".." in target.parts:
                        raise ValueError("Official runtime hardlink escapes")
                    original = root.joinpath(*target.parts[1:])
                    if not path.is_file() or path.is_symlink() or sha(path) != sha(original):
                        raise ValueError("Official runtime hardlink differs")
                    entries[relative] = {"kind": "file", "sha256": sha(path), "mode": member.mode & 0o777}
                else:
                    raise ValueError("Nonregular official runtime member")
    finally:
        process.stdout.close()
        result = process.wait()
    if result:
        raise ValueError("Official runtime decompression failed")
    actual = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file() or p.is_symlink()}
    if actual != set(entries) or sha(root / "bin/lean") != COMPILER_SHA256:
        raise ValueError("Installed official runtime inventory differs")
    write(out / "runtime-qualification.json", {"official_archive_sha256": RUNTIME_SHA256,
        "official_archive_bytes": RUNTIME_BYTES, "release_asset": 755416458,
        "root": str(root), "entries": entries, "acceptance": "runtime-identity-only"})


def verify_runtime(out):
    qualification = out / "runtime-qualification.json"
    if sha(qualification) != os.environ["JAIN_INJECTIVITY_RUNTIME_QUAL_SHA256"]:
        raise ValueError("Original runtime qualification snapshot changed")
    record = json.loads(qualification.read_text())
    root = Path(os.environ["JAIN_INJECTIVITY_RUNTIME_ROOT"]).resolve()
    if record["root"] != str(root) or record["official_archive_sha256"] != RUNTIME_SHA256:
        raise ValueError("Wrong qualified official runtime")
    actual = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file() or p.is_symlink()}
    if actual != set(record["entries"]):
        raise ValueError("Official runtime inventory changed")
    for relative, row in record["entries"].items():
        path = root / relative
        if row["kind"] == "file":
            if path.is_symlink() or sha(path) != row["sha256"] or path.stat().st_mode & 0o777 != row["mode"]:
                raise ValueError("Official runtime bytes or mode changed: " + relative)
        elif not path.is_symlink() or os.readlink(path) != row["target"]:
            raise ValueError("Official runtime link changed: " + relative)


def validate_donor(run, artifact):
    expected = {"id": RUN, "run_attempt": ATTEMPT, "head_sha": DONOR,
        "head_branch": "main", "event": "push", "status": "completed",
        "conclusion": "success", "path": ".github/workflows/lean-ci.yml"}
    if (any(run.get(k) != v for k, v in expected.items())
            or any(run.get(k, {}).get("full_name") != REPOSITORY for k in ("repository", "head_repository"))):
        raise ValueError("Pinned official donor run differs")
    expected = {"id": ARTIFACT, "name": ARTIFACT_NAME, "expired": False,
        "size_in_bytes": ZIP_BYTES, "digest": "sha256:" + ZIP_SHA256}
    producer = artifact.get("workflow_run", {})
    if (any(artifact.get(k) != v for k, v in expected.items())
            or producer.get("id") != RUN or producer.get("head_sha") != DONOR
            or producer.get("repository_id") != 1477884363
            or producer.get("head_repository_id") != 1477884363):
        raise ValueError("Pinned official donor artifact differs")


def fetch(repo, state, out, ci):
    identity = ci.identity(repo)
    if ci.abi_key(identity) != ABI or identity["compiler_sha256"] != COMPILER_SHA256:
        raise ValueError("Donor compiler/configuration ABI differs")
    write(out / "identity.json", identity)
    def api(endpoint, name):
        raw = subprocess.check_output(["gh", "api", "repos/" + REPOSITORY + "/" + endpoint], cwd=repo)
        (out / name).write_bytes(raw)
        return json.loads(raw)
    run = api(f"actions/runs/{RUN}/attempts/{ATTEMPT}", "donor-run.json")
    artifact = api(f"actions/artifacts/{ARTIFACT}", "donor-artifact.json")
    validate_donor(run, artifact)
    if shutil.disk_usage(state).free < ZIP_BYTES + ARCHIVE_BYTES + HEADROOM:
        raise ValueError("Insufficient disk for authenticated transport and proof work")
    with tempfile.TemporaryDirectory(prefix="ea06-donor-", dir=state) as directory:
        outer, archive = Path(directory) / "artifact.zip", Path(directory) / "checkpoint.tar.gz"
        with outer.open("xb") as stream:
            subprocess.run(["gh", "api", "repos/" + REPOSITORY +
                f"/actions/artifacts/{ARTIFACT}/zip"], cwd=repo, stdout=stream, check=True)
        if outer.stat().st_size != ZIP_BYTES or sha(outer) != ZIP_SHA256:
            raise ValueError("Original donor ZIP integrity differs")
        with zipfile.ZipFile(outer) as zipped:
            entries = zipped.infolist()
            if (len(entries) != 2 or {e.filename for e in entries} !=
                    {"checkpoint.tar.gz", "checkpoint.sha256"}
                    or any(e.is_dir() or e.flag_bits & 1 or
                        stat.S_IFMT(e.external_attr >> 16) not in (0, stat.S_IFREG) for e in entries)
                    or zipped.getinfo("checkpoint.tar.gz").file_size != ARCHIVE_BYTES
                    or zipped.getinfo("checkpoint.sha256").file_size > 256):
                raise ValueError("Unexpected checkpoint ZIP inventory")
            if zipped.read("checkpoint.sha256").decode("ascii").split() != [ARCHIVE_SHA256, "checkpoint.tar.gz"]:
                raise ValueError("Pinned donor checksum sidecar differs")
            with zipped.open("checkpoint.tar.gz") as src, archive.open("xb") as dst:
                shutil.copyfileobj(src, dst, length=1024 * 1024)
        outer.unlink()
        if sha(archive) != ARCHIVE_SHA256 or archive.stat().st_size != ARCHIVE_BYTES:
            raise ValueError("Pinned donor archive integrity differs")
        with tarfile.open(archive, "r|gz") as tar:
            first = tar.next()
            if first is None or first.name != "checkpoint.json" or not first.isfile() or first.size > 64 * 1024**2:
                raise ValueError("Invalid bounded checkpoint marker")
            raw = tar.extractfile(first).read()
            marker = json.loads(raw)
            unpacked, count = first.size, 1
            while (member := tar.next()) is not None:
                count += 1
                unpacked += member.size
                if unpacked > 64 * 1024**3:
                    raise ValueError("Checkpoint exceeds common extraction limit")
        expected_producer = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(RUN),
            "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": DONOR,
            "GITHUB_WORKFLOW_SHA": DONOR}
        if (marker.get("schema") != ci.SCHEMA or marker.get("identity") != identity
                or marker.get("source_commit") != DONOR or marker.get("producer") != expected_producer
                or marker.get("acceptance") != "cache-and-progress-only"
                or len(marker.get("files_sha256", {})) != CHECKPOINT_FILES or count != CHECKPOINT_FILES + 1):
            raise ValueError("Original checkpoint provenance differs")
        if shutil.disk_usage(state).free < unpacked + HEADROOM:
            raise ValueError("Insufficient disk for verified staging and bounded proof work")
        (out / "donor-checkpoint.json").write_bytes(raw)
        write(out / "resource-plan.json", {"unpacked_bytes": unpacked,
            "free_bytes": shutil.disk_usage(state).free, "headroom_bytes": HEADROOM})
        command = [sys.executable, str(repo / "tools/lean/ci.py"), "--repo", str(repo),
            "--state", str(state / "donor"), "--cache-dir", str(state / "cache"),
            "restore", str(archive), "--sha256", ARCHIVE_SHA256]
        code = ci.run_logged(command, repo, os.environ.copy(), out / "donor-restore.log")
        write(out / "donor-restore.json", {"command": command, "exit_code": code,
            "archive_sha256": ARCHIVE_SHA256, "zip_sha256": ZIP_SHA256,
            "donor_run": RUN, "donor_source": DONOR, "acceptance": "cache-progress-only"})
        if code:
            raise ValueError("Unchanged common donor restoration failed")


def common_environment(repo, state, ci):
    # This body is checked byte-for-byte against the unchanged common build.
    output, abi_key, HERE = ci.output, ci.abi_key, ci.HERE
    current = ci.identity(repo)
    cache = ci.cache_root(state) / ci.abi_key(current)
    cache.mkdir(parents=True, exist_ok=True)
    jobs, memory = 1, 10000
    original, copied = inspect.getsource(ci.build), inspect.getsource(common_environment)
    begin = '    env = os.environ.copy()\n'
    if copied[copied.index(begin):copied.index('    return env\n')] != original[
            original.index(begin):original.index('    summary = {')]:
        raise ValueError("Hydration environment differs from unchanged common build")
    env = os.environ.copy()
    env.update(LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true",
               LAKE_CACHE_DIR=str(cache))
    # Lake may start many dependency processes. Gate those processes across
    # workspaces sharing this cache, while leaving its incremental scheduler intact.
    prefix = Path(output(["lean", "--print-prefix"], repo))
    # Lake resolves LEAN back to <sysroot>/bin/lean. Give it a private view of
    # the official installation, with only that executable replaced by our gate.
    # All other files are read through links; the official toolchain is untouched.
    overlay = state / "toolchains" / abi_key(current)
    (overlay / "bin").mkdir(parents=True, exist_ok=True)
    for p in prefix.iterdir():
        if p.name != "bin" and not (overlay / p.name).exists():
            (overlay / p.name).symlink_to(p, target_is_directory=p.is_dir())
    for p in (prefix / "bin").iterdir():
        if p.name != "lean" and not (overlay / "bin" / p.name).exists():
            (overlay / "bin" / p.name).symlink_to(p)
    gate = overlay / "bin" / "lean"
    shutil.copyfile(HERE.with_name("lean_gate.py"), gate)
    gate.chmod(0o755)
    env.update(LEAN=str(gate), LEAN_SYSROOT=str(overlay), LAKE_OVERRIDE_LEAN="true",
               JAIN_REAL_LEAN=str(prefix / "bin" / "lean"),
               JAIN_LEAN_SLOTS=str(cache / "worker-slots"),
               JAIN_LEAN_JOBS=str(jobs), JAIN_LEAN_MEMORY_MIB=str(memory))
    return env


def graph(repo, roots, compiler):
    records, pending = {}, list(roots)
    while pending:
        module = pending.pop()
        if module in records:
            continue
        path = repo.joinpath(*module.split(".")).with_suffix(".lean")
        direct, packages, inputs = [], [], {}
        for name in get([compiler, "--src-deps", str(path)], repo).splitlines():
            source = Path(name)
            source = (source if source.is_absolute() else repo / source).resolve()
            if not source.is_file():
                raise ValueError("Missing original direct source: " + name)
            inputs[str(source)] = sha(source)
            if source.is_relative_to(repo / "JainFirst") or source == repo / "JainFirst.lean":
                direct.append(source.relative_to(repo).as_posix()[:-5].replace("/", "."))
            elif source.is_relative_to(repo / ".lake/packages"):
                relative = source.relative_to(repo / ".lake/packages")
                packages.append(Path(*relative.parts[1:]).as_posix()[:-5].replace("/", "."))
        records[module] = {"source": path.relative_to(repo).as_posix(), "source_sha256": sha(path),
            "project_imports": sorted(set(direct)), "package_imports": sorted(set(packages)), "source_inputs": inputs}
        pending.extend(direct)
    return records


def no_outputs(repo, modules):
    for module in modules:
        stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
        if any(stem.parent.glob(stem.name + ".*")):
            raise ValueError("Fresh-only module entered inherited namespace: " + module)


def check_sources(repo, records):
    for module, row in records.items():
        if sha(repo / row["source"]) != row["source_sha256"]:
            raise ValueError("Source changed during hosted validation: " + module)
        if any(not Path(p).is_file() or sha(p) != h for p, h in row["source_inputs"].items()):
            raise ValueError("Direct source input changed: " + module)


def package_inventory(repo):
    """Conservative complete library inventory, not a replacement import cache."""
    inventory = {}
    for package in json.loads((repo / "lake-manifest.json").read_text())["packages"]:
        path = repo / ".lake/packages" / package["name"]
        if package["type"] != "git" or get(["git", "rev-parse", "HEAD"], path) != package["rev"]:
            raise ValueError("Locked external package revision differs")
        if get(["git", "status", "--porcelain", "--untracked-files=all"], path):
            raise ValueError("Locked package has tracked or untracked source changes")
        library = path / ".lake/build/lib"
        for file in sorted(library.rglob("*")):
            if file.is_symlink() and file.is_dir():
                raise ValueError("Unexpected package library directory link")
            if file.is_file() or file.is_symlink():
                inventory[file.relative_to(repo).as_posix()] = {
                    "sha256": sha(file), "link": os.readlink(file) if file.is_symlink() else None}
    if not inventory:
        raise ValueError("Qualified external package libraries are absent")
    return inventory


def verify_overlay(repo, state):
    runtime = Path(os.environ["JAIN_INJECTIVITY_RUNTIME_ROOT"]).resolve()
    overlay = state / "toolchains" / ABI
    if (Path(os.environ["LEAN_SYSROOT"]) != overlay
            or Path(os.environ["LEAN"]) != overlay / "bin/lean"
            or Path(os.environ["JAIN_REAL_LEAN"]).resolve() != (runtime / "bin/lean").resolve()):
        raise ValueError("Common gate runtime paths differ")
    if {p.name for p in overlay.iterdir()} != {p.name for p in runtime.iterdir()}:
        raise ValueError("Common runtime overlay inventory differs")
    for original in runtime.iterdir():
        if original.name != "bin":
            current = overlay / original.name
            if not current.is_symlink() or current.resolve() != original.resolve():
                raise ValueError("Common runtime overlay link changed")
    if {p.name for p in (overlay / "bin").iterdir()} != {p.name for p in (runtime / "bin").iterdir()}:
        raise ValueError("Common executable overlay inventory differs")
    for original in (runtime / "bin").iterdir():
        current = overlay / "bin" / original.name
        if original.name == "lean":
            if current.is_symlink() or sha(current) != CONTROLS["tools/lean/lean_gate.py"]:
                raise ValueError("Unchanged common admission gate differs")
        elif not current.is_symlink() or current.resolve() != original.resolve():
            raise ValueError("Common executable overlay link changed")


def inner_check(repo, state, out, ci):
    compiler = os.environ["JAIN_REAL_LEAN"]
    verify_overlay(repo, state)
    controller = Path(__file__).resolve().parents[2]
    controller_before = {p: sha(controller / p) for p in (HELPER, WORKFLOW)}
    plan = ci.plan(repo, contribution=repo / MANIFEST)
    if plan["roots"] != OWNED or plan["whole_project"] or plan["source_commit"] != PROOF:
        raise ValueError("Common plan differs from exact thirteen-root scope")
    run = state / "runs" / ("continuation-injectivity-ea06-" + PROOF)
    run.mkdir(parents=True, exist_ok=False)
    write(run / "plan.json", plan)
    summary = {"schema": ci.SCHEMA, "identity": json.loads((out / "identity.json").read_text()),
        "plan": plan, "started_unix": time.time(), "status": "running", "acceptance": "none"}
    write(run / "summary.json", summary)
    write(out / "active-run.json", {"run": str(run), "proof_commit": PROOF})
    code = 1
    try:
        required, baseline = graph(repo, OWNED, compiler), graph(repo, [BASELINE_ROOT], compiler)
        if (len(baseline) != BASELINE_COUNT or set(baseline) & (set(OWNED) | set(EXTRA))
                or set(required) != set(baseline) | set(OWNED) | set(EXTRA)):
            raise ValueError("Unexpected project dependency: only the exact seven misses may compile")
        if sorted({m for n in OWNED + EXTRA for m in required[n]["package_imports"]}) != EXTERNAL_ROOTS:
            raise ValueError("New package-root scope differs from reviewed native probe")
        if any(required[n] != baseline[n] for n in baseline):
            raise ValueError("Baseline direct source graph differs")
        for package in json.loads((repo / "lake-manifest.json").read_text())["packages"]:
            path = repo / ".lake/packages" / package["name"]
            if package["type"] != "git" or get(["git", "rev-parse", "HEAD"], path) != package["rev"]:
                raise ValueError("Locked external package revision differs")
            subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=path, check=True)
        write(out / "source-graph.json", {"proof_commit": PROOF, "modules": required,
            "baseline_modules": sorted(baseline), "extra": EXTRA, "owned": OWNED})
        no_outputs(repo, OWNED + EXTRA)
        command = ["lake", "--no-build", "--rehash", "--no-ansi", "--wfail", "build",
            *["+" + m + ":olean" for m in [BASELINE_ROOT, *EXTERNAL_ROOTS]]]
        code = ci.run_logged(command, repo, os.environ.copy(), out / "native-hydration.log")
        write(out / "native-hydration.json", {"command": command, "exit_code": code,
            "project_compilation_permitted": False, "acceptance": "dependency-progress-only"})
        if code != 0:
            raise ValueError("Incomplete native hydration; refusing all cold dependency fallback")
        no_outputs(repo, OWNED + EXTRA)
        inherited = {}
        for module in sorted(baseline):
            stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
            paths = [Path(str(stem) + s) for s in PARTS]
            if not all(p.is_file() for p in paths):
                raise ValueError("Incomplete six-facet inherited output: " + module)
            inherited[module] = {str(p): sha(p) for p in paths}
        write(out / "inherited-artifacts.json", inherited)
        packages = package_inventory(repo)
        write(out / "external-library-artifacts.json", packages)
        check_sources(repo, required)
        ordered, visiting = [], set()
        def visit(module):
            if module in visiting:
                raise ValueError("Cyclic prerequisite graph")
            if module in ordered:
                return
            visiting.add(module)
            for dependency in required[module]["project_imports"]:
                if dependency in OWNED:
                    raise ValueError("Prerequisite depends on an owned proof")
                if dependency in EXTRA:
                    visit(dependency)
            visiting.remove(module)
            ordered.append(module)
        for module in EXTRA:
            visit(module)
        receipts = []
        for module in ordered:
            source = repo / required[module]["source"]
            stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
            stem.parent.mkdir(parents=True, exist_ok=True)
            deps = get([compiler, "--deps", str(source)], repo).splitlines()
            inputs = ci.dependency_artifacts(repo, deps)
            command = [os.environ["LEAN"], "-DwarningAsError=true", "-j1", "-M10000",
                "-o", str(stem) + ".olean", "-i", str(stem) + ".ilean", str(source)]
            started, log = time.time(), out / "prerequisite-logs" / (module + ".log")
            code = ci.run_logged(command, repo, os.environ.copy(), log)
            outputs = {str(Path(str(stem) + s)): sha(Path(str(stem) + s)) for s in PARTS
                       if Path(str(stem) + s).is_file()}
            stable = ci.dependency_artifacts(repo, deps) == inputs and sha(source) == required[module]["source_sha256"]
            passed = code == 0 and stable and len(outputs) == len(PARTS)
            receipts.append({"module": module, "command": command, "exit_code": code,
                "compiler_sha256": sha(compiler), "source_sha256": sha(source), "inputs_stable": stable,
                "imports_sha256": inputs, "outputs_sha256": outputs, "log_sha256": sha(log),
                "elapsed_seconds": time.time() - started, "status": "passed" if passed else "failed"})
            write(out / "prerequisite-results.json", {"records": receipts,
                "exact_allowlist": EXTRA, "acceptance": "dependency-progress-only"})
            if not passed:
                raise ValueError("Named prerequisite failed; owned proofs remain blocked")
        command = ["lake", "env", sys.executable, str(repo / "tools/lean/ci.py"), "--repo", str(repo),
            "--state", str(state), "_strict", "--plan", str(run / "plan.json"), "--run", str(run),
            "--memory-mib", "10000"]
        code = ci.run_logged(command, repo, os.environ.copy(), run / "logs/fresh-driver.log")
        ci.check_sources(repo, plan)
        controls(repo, out)
        check_sources(repo, required)
        verify_overlay(repo, state)
        if package_inventory(repo) != packages:
            raise ValueError("Complete qualified external libraries or source checkouts changed")
        if {p: sha(controller / p) for p in (HELPER, WORKFLOW)} != controller_before:
            raise ValueError("Hosted helper or workflow changed during checking")
        if sha(compiler) != COMPILER_SHA256 or any(sha(p) != h for v in inherited.values() for p, h in v.items()):
            raise ValueError("Compiler or inherited artifact changed during fresh checks")
        summary["status"] = "strict-roots-passed-review-required" if code == 0 else "failed"
        return code
    finally:
        if summary["status"] == "running":
            summary["status"], code = "interrupted-or-invalidated", code or 1
        summary.update(finished_unix=time.time(), elapsed_seconds=time.time() - summary["started_unix"], exit_code=code)
        write(run / "summary.json", summary)


def pack(repo, state, out):
    """Package raw failure evidence too; this function never grants acceptance."""
    controller = Path(__file__).resolve().parents[2]
    run = state / "runs" / ("continuation-injectivity-ea06-" + PROOF)
    files = {}
    for p in sorted(out.rglob("*")):
        if p.is_file() and "packet" not in p.relative_to(out).parts and p.suffix in (".json", ".log"):
            files["control/" + p.relative_to(out).as_posix()] = p
    if run.is_dir():
        for p in sorted(run.rglob("*")):
            if not p.is_file():
                continue
            relative = p.relative_to(run)
            if relative.parts[0] == "strict":
                if not any(relative == Path("strict") / Path(*m.split(".")).with_suffix(s)
                           for m in OWNED for s in PARTS):
                    continue
            elif relative.parts[0] != "logs" and not (len(relative.parts) == 1 and p.suffix == ".json"):
                raise ValueError("Unexpected common run evidence")
            files["run/" + relative.as_posix()] = p
    for module in OWNED + EXTRA:
        source = repo.joinpath(*module.split(".")).with_suffix(".lean")
        if source.is_file():
            files["source/" + source.relative_to(repo).as_posix()] = source
        if module in EXTRA:
            stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
            for suffix in PARTS:
                p = Path(str(stem) + suffix)
                if p.is_file():
                    files["prerequisites/" + Path(*module.split(".")).as_posix() + suffix] = p
    for name in (*CONTROLS, MANIFEST):
        if (repo / name).is_file():
            files["source/" + name] = repo / name
    for name in (HELPER, WORKFLOW):
        files["controller/" + name] = controller / name
    if any(p.is_symlink() for p in files.values()):
        raise ValueError("Raw evidence may not contain symbolic links")
    inventory = {name: {"sha256": sha(p), "bytes": p.stat().st_size} for name, p in files.items()}
    if sum(row["bytes"] for row in inventory.values()) > 384 * 1024**2:
        raise ValueError("Raw evidence exceeds bounded transport budget")
    packet = out / "packet"
    packet.mkdir(exist_ok=True)
    archive = packet / "evidence.tar.gz"
    if archive.exists() or (packet / "manifest.json").exists() or (packet / "evidence.sha256").exists():
        raise ValueError("Refusing to overwrite an existing raw evidence packet")
    manifest = {"schema": "continuation-injectivity-hosted-raw-evidence-ea06/v1", "action": ACTION,
        "proof_commit": PROOF, "controller_commit": get(["git", "rev-parse", "HEAD"], controller),
        "owned_roots": OWNED, "audit_roots": [PREFIX + "Audit"], "allowed_prerequisites": EXTRA,
        "files": inventory, "borrowed_dependency_bodies_included": False,
        "acceptance": "raw-evidence-only-independent-axiom-and-original-contract-review-required"}
    write(packet / "manifest.json", manifest)
    with tarfile.open(archive, "w:gz", compresslevel=6) as tar:
        tar.add(packet / "manifest.json", arcname="manifest.json", recursive=False)
        for name, p in files.items():
            tar.add(p, arcname=name, recursive=False)
            if sha(p) != inventory[name]["sha256"]:
                raise ValueError("Evidence changed during serialization")
    (packet / "evidence.sha256").write_text(sha(archive) + "  evidence.tar.gz\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("command", choices=("runtime", "fetch", "check", "_run", "pack"))
    args = parser.parse_args()
    repo, out = args.repo.resolve(), args.output.resolve()
    state = repo / ".lean-ci"
    state.mkdir(exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    try:
        if args.command == "runtime":
            source_pin(repo)
            qualify_runtime(out)
            return 0
        if args.command == "pack":
            pack(repo, state, out)
            return 0
        controls(repo, out)
        ci = load_ci(repo)
        if args.command == "fetch":
            fetch(repo, state, out, ci)
            return 0
        if args.command == "_run":
            return inner_check(repo, state, out, ci)
        env = common_environment(repo, state, ci)
        command = ["lake", "env", sys.executable, str(Path(__file__).resolve()),
            "--repo", str(repo), "--output", str(out), "_run"]
        return ci.run_logged(command, repo, env, out / "hosted-check.log")
    except Exception:
        (out / ("control-error-" + args.command + ".log")).write_text(traceback.format_exc())
        raise


if __name__ == "__main__":
    sys.exit(main())
