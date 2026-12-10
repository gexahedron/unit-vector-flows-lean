#!/usr/bin/env python3
"""UNREVIEWED proposed revision of the recovered hosted-packet verifier.

Version: offline-draft-v3. Reconstructed and revised entirely while the
execution host was offline. These bytes have not passed a local syntax check,
artifact execution, or final independent source review.

This draft implements proposed fixes for explicit external GitHub ZIP
authority, complete direct import facets, exact 66 Audit name/module/kind
reconciliation, literal Lean header and graph reachability checks, canonical
borrowed metadata classification, no Git replacement objects, and complete
producer/schema bindings. Those changes remain subject to independent review.

Required trust input: --authority-json must contain live run and artifact API
snapshots separately acquired through the authenticated GitHub connector.
The script verifies the exact outer ZIP against that authority and binds its
packet members. It does not pretend packet-claimed metadata authenticates
itself. All output remains labeled DRAFT/acceptance:none until review.

Read-only with respect to Git and input artifacts. Only a requested report
may be written; no compiler is run. Mathematical acceptance is separate.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import zipfile

PROOF = "464dd537240853d278e3bb76c383ebbff0ecc14e"
CONTROLLER = "e2cac9ff7b950d90cb66649a3cffb891e61145d0"
RUN = 48447907524
PREFIX = "JainFirst.Unconditional.ContinuationInjectivity."
ACTION = "continuation-maps--breaking-injectivity"
OWNED = sorted(PREFIX + n for n in (
    "Alignment", "RetainedAlignment", "PhysicalMaps", "Injectivity",
    "ManifoldShiftIntegral", "PhaseKernel", "ReferenceDerivative", "KernelPhase",
    "SameReference", "RetainedInjectivity", "RetainedFamilies", "Paper", "Audit"))
EXTRA = sorted((
    "JainFirst.Analysis.SmoothBoundedObservationIntegral",
    "JainFirst.Floer.StripFiniteWindowSeparation",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesAmbient",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesGraph",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical",
    "JainFirst.Unconditional.ContinuationJets.Displacement",
    "JainFirst.Unconditional.Gluing.StripTranslationContinuity"))
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
BASELINE_ROOT = "JainFirst.Unconditional.ContinuationBreakingFrames.Paper"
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
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
RUNTIME = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
ABI = "46bc52e7df9951794fac271d46a5013a"
HELPER = "tools/lean/continuation_injectivity_ea06_hosted.py"
WORKFLOW = ".github/workflows/continuation-injectivity-ea06.yml"
CONTROLLER_HASHES = {
    HELPER: "61281c98fe162e45b83f6851d911f28994a76acff3501f7bc2af39c66a427810",
    WORKFLOW: "1239ecdfadbe6a74aceb1c271eea007901e370b5850189ee95bf1ad9b9405392"}
CONTROLS = {
    "AGENTS.md": "403ef4f2862ac2d094e7c4c25f04362bfad9e77d5cf5fd17ffbbfd17b814defc",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28"}
MANIFEST = "ci/lean/contributions/continuation-injectivity-ea06.json"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_path(module):
    require(MODULE.fullmatch(module), "Invalid project module " + module)
    return module.replace(".", "/") + ".lean"


def literal_imports(text):
    """Read only Lean's module/prelude/import header; one module per import.

    The optional public/meta/import-all grammar was independently checked
    against Lean v4.36.0 src/Lean/Parser/Module.lean. Header whitespace can
    include nested block comments and line comments.
    """
    pos = 0

    def token():
        nonlocal pos
        while True:
            while pos < len(text) and text[pos].isspace():
                pos += 1
            if text.startswith("--", pos):
                end = text.find("\n", pos)
                pos = len(text) if end < 0 else end + 1
                continue
            if text.startswith("/-", pos):
                pos += 2
                depth = 1
                while depth:
                    require(pos < len(text), "Unterminated Lean header comment")
                    if text.startswith("/-", pos):
                        depth += 1
                        pos += 2
                    elif text.startswith("-/", pos):
                        depth -= 1
                        pos += 2
                    else:
                        pos += 1
                continue
            match = re.match(r"[A-Za-z_][A-Za-z_0-9'.]*", text[pos:])
            if match is None:
                return None
            pos += len(match.group())
            return match.group()

    current = token()
    if current == "module":
        current = token()
    if current == "prelude":
        current = token()
    result = []
    while current is not None:
        if current == "public":
            current = token()
        if current == "meta":
            current = token()
        if current != "import":
            break
        current = token()
        if current == "all":
            current = token()
        require(current is not None, "Missing Lean import module")
        result.append(current)
        current = token()
    return sorted(set(result))


def git_blobs(repo, paths):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1")
    process = subprocess.Popen(
        ["git", "--no-optional-locks", "-C", str(repo), "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    result = {}
    try:
        for path in sorted(set(paths)):
            process.stdin.write((PROOF + ":" + path + "\n").encode())
            process.stdin.flush()
            header = process.stdout.readline().decode().split()
            require(len(header) == 3 and header[1] == "blob", "Missing pinned Git blob " + path)
            size = int(header[2])
            require(size <= 16 * 1024**2, "Unexpectedly large pinned source")
            data = process.stdout.read(size)
            require(len(data) == size and process.stdout.read(1) == b"\n", "Truncated Git blob")
            require(hashlib.sha1(b"blob " + str(size).encode() + b"\0" + data).hexdigest() == header[0],
                    "Git object hash mismatch")
            result[path] = {"sha256": digest(data), "git_blob": header[0]}
            if path.startswith("JainFirst") and path.endswith(".lean"):
                result[path]["literal_imports"] = literal_imports(data.decode())
    finally:
        process.stdin.close()
        process.stdout.close()
        error = process.stderr.read()
        code = process.wait()
    require(code == 0, "Read-only Git source lookup failed: " + error.decode(errors="replace"))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--authority-json", type=Path, required=True)
    parser.add_argument("--outer-zip", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--checksum-file", type=Path, required=True)
    parser.add_argument("--outside-manifest", type=Path, required=True)
    parser.add_argument("--git-repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    archive_sha = digest(args.archive.read_bytes())
    # This file must be acquired separately through the authenticated GitHub
    # connector. Its API snapshots are the caller's explicit trust input.
    authority_bytes = args.authority_json.read_bytes()
    authority = json.loads(authority_bytes)
    require(authority["schema"] == "jain-ea06-authenticated-github-acquisition/v1",
            "Missing independent GitHub acquisition authority")
    api_root = "https://api.github.com/repos/gexahedron/unit-vector-flows-lean"
    require(authority["source_urls"]["run"] == api_root + "/actions/runs/" + str(RUN) + "/attempts/1"
            and authority["source_urls"]["artifacts"] == api_root + "/actions/runs/" + str(RUN) + "/artifacts?per_page=100",
            "Acquisition source URLs do not name the pinned run/attempt")
    live_run, live_artifact = authority["run"], authority["artifact"]
    require(live_run["id"] == RUN and live_run["run_attempt"] == 1
            and live_run["head_sha"] == CONTROLLER and live_run["status"] == "completed"
            and live_run["event"] == "push" and live_run["head_branch"] == "codex/continuation-injectivity-ea06"
            and live_run["path"] == WORKFLOW
            and live_run["repository"]["full_name"] == "gexahedron/unit-vector-flows-lean"
            and live_run["head_repository"]["full_name"] == "gexahedron/unit-vector-flows-lean",
            "Independent live producer metadata does not bind the expected controller")
    require(live_artifact["name"] == "continuation-injectivity-ea06-raw-" + str(RUN) + "-1"
            and live_artifact["expired"] is False and live_artifact["workflow_run"]["id"] == RUN
            and live_artifact["workflow_run"]["head_sha"] == CONTROLLER
            and live_artifact["workflow_run"]["repository_id"] == 1477884363
            and live_artifact["workflow_run"]["head_repository_id"] == 1477884363
            and authority["download"]["artifact_id"] == live_artifact["id"]
            and authority["download"]["method"] == "github_download_workflow_artifact",
            "Independent artifact acquisition metadata differs")
    require(0 < args.outer_zip.stat().st_size == live_artifact["size_in_bytes"] <= 512 * 1024**2,
            "Outer artifact byte size differs or exceeds review bound")
    outer_sha = digest(args.outer_zip.read_bytes())
    require(live_artifact["digest"] == "sha256:" + outer_sha,
            "Outer artifact digest differs from independently fetched GitHub metadata")
    with zipfile.ZipFile(args.outer_zip) as zipped:
        infos = zipped.infolist()
        names = [i.filename for i in infos]
        require(len(names) == len(set(names)), "Duplicate outer ZIP entry")
        for info in infos:
            path = PurePosixPath(info.filename.rstrip("/"))
            require(not path.is_absolute() and ".." not in path.parts
                    and path.as_posix() == info.filename.rstrip("/") and not info.flag_bits & 1,
                    "Unsafe or encrypted outer ZIP entry")
        require(sum(i.file_size for i in infos) <= 1024**3, "Outer artifact expands beyond review bound")

        def exact_packet_member(leaf):
            candidates = [n for n in names if n == "packet/" + leaf or n.endswith("/packet/" + leaf)]
            require(len(candidates) == 1, "Missing or ambiguous authenticated packet member")
            info = zipped.getinfo(candidates[0])
            require(not info.is_dir() and info.file_size <= 385 * 1024**2, "Unexpected packet ZIP member")
            return zipped.read(candidates[0])

        require(digest(exact_packet_member("evidence.tar.gz")) == archive_sha
                and exact_packet_member("manifest.json") == args.outside_manifest.read_bytes()
                and exact_packet_member("evidence.sha256") == args.checksum_file.read_bytes(),
                "Raw packet files are not the authenticated outer ZIP members")
    require(args.checksum_file.read_text().split() == [archive_sha, "evidence.tar.gz"],
            "Raw archive checksum differs")
    files = {}
    total = 0
    with tarfile.open(args.archive, "r:gz") as tar:
        for member in tar:
            p = PurePosixPath(member.name)
            require(member.isfile() and not p.is_absolute() and ".." not in p.parts
                    and p.as_posix() == member.name and member.name not in files,
                    "Unsafe, duplicate, or nonregular archive member")
            total += member.size
            require(total <= 385 * 1024**2, "Raw archive exceeds reviewed bound")
            files[member.name] = tar.extractfile(member).read()
    require(files.get("manifest.json") == args.outside_manifest.read_bytes(),
            "Internal and external packet manifests differ")
    manifest = json.loads(files["manifest.json"])
    require(set(files) == set(manifest["files"]) | {"manifest.json"}, "Packet inventory differs")
    for name, row in manifest["files"].items():
        require(row == {"bytes": len(files[name]), "sha256": digest(files[name])},
                "Packet member byte inventory differs: " + name)
    require(manifest["schema"] == "continuation-injectivity-hosted-raw-evidence-ea06/v1"
            and manifest["proof_commit"] == PROOF and manifest["controller_commit"] == CONTROLLER
            and manifest["action"] == ACTION and manifest["owned_roots"] == OWNED
            and manifest["audit_roots"] == [PREFIX + "Audit"]
            and manifest["allowed_prerequisites"] == EXTRA
            and manifest["borrowed_dependency_bodies_included"] is False,
            "Raw packet scope or producer pin differs")

    def read(name):
        require(name in files, "Required packet record absent: " + name)
        return json.loads(files[name])

    for path, expected in CONTROLLER_HASHES.items():
        require(digest(files["controller/" + path]) == expected, "Reviewed controller byte mismatch")
    for path, expected in CONTROLS.items():
        require(digest(files["source/" + path]) == expected, "Pinned common control mismatch")
    contribution = read("source/" + MANIFEST)
    require(contribution["action"] == ACTION and contribution["audits"] == [PREFIX + "Audit"]
            and sorted(contribution["roots"] + contribution["audits"]) == OWNED,
            "Contribution scope mismatch")
    provenance = read("control/runner-provenance.json")
    require(provenance["proof_commit"] == PROOF and provenance["controller_commit"] == CONTROLLER
            and provenance["controller_files"] == CONTROLLER_HASHES
            and provenance["common_controls"] == CONTROLS
            and provenance["compiler_sha256"] == COMPILER
            and provenance["owned_roots"] == OWNED
            and provenance["allowed_new_prerequisites"] == EXTRA,
            "Runner provenance differs from reviewed identities")
    workflow = provenance["workflow"]
    require(workflow["GITHUB_REPOSITORY"] == "gexahedron/unit-vector-flows-lean"
            and workflow["GITHUB_SHA"] == CONTROLLER and workflow["GITHUB_WORKFLOW_SHA"] == CONTROLLER
            and workflow["GITHUB_RUN_ID"] == str(RUN) and workflow["GITHUB_RUN_ATTEMPT"] == "1"
            and workflow["GITHUB_EVENT_NAME"] == "push", "Actual hosted run binding differs")

    runtime = read("control/runtime-qualification.json")
    require(digest(files["control/runtime-qualification.json"]) == provenance["runtime_qualification_sha256"]
            and runtime["official_archive_sha256"] == RUNTIME
            and runtime["official_archive_bytes"] == 607649028 and runtime["release_asset"] == 755416458,
            "Authenticated runtime qualification binding differs")
    runtime_root = PurePosixPath(runtime["root"])
    require(runtime_root.is_absolute() and runtime_root.name == "lean-4.36.0-linux", "Unexpected runtime root")
    entries = runtime["entries"]
    for name, row in entries.items():
        path = PurePosixPath(name)
        require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
                "Invalid runtime inventory path")
        require(row["kind"] in ("file", "symlink"), "Unknown runtime entry kind")
        if row["kind"] == "file":
            require(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) and 0 <= row["mode"] <= 0o777,
                    "Invalid runtime file identity")
    require(entries["bin/lean"]["kind"] == "file" and entries["bin/lean"]["sha256"] == COMPILER
            and "bin/lake" in entries, "Executed runtime binary inventory incomplete")

    def runtime_digest(relative, seen=()):
        require(relative not in seen and relative in entries, "Missing or cyclic runtime file alias")
        row = entries[relative]
        if row["kind"] == "file":
            return row["sha256"]
        target = PurePosixPath(row["target"])
        if target.is_absolute():
            require(target.is_relative_to(runtime_root), "Runtime alias escapes authenticated installation")
            parts = list(target.relative_to(runtime_root).parts)
        else:
            parts = list(PurePosixPath(relative).parent.parts)
            for component in target.parts:
                if component == "..":
                    require(bool(parts), "Runtime alias escapes authenticated installation")
                    parts.pop()
                elif component != ".":
                    parts.append(component)
        return runtime_digest(PurePosixPath(*parts).as_posix(), (*seen, relative))

    locked_packages = read("source/lake-manifest.json")["packages"]
    locked_names = {p["name"] for p in locked_packages}
    require(len(locked_names) == len(locked_packages)
            and all(p["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", p["rev"]) for p in locked_packages),
            "Pinned package manifest is not an exact Git revision inventory")
    identity = read("control/identity.json")
    require(identity["compiler_sha256"] == COMPILER and identity["platform"] == "Linux"
            and identity["architecture"] == "x86_64"
            and identity["configuration"] == {p: CONTROLS[p] for p in
                ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
            and digest(json.dumps(identity, sort_keys=True).encode())[:32] == ABI,
            "Official runtime/configuration ABI mismatch")
    donor_run = read("control/donor-run.json")
    donor_artifact = read("control/donor-artifact.json")
    donor_marker = read("control/donor-checkpoint.json")
    donor_sha = "8dff0128950400292d98f16e584be93e058ac31e"
    require(donor_run["id"] == 48169698680 and donor_run["run_attempt"] == 1
            and donor_run["head_sha"] == donor_sha and donor_run["conclusion"] == "success"
            and donor_run["status"] == "completed" and donor_run["event"] == "push"
            and donor_run["head_branch"] == "main" and donor_run["path"] == ".github/workflows/lean-ci.yml"
            and donor_run["repository"]["full_name"] == "gexahedron/unit-vector-flows-lean"
            and donor_run["head_repository"]["full_name"] == "gexahedron/unit-vector-flows-lean",
            "Authenticated donor run mismatch")
    require(donor_artifact["id"] == 16223281123 and donor_artifact["expired"] is False
            and donor_artifact["name"] == "lean-checkpoint-1"
            and donor_artifact["workflow_run"]["repository_id"] == 1477884363
            and donor_artifact["workflow_run"]["head_repository_id"] == 1477884363
            and donor_artifact["size_in_bytes"] == 3599096777
            and donor_artifact["digest"] == "sha256:c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
            and donor_artifact["workflow_run"]["id"] == 48169698680
            and donor_artifact["workflow_run"]["head_sha"] == donor_sha, "Authenticated donor artifact mismatch")
    require(donor_marker["schema"] == "jain-lean-checkpoint-v1"
            and donor_marker["identity"] == identity and donor_marker["source_commit"] == donor_sha
            and donor_marker["producer"] == {
                "GITHUB_REPOSITORY": "gexahedron/unit-vector-flows-lean",
                "GITHUB_RUN_ID": "48169698680", "GITHUB_RUN_ATTEMPT": "1",
                "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": donor_sha,
                "GITHUB_WORKFLOW_SHA": donor_sha}
            and len(donor_marker["files_sha256"]) == 101476
            and donor_marker["acceptance"] == "cache-and-progress-only", "Donor marker binding mismatch")
    restore = read("control/donor-restore.json")
    require(restore["exit_code"] == 0
            and restore["archive_sha256"] == "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
            and restore["zip_sha256"] == donor_artifact["digest"].split(":")[1], "Donor restoration failed")

    graph = read("control/source-graph.json")
    nodes = graph["modules"]
    baseline = set(graph["baseline_modules"])
    require(graph["proof_commit"] == PROOF and graph["owned"] == OWNED and graph["extra"] == EXTRA
            and len(baseline) == 3082 and not baseline.intersection(OWNED + EXTRA)
            and set(nodes) == baseline | set(OWNED) | set(EXTRA), "Closed source graph scope mismatch")
    paths = [source_path(m) for m in nodes] + list(CONTROLS) + [MANIFEST]
    git = git_blobs(args.git_repo, paths)
    for module, row in nodes.items():
        require(row["source"] == source_path(module)
                and row["source_sha256"] == git[row["source"]]["sha256"]
                and set(row["project_imports"]).issubset(nodes), "Pinned transitive source graph differs")
        literal = git[row["source"]]["literal_imports"]
        project = sorted(n for n in literal if n == "JainFirst" or n.startswith("JainFirst."))
        packages_direct = sorted(n for n in literal
            if n.split(".")[0] not in {"JainFirst", "Init", "Lean", "Std", "Lake"})
        require(row["project_imports"] == project and row["package_imports"] == packages_direct,
                "Compiler source graph differs from pinned literal import header")

    def reachable(roots):
        reached, pending = set(), list(roots)
        while pending:
            module = pending.pop()
            require(module in nodes, "Source graph contains missing dependency")
            if module not in reached:
                reached.add(module)
                pending.extend(nodes[module]["project_imports"])
        return reached

    require(reachable([BASELINE_ROOT]) == baseline and reachable(OWNED) == set(nodes),
            "Source graph baseline/owned reachability does not reconcile")
    require(sorted({n for m in OWNED + EXTRA for n in nodes[m]["package_imports"]}) == EXTERNAL_ROOTS,
            "Source graph package target scope differs")
    for module in OWNED + EXTRA:
        path = source_path(module)
        require(digest(files["source/" + path]) == git[path]["sha256"], "Archived proof source differs from pinned Git")
    for path in list(CONTROLS) + [MANIFEST]:
        require(digest(files["source/" + path]) == git[path]["sha256"], "Archived control differs from pinned Git")
    hydration = read("control/native-hydration.json")
    require(hydration["exit_code"] == 0 and hydration["project_compilation_permitted"] is False
            and hydration["command"] == ["lake", "--no-build", "--rehash", "--no-ansi", "--wfail", "build",
                *["+" + m + ":olean" for m in [BASELINE_ROOT, *EXTERNAL_ROOTS]]],
            "Native source-qualified hydration failed or permits cold compilation")

    plan = read("run/plan.json")
    summary = read("run/summary.json")
    require(plan["schema"] == "jain-lean-checkpoint-v1" and summary["schema"] == "jain-lean-checkpoint-v1"
            and plan["roots"] == OWNED and plan["audits"] == [PREFIX + "Audit"]
            and plan["action"] == ACTION and plan["source_commit"] == PROOF
            and plan["whole_project"] is False
            and plan["source_sha256"] == {m: nodes[m]["source_sha256"] for m in OWNED}, "Fresh plan differs")
    require(summary["plan"] == plan and summary["identity"] == identity
            and summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0,
            "Final full-boundary common strict run is not successful")
    strict_result = read("run/strict-results.json")
    require(strict_result["audits"] == [PREFIX + "Audit"], "Common strict audit scope differs")
    strict = strict_result["records"]
    prerequisites = read("control/prerequisite-results.json")
    require(len(strict) == 13 and {r["module"] for r in strict} == set(OWNED), "Fresh root result inventory differs")
    require(prerequisites["exact_allowlist"] == EXTRA and len(prerequisites["records"]) == 7
            and {r["module"] for r in prerequisites["records"]} == set(EXTRA), "Prerequisite result inventory differs")
    first = strict[0]
    actual_source = PurePosixPath(first["compiler_command"][-1])
    proof_repo = actual_source
    for _ in PurePosixPath(source_path(first["module"])).parts:
        proof_repo = proof_repo.parent
    require(proof_repo.is_absolute() and proof_repo.name == "proof", "Unexpected proof checkout path")
    run_path = proof_repo / ".lean-ci/runs" / ("continuation-injectivity-ea06-" + PROOF)
    gate = proof_repo / ".lean-ci/toolchains" / ABI / "bin/lean"
    compiler = runtime_root / "bin/lean"
    require(read("control/active-run.json") == {"run": str(run_path), "proof_commit": PROOF}, "Active run path binding differs")

    for module, row in nodes.items():
        for input_path, input_sha in row["source_inputs"].items():
            path = PurePosixPath(input_path)
            require(path.is_absolute() and path.as_posix() == input_path and ".." not in path.parts,
                    "Noncanonical compiler source input path")
            if path.is_relative_to(proof_repo):
                relative = path.relative_to(proof_repo)
                if relative.parts[0] == "JainFirst" or relative.as_posix() == "JainFirst.lean":
                    require(relative.as_posix() in git
                            and input_sha == git[relative.as_posix()]["sha256"],
                            "Direct project source input differs from pinned Git bytes")
                elif relative.parts[:2] == (".lake", "packages"):
                    require(len(relative.parts) >= 4 and relative.parts[2] in locked_names,
                            "Direct package source input is outside the pinned package names")
            elif path.is_relative_to(runtime_root):
                require(input_sha == runtime_digest(path.relative_to(runtime_root).as_posix()),
                        "Direct stock source input differs from authenticated runtime bytes")
        for dependency in row["project_imports"]:
            require(row["source_inputs"].get(str(proof_repo / source_path(dependency)))
                    == git[source_path(dependency)]["sha256"],
                    "Direct project source input inventory is incomplete")

    inherited = read("run/strict-inherited.json")
    require(inherited["owned_roots"] == OWNED and inherited["inputs_stable"] is True, "Borrowed fresh inputs unstable")
    expected_outputs = set()
    output_map = {}
    for rows, fresh in ((prerequisites["records"], False), (strict, True)):
        for row in rows:
            m = row["module"]
            stem = (run_path / "strict" if fresh else proof_repo / ".lake/build/lib/lean") / m.replace(".", "/")
            full_outputs = {str(stem) + s for s in PARTS}
            recorded_outputs = {str(run_path / p): h for p, h in row["outputs_sha256"].items()} if fresh else row["outputs_sha256"]
            recipe = [str(compiler), "-DwarningAsError=true", "-j1", "-M10000", "-o", str(stem) + ".olean",
                      "-i", str(stem) + ".ilean", str(proof_repo / source_path(m))]
            require(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True
                    and row["source_sha256"] == nodes[m]["source_sha256"]
                    and row["compiler_sha256"] == COMPILER and set(recorded_outputs) == full_outputs
                    and row["command"] == [str(gate), *recipe[1:]], "Strict recipe/source/facet binding differs: " + m)
            if fresh:
                require(row["compiler_command"] == recipe, "Actual fresh compiler differs")
            log = ("run/logs/" if fresh else "control/prerequisite-logs/") + m + ".log"
            require(digest(files[log]) == row["log_sha256"], "Compiler log binding differs")
            for suffix in PARTS:
                name = ("run/strict/" if fresh else "prerequisites/") + m.replace(".", "/") + suffix
                require(digest(files[name]) == recorded_outputs[str(stem) + suffix], "Exact compiled facet bytes differ")
                expected_outputs.add(name)
                output_map[str(stem) + suffix] = recorded_outputs[str(stem) + suffix]
    require({p for p in files if p.startswith(("run/strict/", "prerequisites/"))} == expected_outputs,
            "Unexpected borrowed bodies or missing private output facets")

    inherited_artifacts = read("control/inherited-artifacts.json")
    require(set(inherited_artifacts) == baseline, "Inherited project inventory differs")
    known = dict(output_map)
    for m, artifacts in inherited_artifacts.items():
        stem = proof_repo / ".lake/build/lib/lean" / m.replace(".", "/")
        require(set(artifacts) == {str(stem) + s for s in PARTS}, "Inherited six-facet scope differs")
        known.update(artifacts)
    packages = read("control/external-library-artifacts.json")
    for relative, row in packages.items():
        path = PurePosixPath(relative)
        require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == relative
                and len(path.parts) >= 7 and path.parts[:2] == (".lake", "packages")
                and path.parts[2] in locked_names and path.parts[3:6] == (".lake", "build", "lib"),
                "External library path escapes the pinned package library directories")
        known[str(proof_repo / path)] = row["sha256"]
    for relative, row in entries.items():
        if row["kind"] == "file":
            known[str(runtime_root / relative)] = row["sha256"]
    borrowed = inherited["borrowed"]
    metadata_facets = {".trace", *[suffix + ".hash" for suffix in PARTS]}
    metadata_borrowed = {}
    for destination, row in borrowed.items():
        absolute = PurePosixPath(destination)
        require(absolute.is_absolute() and absolute.as_posix() == destination and ".." not in absolute.parts,
                "Noncanonical borrowed destination")
        relative = absolute.relative_to(run_path / "strict")
        owner = ".".join((*relative.parts[:-1], relative.name.split(".", 1)[0]))
        require(owner not in OWNED, "Owned root artifact was borrowed")
        require(row["source"] == str(proof_repo / ".lake/build/lib/lean" / relative),
                "Borrowed source and destination namespace mapping differs")
        if row["source"] in known:
            require(known[row["source"]] == row["sha256"], "Borrowed original artifact digest differs")
        facet = relative.name[len(relative.name.split(".", 1)[0]):]
        if row["source"] in known:
            known[destination] = row["sha256"]
        elif owner in nodes and facet in metadata_facets:
            # Explicit native metadata only; never invent a semantic proof-facet
            # identity from the borrowed receipt itself.
            known[row["source"]] = row["sha256"]
            known[destination] = row["sha256"]
            metadata_borrowed[destination] = row
        elif owner in nodes and facet in PARTS:
            raise ValueError("Borrowed semantic facet lacks independent qualified identity")
    unresolved = []
    fresh_modules = {r["module"] for r in strict}
    for row in prerequisites["records"] + strict:
        imports = row["imports_sha256"]
        require(bool(imports), "Compiler receipt has an empty dependency artifact map")
        project_namespace = run_path / "strict" if row["module"] in fresh_modules else proof_repo / ".lake/build/lib/lean"
        for dependency in nodes[row["module"]]["project_imports"]:
            for suffix in PARTS:
                required_path = str(project_namespace / (dependency.replace(".", "/") + suffix))
                require(required_path in imports and required_path in known
                        and imports[required_path] == known[required_path],
                        "Complete direct project dependency facets are missing")
        overlay = proof_repo / ".lean-ci/toolchains" / ABI
        runtime_direct = {"Init"} | {
            m for m in git[source_path(row["module"])]["literal_imports"]
            if m.split(".")[0] in {"Init", "Lean", "Std", "Lake"}}
        for dependency in runtime_direct:
            stem = PurePosixPath("lib/lean") / dependency.replace(".", "/")
            companions = [name for name in entries if PurePosixPath(name).parent == stem.parent
                          and PurePosixPath(name).name.startswith(stem.name + ".")]
            require(str(stem) + ".olean" in companions, "Authenticated direct runtime module is absent")
            for relative in companions:
                runtime_path = str(runtime_root / relative)
                overlay_path = str(overlay / relative)
                present = [p for p in (runtime_path, overlay_path) if p in imports]
                expected_runtime_sha = runtime_digest(relative)
                known[runtime_path] = expected_runtime_sha
                require(present and all(imports[p] == expected_runtime_sha for p in present),
                        "Direct runtime module or authenticated companion is missing from compiler imports")
        for dependency in nodes[row["module"]]["package_imports"]:
            candidates = []
            for input_path in nodes[row["module"]]["source_inputs"]:
                source = PurePosixPath(input_path)
                package_base = proof_repo / ".lake/packages"
                if source.is_relative_to(package_base):
                    relative = source.relative_to(package_base)
                    require(len(relative.parts) >= 2 and relative.parts[0] in locked_names,
                            "Direct package module uses an unpinned package name")
                    if PurePosixPath(*relative.parts[1:]).as_posix() == dependency.replace(".", "/") + ".lean":
                        candidates.append(package_base / relative.parts[0] / ".lake/build/lib/lean" / dependency.replace(".", "/"))
            require(len(candidates) == 1, "Direct package source identity is missing or ambiguous")
            for suffix in PARTS:
                required_path = str(candidates[0]) + suffix
                require(required_path in imports and required_path in known
                        and imports[required_path] == known[required_path],
                        "Complete direct package dependency facets are missing")
        for path, expected in imports.items():
            canonical = PurePosixPath(path)
            require(canonical.is_absolute() and canonical.as_posix() == path and ".." not in canonical.parts,
                    "Noncanonical compiler import artifact path")
            for project_root in (proof_repo / ".lake/build/lib/lean", run_path / "strict"):
                if PurePosixPath(path).is_relative_to(project_root):
                    relative = PurePosixPath(path).relative_to(project_root)
                    owner = ".".join((*relative.parts[:-1], relative.name.split(".", 1)[0]))
                    require(owner in nodes, "Imported project artifact lies outside the qualified source graph")
            candidates = [path]
            # The common toolchain overlay points back to the authenticated runtime.
            overlay = proof_repo / ".lean-ci/toolchains" / ABI
            if PurePosixPath(path).is_relative_to(overlay):
                candidates.append(str(runtime_root / PurePosixPath(path).relative_to(overlay)))
            matches = [known[p] for p in candidates if p in known]
            if not matches:
                unresolved.append({"module": row["module"], "path": path, "sha256": expected})
            else:
                require(all(h == expected for h in matches), "Imported artifact digest conflicts with authority map")
    require(not unresolved, "Unresolved compiler import artifact identities: " + json.dumps(unresolved[:8]))

    audit_log = files["run/logs/" + PREFIX + "Audit.log"].decode()

    def audit_rows(marker):
        return [json.loads(line.split(marker, 1)[1]) for line in audit_log.splitlines() if marker in line]

    audit_source = files["source/" + source_path(PREFIX + "Audit")].decode()
    scope_text = audit_source.split("let scopes :", 1)[1].split("unless scopes.size", 1)[0]
    required_heads, owner = {}, None
    for match in re.finditer(r"\x60(JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*)(?:,\s*\"([a-z]+)\")?", scope_text):
        name, kind = match.groups()
        if kind is None:
            owner = name
            require(owner in set(OWNED) - {PREFIX + "Audit"}, "Unexpected pinned Audit owner")
        else:
            require(owner is not None and name not in required_heads, "Duplicate or ownerless pinned Audit head")
            required_heads[name] = {"module": owner, "kind": kind}
    require(len(required_heads) == 66, "Pinned Audit required-head inventory is not exactly 66")
    declarations = audit_rows("CONTINUATION_INJECTIVITY_AXIOMS ")
    origins = audit_rows("CONTINUATION_INJECTIVITY_ORIGIN ")
    audit_summaries = audit_rows("CONTINUATION_INJECTIVITY_SUMMARY ")
    require(len(audit_summaries) == 1 and len(origins) == 12, "Exhaustive audit summary inventory differs")
    audit = audit_summaries[0]
    require(len({r["name"] for r in declarations}) == len(declarations), "Duplicate actual-origin audit declaration")
    require({r["module"] for r in origins} == set(OWNED) - {PREFIX + "Audit"}, "Audit implementation origins differ")
    actual_required = {r["name"]: {"module": r["module"], "kind": r["kind"]}
                       for r in declarations if r["required_public"]}
    require(actual_required == required_heads and sum(r["required_public"] for r in declarations) == 66,
            "Actual required public names/modules/kinds/count differ from pinned Audit")
    for row in declarations:
        require(all(isinstance(row[k], bool) for k in ("public", "private", "required_public", "unsafe", "partial")),
                "Audit Boolean declaration flags have invalid types")
        require(row["module"] in set(OWNED) - {PREFIX + "Audit"}
                and row["kind"] in {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
                and not row["unsafe"] and not row["partial"]
                and set(row["axioms"]).issubset(STANDARD) and bool(row["full_type"]),
                "Actual-origin audit row violates standard-axiom/type boundary")
        if row["required_public"]:
            require(row["public"] and not row["private"] and row["required_type"] == row["full_type"],
                    "Required public declaration type/visibility mismatch")
        require((row["definition_body"] is not None) == (row["kind"] in ("definition", "opaque")),
                "Semantic definition/opaque body absent")
    for origin in origins:
        members = [r for r in declarations if r["module"] == origin["module"]]
        require(origin["declarations"] == len(members)
                and origin["private"] == sum(r["private"] for r in members)
                and origin["required_public"] == sum(r["required_public"] for r in members)
                and origin["definition_bodies"] == sum(r["definition_body"] is not None for r in members),
                "Audit origin counts do not reconcile")
    require(audit["origins"] == 12 and audit["required_public"] == 66
            and audit["required_public"] == sum(r["required_public"] for r in declarations)
            and audit["declarations"] == len(declarations)
            and audit["private"] == sum(r["private"] for r in declarations)
            and audit["definition_bodies"] == sum(r["definition_body"] is not None for r in declarations)
            and all(audit[p] is True for p in ("no_owned_axioms", "no_unsafe", "no_partial", "no_sorry"))
            and set(audit["distinct_axioms"]) == {a for r in declarations for a in r["axioms"]},
            "Exhaustive audit final counts and rejection flags do not reconcile")

    report = {
        "schema": "jain-ea06-independent-hosted-packet-reconciliation/v1",
        "disposition": "DRAFT verifier output; do not accept before resolving documented review gaps",
        "external_authority_sha256": digest(authority_bytes),
        "external_authority_assumption": "Live run/artifact API snapshots separately acquired through authenticated GitHub connector",
        "outer_zip_sha256": outer_sha,
        "github_artifact_id": live_artifact["id"],
        "github_run_conclusion": live_run["conclusion"],
        "archive_sha256": archive_sha,
        "archive_bytes": args.archive.stat().st_size,
        "manifest_sha256": digest(files["manifest.json"]),
        "member_count": len(files),
        "uncompressed_member_bytes": total,
        "proof_commit": PROOF,
        "controller_commit": CONTROLLER,
        "hosted_run": RUN,
        "attempt": 1,
        "runtime_entries": len(entries),
        "project_source_graph_modules": len(nodes),
        "inherited_project_modules": len(baseline),
        "external_library_entries": len(packages),
        "seven_prerequisites_passed": True,
        "thirteen_owned_fresh_roots_passed": True,
        "exact_output_facets": len(expected_outputs),
        "all_compiler_import_artifacts_reconciled": True,
        "complete_direct_project_package_and_stock_runtime_companions_checked": True,
        "borrowed_metadata_companions": metadata_borrowed,
        "exact_pinned_audit_required_heads": required_heads,
        "audit_summary": audit,
        "pinned_git_sources": git,
        "review_script_sha256": digest(Path(__file__).read_bytes()),
        "acceptance": "none; transcript-recovered unreviewed draft"}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    require(not args.output.exists(), "Use a new immutable report destination")
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "pinned_git_sources"}, indent=2))


if __name__ == "__main__":
    main()
