#!/usr/bin/env python3
"""Transport authenticated native Lake cache entries; never compile project sources."""
from __future__ import annotations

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
import time
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/identity-cache-transport-20261210-aa863"
SOURCE = "926aef7c6c9e6d21f839f3ea452992e6cf49e163"
DONOR_RUN = 48464064591
DONOR_ARTIFACT = 16364940064
DONOR_SOURCE = "193c60d08219743fc2ba860c5f354a3ea880b15f"
DONOR_HELPER = "676a443ffa956315c089ea9ee7aa2ce52ee5dba7"
DONOR_INNER_SHA = "1a76ea1f1d73b6a5bfbc4da70dd49f69fe4c9ba6a0c5ed038fe8c7bd3aff0251"
DONOR_INNER_BYTES = 3607579585
DONOR_BYTES = 3607579943
DONOR_SHA = "ad3eb1cb812755e7649541979d64c5239bae600a32b7092849ccebedd3ee7bb3"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
ABI = "46bc52e7df9951794fac271d46a5013a"
CONFIG = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
}
ROOTS = [
    "JainFirst.Floer.ContinuationCore",
    "JainFirst.Floer.StripDomain",
    "JainFirst.Floer.V4.PairExistence.CompactFiberDerivative",
    "JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization",
    "JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection",
    "JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart",
    "JainFirst.Floer.V4.PairExistence.SpatialStripTube",
    "JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm",
    "JainFirst.Native.BlockF2TraceBound",
    "JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity",
    "JainFirst.NativeInterface.Sobolev",
    "JainFirst.NativeInterface.V2.StripSectionChartRelative",
    "JainFirst.NativeInterface.V2.Strips",
    "JainFirst.Pairwise.CobordismFixedBoundaryActualChart",
    "JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame",
    "JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm",
    "JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionData",
    "JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative",
    "JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents",
    "JainFirst.Pairwise.CobordismFixedBoundaryParameterizedStateReadout",
    "JainFirst.Pairwise.CobordismFixedBoundaryVerticalFrameBounds",
    "JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain",
    "JainFirst.Pairwise.NativeCylindricalAdmissibleFamily",
    "JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionGaugeLocal",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionMoving",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube",
    "JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius",
    "JainFirst.Unconditional.CrossBlock.Interface",
    "TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family"
]
GIB = 1024**3
PART_LIMIT = 48 * 1024**2
MAX_PARTS = 144
MAX_EXPORT = 6 * GIB + 512 * 1024**2
ARTIFACT_NAME = re.compile(r"[0-9a-f]{16}\.[A-Za-z0-9.]+")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(encoded(value))


def api(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", "--method", "GET", endpoint]))


def safe_name(name):
    path = PurePosixPath(name)
    return not path.is_absolute() and ".." not in path.parts and path.as_posix() == name and "\\" not in name


def artifact_names(value):
    if isinstance(value, str):
        require(ARTIFACT_NAME.fullmatch(value) is not None, "Unexpected native artifact descriptor")
        return {value}
    if isinstance(value, list):
        return set().union(*(artifact_names(item) for item in value)) if value else set()
    if isinstance(value, dict):
        return set().union(*(artifact_names(item) for item in value.values())) if value else set()
    require(value is None or isinstance(value, bool), "Unexpected native mapping scalar")
    return set()


def prepare_donor(source, work, output, secondary=False):
    # Two fixed, independently authenticated producers. Both supply dependency
    # progress only; neither replaces fresh owned-root or audit acceptance.
    donor = ({
        "run": 48461501755, "artifact": 16364568147,
        "source": "d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231",
        "head": "d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231",
        "branch": "main", "workflow": ".github/workflows/lean-ci.yml",
        "conclusion": "success", "name": "lean-checkpoint-1",
        "bytes": 2990459294,
        "sha256": "13cc76862c53c0d40a496fa538ef4d797175e30855e54d64f3aa1d1675723d16",
        "inner_bytes": 2990458936,
        "inner_sha256": "4711ab7d43ebb82bf406e270dee6729a45a6c09bb47c69f66840088556a28951",
    } if secondary else {
        "run": DONOR_RUN, "artifact": DONOR_ARTIFACT, "source": DONOR_SOURCE,
        "head": DONOR_HELPER, "branch": BRANCH,
        "workflow": ".github/workflows/identity-cache-export-aa863.yml",
        "conclusion": "failure", "name": "identity-cache-aa863-native-checkpoint-48464064591-1",
        "bytes": DONOR_BYTES, "sha256": DONOR_SHA,
        "inner_bytes": DONOR_INNER_BYTES, "inner_sha256": DONOR_INNER_SHA,
    })
    label = "main-donor" if secondary else "donor"
    endpoint = "repos/" + REPOSITORY
    run = api(f"{endpoint}/actions/runs/{donor['run']}/attempts/1")
    expected_run = {"id": donor["run"], "run_attempt": 1, "event": "push", "status": "completed",
                    "conclusion": donor["conclusion"], "head_sha": donor["head"],
                    "head_branch": donor["branch"], "path": donor["workflow"]}
    require(all(run.get(k) == v for k, v in expected_run.items()), "Donor run identity/status changed")
    require(all(run.get(k, {}).get("full_name") == REPOSITORY for k in ("repository", "head_repository")),
            "Donor repository changed")
    artifact = api(f"{endpoint}/actions/artifacts/{donor['artifact']}")
    expected_artifact = {"id": donor["artifact"], "name": donor["name"], "expired": False,
                         "size_in_bytes": donor["bytes"], "digest": "sha256:" + donor["sha256"]}
    require(all(artifact.get(k) == v for k, v in expected_artifact.items()), "Donor artifact metadata changed")
    require(artifact.get("workflow_run", {}).get("id") == donor["run"] and
            artifact.get("workflow_run", {}).get("head_sha") == donor["head"], "Donor producer differs")
    require(shutil.disk_usage(work).free >= 2 * donor["bytes"] + 13 * GIB,
            "Insufficient disposable runner disk for the authenticated donor")
    outer = work / (label + ".zip")
    with outer.open("xb") as stream:
        subprocess.run(["gh", "api", "--method", "GET", f"{endpoint}/actions/artifacts/{donor['artifact']}/zip"],
                       stdout=stream, check=True, timeout=900)
    require(outer.stat().st_size == donor["bytes"] and sha(outer) == donor["sha256"],
            "Donor ZIP integrity differs")
    checkpoint = work / (label + "-checkpoint.tar.gz")
    with zipfile.ZipFile(outer) as archive:
        infos = archive.infolist()
        require(len(infos) == 2 and {i.filename for i in infos} == {"checkpoint.tar.gz", "checkpoint.sha256"},
                "Unexpected donor ZIP inventory")
        require(all(not i.is_dir() and not i.flag_bits & 1 and
                    stat.S_IFMT(i.external_attr >> 16) in (0, stat.S_IFREG) for i in infos),
                "Unexpected donor ZIP member type")
        require(archive.getinfo("checkpoint.sha256").file_size < 256 and
                archive.getinfo("checkpoint.tar.gz").file_size == donor["inner_bytes"], "Wrong donor member size")
        fields = archive.read("checkpoint.sha256").decode("ascii").split()
        require(len(fields) == 2 and fields[1] == "checkpoint.tar.gz" and
                re.fullmatch(r"[0-9a-f]{64}", fields[0]) is not None, "Invalid checkpoint checksum")
        with archive.open("checkpoint.tar.gz") as stream, checkpoint.open("xb") as target:
            shutil.copyfileobj(stream, target, 1024 * 1024)
    outer.unlink()
    require(checkpoint.stat().st_size == donor["inner_bytes"] and
            fields[0] == donor["inner_sha256"] and sha(checkpoint) == donor["inner_sha256"],
            "Checkpoint size/digest differs from the authenticated producer")
    with tarfile.open(checkpoint, "r|gz") as archive:
        first = archive.next()
        require(first is not None and first.name == "checkpoint.json" and first.isfile() and
                first.size <= 64 * 1024**2, "Unexpected initial checkpoint marker")
        marker_bytes = archive.extractfile(first).read()
        marker = json.loads(marker_bytes)
    require(marker.get("schema") == "jain-lean-checkpoint-v1" and
            marker.get("source_commit") == donor["source"] and marker.get("acceptance") == "cache-and-progress-only",
            "Donor marker contract differs")
    require(marker["producer"] == {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(donor["run"]),
            "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": donor["head"],
            "GITHUB_WORKFLOW_SHA": donor["head"]}, "Donor marker producer differs")
    sys.path.insert(0, str(source / "tools/lean"))
    import ci
    identity = ci.identity(source)
    require(marker["identity"] == identity and identity["compiler_sha256"] == COMPILER and
            ci.abi_key(identity) == ABI, "Compiler/platform/configuration identity differs")
    (output / (label + "-checkpoint.json")).write_bytes(marker_bytes)
    write(output / (label + ".json"), {"run": expected_run, "artifact": expected_artifact,
          "checkpoint_sha256": fields[0], "checkpoint_bytes": checkpoint.stat().st_size,
          "source_commit": donor["source"], "dependency_progress_only": True,
          "prior_job_conclusion": donor["conclusion"],
          "marker_sha256": hashlib.sha256(marker_bytes).hexdigest()})
    cache = work / "cache"
    # The unchanged common restorer checks all member hashes and rejects any
    # conflicting pre-existing destination before it modifies the cache.
    subprocess.run([sys.executable, "tools/lean/local_ci.py", "--cache-dir", str(cache),
                    "--state", str(work / "state"), "restore", str(checkpoint), "--sha256", fields[0]],
                   cwd=source, check=True, timeout=1200)
    checkpoint.unlink()
    return marker, cache


def collect(source, marker, cache, output):
    env = dict(os.environ, LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true",
               LAKE_CACHE_DIR=str(cache / ABI))
    command = ["lake", "--no-ansi", "--no-build", "build", *["+" + r + ":olean" for r in ROOTS]]
    started = time.time()
    with (output / "native-probe.log").open("xb") as stream:
        result = subprocess.run(command, cwd=source, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                check=False, timeout=1200)
    manifest = json.loads((source / "lake-manifest.json").read_text())
    packages = [("jain_first", source), *[(p["name"], source / ".lake/packages" / p["name"])
                                       for p in manifest["packages"]]]
    expected = marker["files_sha256"]
    groups, trace_count, unknown = [], 0, []
    prefix = "cache/" + ABI + "/"
    for package, root in packages:
        base = root / ".lake/build/lib/lean"
        for trace in sorted(base.rglob("*.trace")):
            require(trace.is_file() and not trace.is_symlink(), "Nonregular native trace")
            data = json.loads(trace.read_text())
            key = data.get("depHash", "")
            if not isinstance(key, str) or re.fullmatch(r"[0-9a-f]{16}", key) is None:
                continue
            trace_count += 1
            module = ".".join(trace.relative_to(base).with_suffix("").parts)
            name = prefix + "outputs/" + package + "/" + key + ".json"
            path = cache / name.removeprefix("cache/")
            if name not in expected or not path.is_file():
                unknown.append({"module": module, "package": package, "mapping": name})
                continue
            require(sha(path) == expected[name], "Native mapping differs from authenticated donor")
            mapping = json.loads(path.read_text())
            require(mapping.get("service") is None and data.get("outputs") == mapping["data"],
                    "Fetched trace does not identify this exact native mapping")
            names = {name} | {prefix + "artifacts/" + a for a in artifact_names(mapping["data"])}
            rows = {}
            for entry in names:
                file = cache / entry.removeprefix("cache/")
                require(safe_name(entry) and entry in expected and file.is_file() and not file.is_symlink(),
                        "Mapping references a non-donor or nonregular artifact")
                require(sha(file) == expected[entry], "Selected artifact differs from donor")
                rows[entry] = {"bytes": file.stat().st_size, "sha256": expected[entry]}
            src = root.joinpath(*module.split(".")).with_suffix(".lean")
            require(src.is_file() and not src.is_symlink(), "Missing current module source")
            groups.append({"module": module, "package": package, "mapping": name,
                           "source_sha256": sha(src), "files": rows})
    # Keep a complete native output tuple for each admitted mapping. Under a space
    # limit, project/TauCeti progress has priority over externally downloadable mathlib.
    priority = {"jain_first": 0, "TauCeti": 1}
    selected, admitted, omitted, total = {}, [], [], 0
    for group in sorted(groups, key=lambda g: (priority.get(g["package"], 2), g["package"], g["module"])):
        additional = {k: v for k, v in group["files"].items() if k not in selected}
        amount = sum(v["bytes"] for v in additional.values())
        if total + amount > MAX_EXPORT or any(v["bytes"] > PART_LIMIT - 1024**2 for v in additional.values()):
            omitted.append({k: v for k, v in group.items() if k != "files"})
            continue
        selected.update(additional)
        total += amount
        admitted.append({k: v for k, v in group.items() if k != "files"})
    report = {"schema": "identity-native-cache-transport-aa863/v1", "source_commit": SOURCE,
              "donor_source_commit": DONOR_SOURCE, "abi_key": ABI, "identity": marker["identity"],
              "probe_command": command, "probe_exit_code": result.returncode,
              "probe_seconds": time.time() - started, "trace_count": trace_count, "roots": ROOTS,
              "unknown_mappings": unknown, "admitted_mappings": admitted, "omitted_mappings": omitted,
              "files": selected, "bytes": total,
              "acceptance": "dependency-cache-only; no project compilation or proof acceptance",
              "producer": {key: os.environ.get(key) for key in ("GITHUB_REPOSITORY", "GITHUB_RUN_ID",
                           "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME")}}
    write(output / "selection.json", report)
    require(selected, "Native Lake restored no authenticated donor mappings for the target closure")
    return report


def package(report, cache, output):
    groups, pending, used = [], [], 0
    for name, row in sorted(report["files"].items()):
        overhead = ((row["bytes"] + 511) // 512) * 512 + 2048
        if pending and used + overhead > PART_LIMIT:
            groups.append(pending); pending, used = [], 0
        pending.append(name); used += overhead
    if pending:
        groups.append(pending)
    require(len(groups) <= MAX_PARTS, "Too many bounded native cache chunks")
    chunks = []
    for number, names in enumerate(groups, 1):
        target = output / f"part{number:03d}"
        target.mkdir()
        archive = target / "cache.tar.gz"
        with archive.open("xb") as raw:
            with gzip.GzipFile(fileobj=raw, filename="", mode="wb", mtime=0, compresslevel=1) as zipped:
                with tarfile.open(fileobj=zipped, mode="w|", format=tarfile.GNU_FORMAT) as tar:
                    for name in names:
                        source = cache / name.removeprefix("cache/")
                        expected = report["files"][name]
                        require(sha(source) == expected["sha256"] and source.stat().st_size == expected["bytes"],
                                "Native cache changed before transport")
                        info = tar.gettarinfo(str(source), arcname=name)
                        require(info.isfile(), "Nonregular native artifact in chunk")
                        info.uid = info.gid = info.mtime = 0
                        info.uname = info.gname = ""
                        info.mode = 0o644
                        with source.open("rb") as stream:
                            tar.addfile(info, stream)
        require(archive.stat().st_size < 50 * 1024**2, "Transport chunk exceeds the download bound")
        chunk = {"part": number, "archive_bytes": archive.stat().st_size, "archive_sha256": sha(archive),
                 "files": {name: report["files"][name] for name in names}}
        write(target / "part.json", chunk)
        chunks.append({k: v for k, v in chunk.items() if k != "files"})
    write(output / "chunks.json", {"schema": report["schema"], "selection_sha256": sha(output / "selection.json"),
          "parts": chunks, "total_archive_bytes": sum(p["archive_bytes"] for p in chunks),
          "total_artifact_bytes": report["bytes"], "acceptance": report["acceptance"]})
    print(json.dumps({"parts": len(chunks), "native_artifact_bytes": report["bytes"],
                      "admitted_mappings": len(report["admitted_mappings"]),
                      "omitted_mappings": len(report["omitted_mappings"]),
                      "probe_exit_code": report["probe_exit_code"], "acceptance": report["acceptance"]}), flush=True)


def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
            os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Wrong exporter repository/branch")
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    source = workspace / "source"
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip() == SOURCE,
            "Current source snapshot differs")
    require(all(sha(source / name) == digest for name, digest in CONFIG.items()), "Pinned configuration/controller differs")
    output = workspace / "identity-cache-aa863"
    output.mkdir(exist_ok=False)
    work = Path(os.environ["RUNNER_TEMP"]) / "identity-cache-aa863"
    work.mkdir(exist_ok=False)
    try:
        marker, cache = prepare_donor(source, work, output)
        main_marker, main_cache = prepare_donor(source, work, output, secondary=True)
        require(main_cache == cache and main_marker["identity"] == marker["identity"],
                "Sequential donors do not share the exact cache ABI")
        subprocess.run(["lake", "--keep-toolchain", "env", "true"], cwd=source, check=True, timeout=1200)
        require(all(sha(source / name) == digest for name, digest in CONFIG.items()), "Dependency setup modified pins")
        if sys.argv[1:] == ["--restore-only"]:
            write(output / "restore-ready.json", {"source_commit": SOURCE, "abi_key": ABI,
                  "identity": marker["identity"], "donor_run": DONOR_RUN,
                  "donor_artifact": DONOR_ARTIFACT,
                  "additional_donor": {"run": 48461501755, "artifact": 16364568147,
                      "source": "d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231"},
                  "acceptance": "authenticated cache restore only; no proof acceptance"})
            return
        require(not sys.argv[1:], "Unexpected exporter arguments")
        report = collect(source, marker, cache, output)
        package(report, cache, output)
    except Exception as error:
        write(output / "failure.json", {"error": str(error), "acceptance": "none; transport incomplete"})
        raise


if __name__ == "__main__":
    main()
