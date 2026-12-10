#!/usr/bin/env python3
"""Requalify only the 84 authenticated historical prerequisite compilations.

The prior run failed in three owned roots. None of its owned outputs is eligible.
Every owned implementation/audit root still runs through the unchanged common
fresh gate. This helper never invokes a Lean build or changes the common gate.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import tarfile
import time
import zipfile

HELPER = "tools/lean/disc_raw_full_convergence_ea06_prerequisite_cache.py"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/disc-raw-full-convergence-ea06"
WORKFLOW = ".github/workflows/disc-raw-full-convergence-ea06.yml"
PRIOR_PROOF = "3f4cd63c712dabeff4ffd54984a564ac830c0130"
PRIOR_CONTROLLER = "dcebffb96e055320bb9b537bcf2e28e6681c0c9e"
PRIOR_RUN, PRIOR_ATTEMPT, PRIOR_ARTIFACT = 48540454678, 1, 16405319570
ZIP_BYTES = 41295671
ZIP_SHA = "604f825e78056a98c9b9bc75a854af21f5686ecaefa5cafcb377d01651a1e1d6"
ARCHIVE_BYTES = 41088020
ARCHIVE_SHA = "f719f5911660ea3aae5a70f3318266550849030456ae90a464ce8568d6b3551a"
MANIFEST_BYTES = 207185
MANIFEST_SHA = "cfa281830e1c3ad87c6e1b7a158df47080788afc59f94143fc91c8a40be538e7"
RAW_BYTES, RAW_FILES = 160277607, 1074
PRIOR_GRAPH_SHA = "ec891c3b34673a93542fca5301252397b021c8d4ea7b4885dbed275432a8b0e4"
PRIOR_CONTROLLERS = {
    "tools/lean/disc_raw_full_convergence_ea06_hosted.py": "8def5609d054254ab3343083ad561b9e2c622bf70a220ffcce40236abb5ea8bd",
    "tools/lean/disc_raw_full_convergence_ea06_staged.py": "e5a2546fb91120c04d5eb6569785602a88a74bd3f1ecad9b56ddca99a1bd2052",
    WORKFLOW: "9f0c4f752f954afd928ca2efe36362df3ff826c9cde717e78db7a58e12f485c8",
    "tools/lean/disc_raw_full_convergence_ea06_native_retry.json": "abf426b6f81015d500ec1903ed4a3569984c41916638eef23f3b993f46d2b9b5",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def write_once(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)


def api(repo, endpoint):
    raw = subprocess.check_output(["gh", "api", "repos/" + REPOSITORY + "/" + endpoint], cwd=repo)
    require(len(raw) <= 2 * 1024**2, "Prerequisite authority response exceeds bound")
    return json.loads(raw)


def validate_authority(run, artifact):
    require(run["id"] == PRIOR_RUN and run["run_attempt"] == PRIOR_ATTEMPT
            and run["head_sha"] == PRIOR_CONTROLLER and run["head_branch"] == BRANCH
            and run["event"] == "push" and run["path"] == WORKFLOW
            and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["repository"]["full_name"] == REPOSITORY
            and run["head_repository"]["full_name"] == REPOSITORY,
            "Unexpected historical prerequisite producer")
    producer = artifact["workflow_run"]
    require(artifact["id"] == PRIOR_ARTIFACT
            and artifact["name"] == f"disc-raw-full-convergence-ea06-raw-{PRIOR_RUN}-{PRIOR_ATTEMPT}"
            and artifact["size_in_bytes"] == ZIP_BYTES and artifact["digest"] == "sha256:" + ZIP_SHA
            and artifact["expired"] is False and producer["id"] == PRIOR_RUN
            and producer["head_sha"] == PRIOR_CONTROLLER and producer["head_branch"] == BRANCH
            and producer["repository_id"] == run["repository"]["id"]
            and producer["head_repository_id"] == run["head_repository"]["id"],
            "Unexpected historical prerequisite artifact")


def fetch_packet(repo, cache):
    """One authenticated bounded acquisition; the archive remains private evidence."""
    run = api(repo, f"actions/runs/{PRIOR_RUN}/attempts/{PRIOR_ATTEMPT}")
    artifact = api(repo, f"actions/artifacts/{PRIOR_ARTIFACT}")
    validate_authority(run, artifact)
    authority = {"schema": "ea06-prerequisite-cache-authority/v1", "run": run, "artifact": artifact,
        "download": {"method": "gh api", "artifact_id": PRIOR_ARTIFACT},
        "acceptance": "historical-dependency-progress-only"}
    write_once(cache / "authority.json", (json.dumps(authority, indent=2, sort_keys=True) + "\n").encode())
    outer = cache / "artifact.zip"
    with (cache / "download.log").open("xb") as errors, outer.open("xb") as destination:
        process = subprocess.Popen(["gh", "api", "repos/" + REPOSITORY +
            f"/actions/artifacts/{PRIOR_ARTIFACT}/zip"], cwd=repo, stdout=subprocess.PIPE, stderr=errors)
        total = 0
        try:
            for block in iter(lambda: process.stdout.read(1024 * 1024), b""):
                total += len(block)
                require(total <= ZIP_BYTES, "Prerequisite ZIP exceeds exact authenticated size")
                destination.write(block)
            require(process.wait() == 0, "Prerequisite artifact download failed")
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()
            process.stdout.close()
    require(total == ZIP_BYTES and sha(outer) == ZIP_SHA, "Prerequisite ZIP bytes differ")
    archive, manifest_path = cache / "evidence.tar.gz", cache / "manifest.json"
    with zipfile.ZipFile(outer) as zipped:
        entries = zipped.infolist()
        require(len(entries) == 3 and {x.filename for x in entries} ==
                {"evidence.tar.gz", "evidence.sha256", "manifest.json"}
                and all(not x.is_dir() and not x.flag_bits & 1
                        and stat.S_IFMT(x.external_attr >> 16) in (0, stat.S_IFREG) for x in entries),
                "Prerequisite ZIP inventory differs")
        require(zipped.getinfo("evidence.tar.gz").file_size == ARCHIVE_BYTES
                and zipped.getinfo("manifest.json").file_size == MANIFEST_BYTES
                and zipped.getinfo("evidence.sha256").file_size == 82,
                "Prerequisite ZIP member sizes differ")
        require(zipped.read("evidence.sha256").decode("ascii").split() == [ARCHIVE_SHA, "evidence.tar.gz"],
                "Prerequisite archive sidecar differs")
        write_once(manifest_path, zipped.read("manifest.json"))
        with zipped.open("evidence.tar.gz") as source, archive.open("xb") as destination:
            shutil.copyfileobj(source, destination, 1024 * 1024)
    require(sha(archive) == ARCHIVE_SHA and sha(manifest_path) == MANIFEST_SHA,
            "Prerequisite inner archive/manifest differs")
    manifest_bytes = manifest_path.read_bytes()
    inventory = json.loads(manifest_bytes)["files"]
    require(len(inventory) == RAW_FILES and sum(v["bytes"] for v in inventory.values()) == RAW_BYTES,
            "Prerequisite bounded raw inventory differs")
    original = cache / "original"
    original.mkdir()
    seen, total = set(), 0
    with tarfile.open(archive, "r|gz") as tar:
        for member in tar:
            name, relative = member.name, PurePosixPath(member.name)
            require(member.isfile() and name not in seen and not relative.is_absolute()
                    and ".." not in relative.parts and str(relative) == name,
                    "Unsafe prerequisite evidence member")
            seen.add(name)
            if name == "manifest.json":
                require(member.size == MANIFEST_BYTES and tar.extractfile(member).read() == manifest_bytes,
                        "Prerequisite embedded manifest differs")
                continue
            require(name in inventory and member.size == inventory[name]["bytes"],
                    "Unlisted prerequisite evidence member")
            total += member.size
            require(total <= RAW_BYTES, "Prerequisite raw extraction exceeds exact size")
            target = original / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(member) as source, target.open("xb") as destination:
                shutil.copyfileobj(source, destination, 1024 * 1024)
            require(sha(target) == inventory[name]["sha256"], "Prerequisite member hash differs: " + name)
    require(total == RAW_BYTES and seen == set(inventory) | {"manifest.json"},
            "Incomplete prerequisite raw evidence")
    outer.unlink()
    archive.unlink()


def expected_qualification(base, out, cache):
    authority = read(cache / "authority.json")
    validate_authority(authority["run"], authority["artifact"])
    require(authority["schema"] == "ea06-prerequisite-cache-authority/v1"
            and authority["download"] == {"method": "gh api", "artifact_id": PRIOR_ARTIFACT},
            "Historical prerequisite transport authority changed")
    return {"schema": "ea06-prerequisite-cache-qualification/v1",
        "source_proof": PRIOR_PROOF, "source_controller": PRIOR_CONTROLLER,
        "source_run": PRIOR_RUN, "source_attempt": PRIOR_ATTEMPT, "source_artifact": PRIOR_ARTIFACT,
        "zip_sha256": ZIP_SHA, "archive_sha256": ARCHIVE_SHA, "manifest_sha256": MANIFEST_SHA,
        "authority_sha256": sha(cache / "authority.json"),
        "historical_graph_sha256": PRIOR_GRAPH_SHA, "current_graph_sha256": sha(out / "source-graph.json"),
        "current_proof": base.PROOF,
        "current_inputs_equal": {name: sha(out / name) for name in (
            "runtime-qualification.json", "identity.json", "inherited-artifacts.json",
            "external-library-artifacts.json")},
        "prerequisites": base.EXTRA, "owned_outputs_admitted": [],
        "acceptance": "dependency-cache-only-all-owned-roots-still-fresh"}


def qualify(staged, base, repo, out, graph, cache):
    """Reconcile current native/runtime/package inputs with the historical packet."""
    original = cache / "original"
    manifest_path = cache / "manifest.json"
    require(sha(manifest_path) == MANIFEST_SHA, "Historical prerequisite manifest changed")
    manifest = read(manifest_path)
    require(manifest["schema"] == "disc-raw-full-convergence-hosted-raw-evidence-ea06/v1"
            and manifest["proof_commit"] == PRIOR_PROOF
            and manifest["controller_commit"] == PRIOR_CONTROLLER
            and manifest["action"] == base.ACTION and manifest["owned_roots"] == base.OWNED
            and manifest["audit_roots"] == base.AUDITS and manifest["allowed_prerequisites"] == base.EXTRA
            and manifest["borrowed_dependency_bodies_included"] is False,
            "Historical prerequisite scope differs")
    old_graph_path = original / "control/source-graph.json"
    require(sha(old_graph_path) == PRIOR_GRAPH_SHA, "Historical prerequisite graph changed")
    old_graph = read(old_graph_path)
    require(old_graph["proof_commit"] == PRIOR_PROOF and old_graph["owned"] == graph["owned"]
            and old_graph["extra"] == graph["extra"]
            and old_graph["baseline_modules"] == graph["baseline_modules"]
            and set(old_graph["modules"]) == set(graph["modules"])
            and all(old_graph["modules"][m] == row for m, row in graph["modules"].items()
                    if m not in base.OWNED),
            "Current non-owned source/import closure differs from prerequisite producer")
    old_binding = read(original / "control/staged-binding.json")
    require(old_binding["proof_commit"] == PRIOR_PROOF
            and str(old_binding["run_id"]) == str(PRIOR_RUN)
            and str(old_binding["run_attempt"]) == str(PRIOR_ATTEMPT)
            and old_binding["controller_files"] == PRIOR_CONTROLLERS
            and old_binding["source_graph_sha256"] == PRIOR_GRAPH_SHA
            and old_binding["jobs"] == 1 and old_binding["memory_mib"] == 10000
            and old_binding["owned_roots"] == base.OWNED
            and old_binding["prerequisites"] == base.EXTRA
            and old_binding["prerequisite_order"] == staged.prerequisite_order(base, graph["modules"]),
            "Historical prerequisite admission binding differs")
    for name in ("runtime-qualification.json", "identity.json", "inherited-artifacts.json",
                 "external-library-artifacts.json"):
        before, current = original / "control" / name, out / name
        require(sha(before) == sha(current), "Current qualified input bytes differ: " + name)
    result = read(original / "control/prerequisite-results.json")
    require(result["exact_allowlist"] == base.EXTRA and len(result["records"]) == 84
            and [r["module"] for r in result["records"]] == old_binding["prerequisite_order"],
            "Historical prerequisite receipt scope/order differs")
    require(read(original / "control/native-hydration.json")["exit_code"] == 0,
            "Historical inherited qualification did not pass")
    for i, row in enumerate(result["records"], 1):
        module = row["module"]
        receipt_path = original / "control/prerequisite-receipts" / (module + ".json")
        require(read(receipt_path) == row and row["status"] == "passed"
                and row["exit_code"] == 0 and row["inputs_stable"] is True
                and row["compiler_sha256"] == base.COMPILER_SHA256
                and row["source_sha256"] == graph["modules"][module]["source_sha256"]
                and read(original / "control/staged-finishes" / ("prerequisite-" + str(i) + ".json"))["exit_code"] == 0,
                "Historical prerequisite did not pass: " + module)
    qualification = expected_qualification(base, out, cache)
    staged.once(cache / "qualification.json", qualification)
    for name, source in {
            "source-graph.json": old_graph_path,
            "prerequisite-results.json": original / "control/prerequisite-results.json"}.items():
        write_once(cache / name, source.read_bytes())
    for module in base.EXTRA:
        write_once(cache / "receipts" / (module + ".json"),
                   (original / "control/prerequisite-receipts" / (module + ".json")).read_bytes())
    return qualification


def validate_cached_receipt(base, module, source, source_hash, stem, inputs, command,
                            receipt, inventory, compiler_hash):
    require(module in base.EXTRA and module not in base.OWNED,
            "Owned or unlisted module cannot enter prerequisite cache")
    prior = read(receipt)
    member = "control/prerequisite-receipts/" + module + ".json"
    require(sha(receipt) == inventory[member]["sha256"]
            and prior["module"] == module and prior["command"] == command
            and prior["source_sha256"] == sha(source) == source_hash
            and prior["compiler_sha256"] == compiler_hash == base.COMPILER_SHA256
            and prior["status"] == "passed" and prior["exit_code"] == 0 and prior["inputs_stable"] is True
            and prior["imports_sha256"] == inputs
            and set(prior["outputs_sha256"]) == {str(stem) + suffix for suffix in base.PARTS},
            "Historical strict recipe/source/import/output qualification differs: " + module)
    return prior


def prerequisite(staged, base, repo, out, ci, index):
    graph = staged.check_binding(base, repo, out)
    staged.check_hydration(base, repo, out)
    ordered = staged.prerequisite_order(base, graph["modules"])
    rows = staged.prerequisite_records(base, out)
    require(index in range(1, 85) and len(rows) == index - 1
            and all(r["status"] == "passed" for r in rows), "Prerequisite cache stages must run once in order")
    for previous in rows:
        require(all(Path(p).is_file() and sha(p) == h for p, h in previous["outputs_sha256"].items()),
                "Earlier requalified prerequisite output changed")
    cache = out / "prerequisite-cache"
    if index == 1:
        cache.mkdir(exist_ok=False)
        staged.notice("acquiring the exact historical prerequisite packet")
        fetch_packet(repo, cache)
        qualify(staged, base, repo, out, graph, cache)
    require(sha(cache / "manifest.json") == MANIFEST_SHA, "Historical prerequisite manifest changed")
    qualification = read(cache / "qualification.json")
    require(qualification == expected_qualification(base, out, cache),
            "Prerequisite cache qualification changed")
    inventory = read(cache / "manifest.json")["files"]
    module = ordered[index - 1]
    base.no_outputs(repo, base.OWNED + ordered[index - 1:])
    source = repo / graph["modules"][module]["source"]
    stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
    stem.parent.mkdir(parents=True, exist_ok=True)
    deps = base.get([os.environ["JAIN_REAL_LEAN"], "--deps", str(source)], repo).splitlines()
    inputs = ci.dependency_artifacts(repo, deps)
    command = [os.environ["LEAN"], "-DwarningAsError=true", "-j1", "-M10000",
        "-o", str(stem) + ".olean", "-i", str(stem) + ".ilean", str(source)]
    receipt = cache / "receipts" / (module + ".json")
    prior = validate_cached_receipt(base, module, source, graph["modules"][module]["source_sha256"],
        stem, inputs, command, receipt, inventory, sha(Path(os.environ["JAIN_REAL_LEAN"])))
    started = time.time()
    staged.notice("requalifying cached prerequisite " + str(index) + "/84: " + module)
    for suffix in base.PARTS:
        member = "prerequisites/" + module.replace(".", "/") + suffix
        old, destination = cache / "original" / member, Path(str(stem) + suffix)
        expected = prior["outputs_sha256"][str(destination)]
        require(sha(old) == inventory[member]["sha256"] == expected,
                "Historical prerequisite facet changed: " + member)
        with old.open("rb") as origin, destination.open("xb") as target:
            shutil.copyfileobj(origin, target, 1024 * 1024)
        require(sha(old) == expected and sha(destination) == expected, "Prerequisite copy changed")
    log = out / "prerequisite-logs" / (module + ".log")
    old_log_member = "control/prerequisite-logs/" + module + ".log"
    old_log = cache / "original" / old_log_member
    require(sha(old_log) == inventory[old_log_member]["sha256"] == prior["log_sha256"],
            "Historical prerequisite log changed")
    write_once(log, old_log.read_bytes())
    require(sha(log) == prior["log_sha256"] and ci.dependency_artifacts(repo, deps) == inputs
            and sha(source) == prior["source_sha256"], "Prerequisite reuse inputs changed")
    row = dict(prior)
    row["reused_from"] = {"run": PRIOR_RUN, "attempt": PRIOR_ATTEMPT, "artifact": PRIOR_ARTIFACT,
        "proof_commit": PRIOR_PROOF, "controller_commit": PRIOR_CONTROLLER,
        "receipt_sha256": sha(receipt), "manifest_sha256": MANIFEST_SHA,
        "qualification_sha256": sha(cache / "qualification.json"),
        "current_inputs_stable": True, "elapsed_seconds": time.time() - started,
        "acceptance": "historical-dependency-compile-requalified-no-owned-proof-acceptance"}
    staged.once(out / "prerequisite-receipts" / (module + ".json"), row)
    staged.update(out / "prerequisite-results.json", {"records": [*rows, row],
        "exact_allowlist": base.EXTRA, "acceptance": "dependency-progress-only"})
    staged.notice("cached prerequisite " + str(index) + "/84 recorded passed: " + module)
    staged.check_binding(base, repo, out)
