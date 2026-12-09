#!/usr/bin/env python3
"""Independent exact-source compiler/origin evidence review for PR124.

Recovered after the host reset from the independent reviewer's earlier code
and reviewed control semantics. No exporter/common-gate code is imported or
executed. GitHub API responses and the official job log must be independently
obtained. A failed/incomplete run, missing check, or mismatching input rejects.
This verifies execution/evidence; independent original-contract review remains
a separate requirement. This program never writes GitHub or blueprint status.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import time
import zipfile

PREFIX = "JainFirst.Unconditional.DiscEquationContinuity."
OWNERS = [PREFIX + x for x in (
    "Readers", "Generic", "OrdinaryBackground", "OrdinaryModel", "Ordinary",
    "TrineData", "TrineLiteral", "Trine", "Main")]
AUDIT = PREFIX + "Audit"
ROOTS = sorted(OWNERS + [AUDIT])
ACTION = "face-pregluing--disc-equation-continuity"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/disc-equation-continuity-20261208-31c2"
WORKFLOW = ".github/workflows/disc-equation-continuity-check-31c2.yml"
WORKFLOW_NAME = "Disc equation continuity scoped check (31c2)"
WORKFLOW_ID = 446127170
CONTRIBUTION = "ci/lean/contributions/disc-equation-continuity-20261208-31c2.json"
EVIDENCE_DIR = "blueprint/evidence/disc-equation-continuity-31c2/"
ORIGINAL = EVIDENCE_DIR + "original-action.json"
ORIGINAL_CLAIM = "2d594ae05250c81beb0bcade563b0b0c93dab60b"
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
GATES = ("tools/lean/ci.py", "tools/lean/lean_gate.py",
         "tools/lean/disc_equation_continuity_evidence_31c2.py", WORKFLOW)
STD3 = {"propext", "Classical.choice", "Quot.sound"}
HEX256 = re.compile(r"[0-9a-f]{64}\Z")
HEX40 = re.compile(r"[0-9a-f]{40}\Z")

# These were independently read before execution. The original common controls
# remain unchanged from the authenticated edb9b550/run4 source packet. The
# cache-only workflow revision was independently re-reviewed; see
# workflow-pin-update-review.md. Updating any pin requires independent source
# re-review, not simply copying a new producer digest.
PINS = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "tools/lean/disc_equation_continuity_evidence_31c2.py": "5bda3386087c6e4599436498f7f5faea72a60b28e8cfd12dde70cb343b250dfc",
    WORKFLOW: "316272209d501b129f9340dfea2357032a735438f05b7149708efc10121f125c",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "JainFirst/Unconditional/DiscEquationContinuity/Audit.lean": "ba352be574a5f342f90d217defb20b6a5e936fdca7637392c7f65417aa77ca7d",
}
IDENTITY = {
    "schema": "jain-lean-checkpoint-v1", "platform": "Linux", "architecture": "x86_64",
    "compiler_version": "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)",
    "compiler_sha256": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "lake_version": "Lake version 5.0.0-src+611c117 (Lean version 4.36.0)",
    "configuration": {n: PINS[n] for n in CONFIGS},
}
STEPS = (
    "Install the pinned Lean toolchain", "Verify the unchanged common build gates",
    "Compute the compatible native cache key", "Verify the base of the exact checked integration commit",
    "Plan the exact owned implementation and exhaustive audit roots", "Restore compatible incremental artifacts",
    "Restore locked package sources and official mathlib cache", "Run existing incremental and fresh owned-root checks",
    "Package complete scoped compiler evidence", "Publish small logs, receipts, hashes, and owned fresh outputs")

# Independently enumerated required public heads, never read from a packet's
# summaries or inferred by trusting its Audit source. Prefix d: means definition;
# every remaining entry is a theorem. The actual originating inventory is larger.
PUBLIC = {
    "Readers": "d:rawReader d:dsReader d:dtReader d:d0Reader d:valueReader continuous_rawReader continuous_readers readers_ae valueReader_eq d:flatEquation d:pulledEquation pulledEquation_eq_flat",
    "Generic": "d:UniformStateC1On UniformStateC1On.continuousOn_fderiv_zero UniformStateC1On.mono UniformStateC1On.postcomp_isometry exists_uniformC1_of_restoredModel",
    "OrdinaryBackground": "d:ordinaryFlatCentre continuous_ordinaryFlatCentre_Icc exists_ordinary_local_coefficient_data",
    "OrdinaryModel": "d:ordinaryParameter continuous_ordinaryParameter ordinaryParameter_zero_mem ordinaryFlatEquation_ae ordinaryFlatEquation_eq_model",
    "Ordinary": "exists_ordinary_flat_uniformC1 exists_ordinary_uniformC1 exists_ordinary_closed_uniformC1",
    "TrineData": "trineFixedCoefficients_contDiff d:trineFlatOffset continuous_trineFlatOffset_Icc trineFlatEquation_ae exists_trineLocalCoefficientData",
    "TrineLiteral": "d:trineRestoredParameter continuous_trineRestoredParameter trineEquation_eq_banach",
    "Trine": "exists_trineUniformC1Flat exists_trineUniformC1 trinePulledEquation_zero",
    "Main": "d:LocalC1Equation pulledEquation_zero ordinary_localC1 trine_localC1 original_disc_equation_continuity",
}
REQUIRED = {PREFIX + name.removeprefix("d:"): (PREFIX + owner, "definition" if name.startswith("d:") else "theorem")
            for owner, names in PUBLIC.items() for name in names.split()}


class Rejected(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def unique(pairs):
    result = {}
    for k, v in pairs:
        require(k not in result, "Duplicate JSON key: " + k)
        result[k] = v
    return result


def loads(data):
    def reject_constant(x):
        raise Rejected("Nonfinite JSON: " + x)
    return json.loads(data, object_pairs_hook=unique, parse_constant=reject_constant)


def load(path):
    require(path.is_file() and not path.is_symlink(), "Missing/linked input: " + str(path))
    return loads(path.read_bytes())


def sha(data): return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def hex256(x): return isinstance(x, str) and HEX256.fullmatch(x) is not None


def path_checked(name, absolute=False):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name, "Invalid path")
    p = PurePosixPath(name)
    require(p.is_absolute() == absolute and ".." not in p.parts and str(p) == name,
            "Unsafe/noncanonical path: " + name)
    return p


def git(repo, *args, binary=False):
    p = subprocess.run(["git", "-c", "core.pager=cat", *args], cwd=repo,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    require(p.returncode == 0, "Required Git object/check unavailable: " + " ".join(args)
            + "\n" + p.stderr.decode(errors="replace")[:1200])
    return p.stdout if binary else p.stdout.decode().strip()


def source_path(module): return module.replace(".", "/") + ".lean"


def action_nodes(obj):
    if isinstance(obj, dict):
        if obj.get("id") == ACTION:
            yield obj
        for value in obj.values(): yield from action_nodes(value)
    elif isinstance(obj, list):
        for value in obj: yield from action_nodes(value)


def read_job_log(path):
    require(path.is_file() and not path.is_symlink(), "Official job log is absent")
    if not zipfile.is_zipfile(path):
        require(path.stat().st_size < 128 * 1024**2, "Job log exceeds review budget")
        return path.read_text(errors="replace")
    chunks, seen = [], set()
    with zipfile.ZipFile(path) as z:
        require(sum(x.file_size for x in z.infolist()) < 128 * 1024**2, "Logs ZIP exceeds review budget")
        for i in z.infolist():
            if i.is_dir(): continue
            path_checked(i.filename)
            require(i.filename not in seen, "Duplicate official log filename")
            seen.add(i.filename)
            if i.filename.endswith(".txt"): chunks.append(z.read(i).decode(errors="replace"))
    return "\n".join(chunks)


def verify_external(a):
    run, jobs, pr, commit = [load(p) for p in (a.run_api, a.jobs_api, a.pr_api, a.integration_api)]
    require(HEX40.fullmatch(a.head or "") is not None, "Supply exact independently designated source SHA")
    require(run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPOSITORY, "Wrong run repository")
    require((run["path"], run["name"], run["workflow_id"]) == (WORKFLOW, WORKFLOW_NAME, WORKFLOW_ID), "Wrong workflow identity")
    require((run["event"], run["head_branch"], run["head_sha"]) == ("pull_request", BRANCH, a.head), "Run is not exact requested source")
    require((run["status"], run["conclusion"]) == ("completed", "success"), "Workflow has not completed successfully")
    require(pr["number"] == 124 and pr["head"]["ref"] == BRANCH and pr["head"]["sha"] == a.head
            and pr["head"]["repo"]["full_name"] == pr["base"]["repo"]["full_name"] == REPOSITORY,
            "Current PR/source/repository differs")
    prs = [p for p in run["pull_requests"] if p["number"] == 124]
    require(len(prs) == 1 and prs[0]["head"]["sha"] == a.head, "Run PR binding missing/ambiguous")
    event_base = prs[0]["base"]["sha"]
    selected = [j for j in jobs["jobs"] if j["name"] == "check" and j["run_id"] == run["id"]]
    require(len(selected) == 1, "No unique scoped check job")
    job = selected[0]
    require(job.get("run_attempt", run["run_attempt"]) == run["run_attempt"] and job["head_sha"] == a.head
            and (job["status"], job["conclusion"]) == ("completed", "success"), "Wrong/unsuccessful job attempt")
    for name in STEPS:
        matches = [s for s in job["steps"] if s["name"] == name]
        require(len(matches) == 1 and (matches[0]["status"], matches[0]["conclusion"]) == ("completed", "success"),
                "Missing/unsuccessful required step: " + name)
    log = read_job_log(a.job_log)
    bound = set(re.findall(r"Checked integration ([0-9a-f]{40}) against actual base ([0-9a-f]{40}); event base ([0-9a-f]{40})", log))
    require(len(bound) == 1, "Official job log does not bind one exact integration/base")
    integration, base, logged_event = next(iter(bound))
    require(logged_event == event_base, "Logged/API event base disagree")
    require("python3 tools/lean/ci.py build --plan .lean-ci/plan.json --fresh --jobs 1 --memory-mib 10000" in log,
            "Official log lacks exact fresh build command")
    require(commit["sha"] == integration and [p["sha"] for p in commit["parents"]] == [base, a.head], "Integration API parent mismatch")
    require(git(a.repo, "rev-list", "--parents", "-n", "1", integration).split() == [integration, base, a.head], "Actual Git integration differs")
    git(a.repo, "merge-base", "--is-ancestor", event_base, base)
    checkout = git(a.repo, "rev-parse", "HEAD")
    git(a.repo, "merge-base", "--is-ancestor", a.head, checkout)
    delivery = git(a.repo, "diff", "--name-only", a.head, checkout, "--").splitlines()
    require(all(p.startswith(EVIDENCE_DIR) for p in delivery), "Checkout differs outside evidence-only delivery files")
    for name, digest in PINS.items():
        for revision in (a.head, integration):
            require(sha(git(a.repo, "show", revision + ":" + name, binary=True)) == digest,
                    "Previously reviewed control/config/Audit bytes changed: " + name)
    original = loads(git(a.repo, "show", a.head + ":" + ORIGINAL, binary=True))
    claimed = loads(git(a.repo, "show", ORIGINAL_CLAIM + ":blueprint/milestones.json", binary=True))
    require(list(action_nodes(claimed)) == [original], "Original action differs from original immutable claim")
    for revision in (a.head, integration):
        require(loads(git(a.repo, "show", revision + ":" + ORIGINAL, binary=True)) == original,
                "Frozen original-action snapshot changed")
        require(list(action_nodes(loads(git(a.repo, "show", revision + ":blueprint/milestones.json", binary=True)))) == [original],
                "Original action fields/hypotheses/status changed before acceptance")
    require(load(a.repo / ORIGINAL) == original and list(action_nodes(load(a.repo / "blueprint/milestones.json"))) == [original],
            "Current snapshot/blueprint original action changed")
    return run, job, integration, base, event_base, checkout, delivery


def read_packet(a, run):
    api = load(a.artifact_api)
    expected_name = f"disc-equation-continuity-check-31c2-{run['id']}-{run['run_attempt']}"
    selected = [x for x in api.get("artifacts", [api]) if x["name"] == expected_name]
    require(len(selected) == 1, "No unique exact expected artifact")
    artifact = selected[0]; arun = artifact["workflow_run"]
    require(artifact["expired"] is False and arun["id"] == run["id"] and arun["head_sha"] == a.head
            and arun["head_branch"] == BRANCH, "Artifact API has wrong run/source or is expired")
    require(a.artifact_zip.is_file() and not a.artifact_zip.is_symlink(), "Original artifact ZIP missing/linked")
    zip_hash = file_sha(a.artifact_zip)
    require(artifact.get("digest") == "sha256:" + zip_hash and artifact["size_in_bytes"] == a.artifact_zip.stat().st_size,
            "Original ZIP does not match independent GitHub API digest/size")
    with zipfile.ZipFile(a.artifact_zip) as z:
        entries = z.infolist()
        require(len(entries) == 3 and {i.filename for i in entries} == {"evidence.tar.gz", "evidence.sha256", "manifest.json"},
                "Unexpected/duplicate ZIP members")
        require(sum(i.file_size for i in entries) <= 130 * 1024**2, "ZIP expands beyond budget")
        for i in entries:
            require(not i.is_dir() and not stat.S_ISLNK((i.external_attr >> 16) & 0xFFFF) and not i.flag_bits & 1,
                    "Linked/directory/encrypted ZIP member")
        compressed = z.read("evidence.tar.gz"); raw_manifest = z.read("manifest.json")
        archive_hash = sha(compressed)
        require(z.read("evidence.sha256") == (archive_hash + "  evidence.tar.gz\n").encode(), "Archive checksum mismatch")
    require(len(compressed) <= 128 * 1024**2, "Archive transfer budget exceeded")
    manifest = loads(raw_manifest); inventory = manifest["files"]
    require(isinstance(inventory, dict) and inventory, "Empty/malformed inventory")
    for name, row in inventory.items():
        path_checked(name)
        require(set(row) == {"sha256", "bytes"} and hex256(row["sha256"]) and type(row["bytes"]) is int and row["bytes"] >= 0,
                "Malformed inventory hash/size")
    blobs, metadata = {}, {}
    with tarfile.open(fileobj=io.BytesIO(compressed), mode="r:gz") as tar:
        members = tar.getmembers(); names = [m.name for m in members]
        require(len(names) == len(set(names)) and set(names) == set(inventory) | {"manifest.json"}, "Tar inventory mismatch/duplicates")
        require(sum(m.size for m in members) <= 385 * 1024**2, "Tar expands beyond budget")
        for m in members:
            path_checked(m.name)
            require(m.isfile() and not m.issym() and not m.islnk() and not m.sparse, "Nonregular/sparse tar member")
            f = tar.extractfile(m); require(f is not None, "Tar member body missing")
            digest = hashlib.sha256(); chunks = []; length = 0
            keep = not m.name.startswith("run/strict/")
            for chunk in iter(lambda: f.read(1024 * 1024), b""):
                digest.update(chunk); length += len(chunk)
                if keep: chunks.append(chunk)
            require(length == m.size, "Truncated member")
            if m.name == "manifest.json": require(b"".join(chunks) == raw_manifest, "Inner/outer manifest bytes differ")
            else: require(inventory[m.name] == {"sha256": digest.hexdigest(), "bytes": length}, "Member hash/size differs: " + m.name)
            metadata[m.name] = {"sha256": digest.hexdigest(), "bytes": length, "mtime": m.mtime}
            if keep: blobs[m.name] = b"".join(chunks)
    require(manifest["uncompressed_bytes"] == sum(x["bytes"] for x in inventory.values()), "Wrong inventory total")
    return artifact, manifest, blobs, metadata, zip_hash, archive_hash


def verify_sources(a, run, integration, base, event_base, manifest, blobs):
    require(manifest["schema"] == "disc-equation-continuity-scoped-check-evidence-31c2/v1", "Wrong evidence schema")
    require(manifest["action"] == ACTION and manifest["owned_roots"] == ROOTS and manifest["audit_roots"] == [AUDIT], "Wrong owned/audit scope")
    require(manifest["source_commit"] == integration, "Manifest is not independently bound integration")
    expected = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(run["id"]), "GITHUB_RUN_ATTEMPT": str(run["run_attempt"]),
        "GITHUB_WORKFLOW_SHA": integration, "GITHUB_EVENT_NAME": "pull_request", "GITHUB_SHA": integration,
        "PR_HEAD_SHA": a.head, "BASE_SHA": event_base, "CHECKED_BASE_SHA": base, "PR_NUMBER": "124", "PR_HEAD_REF": BRANCH}
    require(manifest["producer"] == expected, "Producer fields disagree with independent execution identity")
    require(manifest["borrowed_dependency_files_included"] is False, "Unexpected borrowed dependency bodies")
    sources = {source_path(m) for m in ROOTS} | set(CONFIGS) | set(GATES) | {CONTRIBUTION}
    require({n.removeprefix("source/") for n in blobs if n.startswith("source/")} == sources, "Wrong complete source/control inventory")
    for name in sources:
        body = blobs["source/" + name]
        for revision in (a.head, integration):
            require(body == git(a.repo, "show", revision + ":" + name, binary=True), "Exported source not exact commit bytes: " + name)
        p = a.repo / name
        require(p.is_file() and not p.is_symlink() and p.read_bytes() == body, "Uncommitted source/control change: " + name)
    require(loads(blobs["source/" + CONTRIBUTION]) == {"action": ACTION, "roots": OWNERS, "audits": [AUDIT]}, "Wrong contribution manifest")
    require(manifest["identity"] == IDENTITY, "Compiler/native release/configuration identity mismatch")
    for name in CONFIGS: require(sha(blobs["source/" + name]) == IDENTITY["configuration"][name], "Configuration not source-bound")
    return {m: sha(blobs["source/" + source_path(m)]) for m in ROOTS}


def owner_of_output(path):
    p = PurePosixPath(path)
    for module in ROOTS:
        stem = PurePosixPath(module.replace(".", "/"))
        if p.parent == stem.parent and p.name.startswith(stem.name + "."): return module
    return None


def finite(x): return type(x) in (int, float) and math.isfinite(x)


def verify_build(a, integration, base, manifest, blobs, metadata, hashes):
    names = ("plan", "summary", "strict-results", "strict-inherited")
    require(all("run/" + n + ".json" in blobs for n in names), "Fresh strict evidence is incomplete")
    plan, summary, results, inherited = [loads(blobs["run/" + n + ".json"]) for n in names]
    require(plan["schema"] == "jain-lean-checkpoint-v1" and plan["source_commit"] == integration
            and plan["action"] == ACTION and plan["roots"] == ROOTS and plan["audits"] == [AUDIT]
            and plan["whole_project"] is False and plan["base"] == plan["comparison_base"] == base, "Wrong exact build plan/base/scope")
    require(plan["changed_paths"] == git(a.repo, "diff", "--no-renames", "--name-only", base, integration, "--").splitlines(), "Plan changed paths disagree")
    require(plan["source_sha256"] == hashes and summary["plan"] == plan and summary["schema"] == plan["schema"]
            and summary["identity"] == IDENTITY, "Plan/summary/source/compiler bindings disagree")
    require(summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0, "Fresh build did not finish successfully")
    require(manifest["build_status"] == summary["status"] and manifest["strict_results_present"] is True
            and manifest["borrowed_inventory_present"] is True, "Manifest/build evidence inconsistent")
    require(all(finite(summary[k]) for k in ("started_unix", "finished_unix", "elapsed_seconds"))
            and summary["started_unix"] > 0 and summary["finished_unix"] >= summary["started_unix"]
            and abs(summary["elapsed_seconds"] - summary["finished_unix"] + summary["started_unix"]) < 2, "Invalid build timing")
    records = results["records"]
    require(results["audits"] == [AUDIT] and len(records) == 10 and Counter(r["module"] for r in records) == Counter(ROOTS), "Missing/repeated/extra strict roots")
    require(inherited["owned_roots"] == ROOTS and inherited["inputs_stable"] is True
            and isinstance(inherited["borrowed"], dict) and inherited["borrowed"], "Inherited inventory missing/unstable")
    borrowed = inherited["borrowed"]; outputs = {}; all_inputs = {}; passed = set()
    repo_dir = strict_dir = gate = None
    previous_end = summary["started_unix"]; position = -1
    driver = blobs.get("run/logs/fresh-driver.log", b"").decode("utf-8")
    require(driver, "Full fresh-driver log missing")
    abi = sha(json.dumps(IDENTITY, sort_keys=True).encode())[:32]
    for r in records:
        m = r["module"]
        require(r["status"] == "passed" and r["exit_code"] == 0 and r["inputs_stable"] is True, "Failed/blocked/unstable strict root: " + m)
        require(r["source_sha256"] == hashes[m] and r["compiler_sha256"] == IDENTITY["compiler_sha256"], "Strict source/compiler identity mismatch")
        c, invocation = r["compiler_command"], r["command"]
        require(isinstance(c, list) and len(c) == 9 and all(isinstance(s, str) for s in c)
                and c[1:5] == ["-DwarningAsError=true", "-j1", "-M10000", "-o"] and c[6] == "-i", "Actual native compiler flags/arity differ")
        compiler, opath, ipath, spath = [path_checked(c[i], True) for i in (0, 5, 7, 8)]
        require(str(compiler).endswith("/toolchains/leanprover--lean4---v4.36.0/bin/lean"), "Wrong native compiler executable")
        source_rel = PurePosixPath(source_path(m))
        require(spath.parts[-len(source_rel.parts):] == source_rel.parts, "Wrong actual compiler source")
        current_repo = PurePosixPath(*spath.parts[:-len(source_rel.parts)])
        if repo_dir is None:
            repo_dir = current_repo; tail = PurePosixPath(m.replace(".", "/") + ".olean")
            require(opath.parts[-len(tail.parts):] == tail.parts, "Wrong output suffix")
            strict_dir = PurePosixPath(*opath.parts[:-len(tail.parts)])
            require(strict_dir.parent.parent == repo_dir / ".lean-ci/runs" and strict_dir.name == "strict"
                    and strict_dir.parent.name.isdigit(), "Outputs are not in a fresh private run namespace")
            gate = repo_dir / ".lean-ci/toolchains" / abi / "bin/lean"
        require(current_repo == repo_dir and opath == strict_dir / (m.replace(".", "/") + ".olean")
                and ipath == opath.with_suffix(".ilean"), "Compiler source/output escaped namespace")
        require(invocation == [str(gate), *c[1:]], "Actual invocation differs from unchanged reviewed gate")
        line = "+ " + " ".join(invocation)
        require(driver.count(line) == 1 and driver.find(line) > position, "Exact invocation absent/repeated/out of order in driver")
        position = driver.find(line)
        started, elapsed = r["started_unix"], r["elapsed_seconds"]
        require(finite(started) and finite(elapsed) and elapsed > 0 and started >= previous_end - 0.01
                and started + elapsed <= summary["finished_unix"] + 2, "Inconsistent compiler timing")
        previous_end = started + elapsed
        log_name = "run/logs/" + m + ".log"
        require(log_name in blobs and sha(blobs[log_name]) == r["log_sha256"], "Actual strict log hash mismatch")
        log = blobs[log_name].decode("utf-8")
        require(not re.search(r"(?im)(?:^|\n)(?:[^\n]*:\d+:\d+:\s*)?(?:error|warning):", log)
                and "sorryAx" not in log and "declaration uses 'sorry'" not in log, "Strict error/warning/admitted proof")
        imports = r["imports_sha256"]
        require(isinstance(imports, dict) and imports and all(hex256(x) for x in imports.values()), "Actual import inventory missing/malformed")
        for name, digest in imports.items():
            p = path_checked(name, True)
            require(name not in all_inputs or all_inputs[name] == digest, "Input changed between strict roots")
            all_inputs[name] = digest
            if p.is_relative_to(strict_dir):
                rel = p.relative_to(strict_dir); owner = owner_of_output(str(rel))
                if owner:
                    require(owner in passed and outputs.get("strict/" + str(rel)) == digest, "Owned import was not freshly built with these bytes")
                else:
                    require(name in borrowed and borrowed[name]["sha256"] == digest, "Project input lacks matching borrowed provenance")
            else:
                require("JainFirst" not in p.parts and p.name != "JainFirst.olean", "Project import bypasses fresh namespace")
        source = blobs["source/" + source_path(m)].decode("utf-8")
        direct = {n for n in re.findall(r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$", source) if n in ROOTS}
        require(direct <= passed, "Owned dependency compiled out of order")
        for imported in direct:
            require(str(strict_dir / (imported.replace(".", "/") + ".olean")) in imports, "Actual --deps misses direct owned import")
            for rel, digest in outputs.items():
                if owner_of_output(rel.removeprefix("strict/")) == imported:
                    require(imports.get(str(strict_dir.parent / rel)) == digest, "Owned input companion missing/changed")
        produced = r["outputs_sha256"]
        require(isinstance(produced, dict) and produced, "Actual fresh output inventory missing")
        stem = "strict/" + m.replace(".", "/")
        for suffix in (".olean", ".ilean", ".olean.private", ".olean.server"):
            require(stem + suffix in produced, "Missing native/private/server output")
        for rel, digest in produced.items():
            path_checked(rel)
            require(rel.startswith("strict/") and owner_of_output(rel.removeprefix("strict/")) == m and hex256(digest), "Output escaped owner basename")
            name = "run/" + rel
            require(name in metadata and metadata[name]["sha256"] == digest and metadata[name]["bytes"] > 0, "Actual fresh output absent/empty/substituted")
            require(started - 2 <= metadata[name]["mtime"] <= started + elapsed + 2, "Output not freshly written during invocation")
            require(rel not in outputs, "Duplicate fresh output")
            outputs[rel] = digest
        passed.add(m)
    require({n.removeprefix("run/") for n in metadata if n.startswith("run/strict/")} == set(outputs), "Exported output inventory differs from receipts")
    for name, entry in borrowed.items():
        p = path_checked(name, True)
        require(p.is_relative_to(strict_dir) and isinstance(entry, dict) and set(entry) == {"source", "sha256"}
                and hex256(entry["sha256"]), "Malformed inherited namespace record")
        rel = p.relative_to(strict_dir)
        require(owner_of_output(str(rel)) is None, "Cached owned output leaked into initial namespace")
        require(path_checked(entry["source"], True) == repo_dir / ".lake/build/lib/lean" / rel, "Inherited source path mismatch")
        require(name not in all_inputs or all_inputs[name] == entry["sha256"], "Inherited digest conflicts with actual input")
    expected = {"run/" + n + ".json" for n in names} | {"run/logs/incremental.log", "run/logs/fresh-driver.log"}
    expected |= {"run/logs/" + m + ".log" for m in ROOTS} | {"run/" + n for n in outputs}
    require({n for n in metadata if n.startswith("run/")} == expected, "Unexpected/missing run evidence member")
    return records, borrowed, outputs


def verify_audit(blobs):
    require(len(REQUIRED) == 44 and len(PUBLIC) == 9, "Independent public inventory invariant failed")
    log = blobs["run/logs/" + AUDIT + ".log"].decode("utf-8")
    parsed = {"AXIOMS": [], "ORIGIN": [], "SUMMARY": []}
    for line in log.splitlines():
        if "DISC_EQUATION_CONTINUITY_" not in line: continue
        match = re.search(r"\bDISC_EQUATION_CONTINUITY_(AXIOMS|ORIGIN|SUMMARY) (\{.*\})\s*$", line)
        require(match is not None, "Malformed/truncated actual audit row")
        parsed[match[1]].append(loads(match[2]))
    rows, origins, summaries = parsed["AXIOMS"], parsed["ORIGIN"], parsed["SUMMARY"]
    require(rows and len(origins) == 9 and Counter(o["module"] for o in origins) == Counter(OWNERS)
            and len(summaries) == 1, "Incomplete/duplicate actual origins or aggregate audit")
    seen, seen_required, axioms = set(), set(), set()
    for row in rows:
        require(set(row) == {"name", "module", "private", "required_public", "kind", "axioms"}, "Audit row shape changed")
        require(row["module"] in OWNERS and isinstance(row["name"], str) and row["name"] and row["name"] not in seen,
                "Unknown/duplicate originating declaration")
        seen.add(row["name"])
        require(type(row["private"]) is bool and type(row["required_public"]) is bool, "Invalid publicity flags")
        require(row["kind"] in {"definition", "theorem", "opaque", "inductive", "constructor", "recursor"}, "Originating axiom/unknown kind")
        require(isinstance(row["axioms"], list) and all(isinstance(x, str) for x in row["axioms"])
                and set(row["axioms"]) <= STD3, "Nonstandard recursive axiom in " + row["name"])
        axioms.update(row["axioms"]); required = REQUIRED.get(row["name"])
        require(row["required_public"] == (required is not None), "Required public inventory flag disagrees")
        if required:
            require((row["module"], row["kind"]) == required and row["private"] is False, "Required head wrong owner/kind/publicity")
            seen_required.add(row["name"])
    require(seen_required == set(REQUIRED), "Missing required public head")
    private_total = 0
    for origin in origins:
        owned = [r for r in rows if r["module"] == origin["module"]]
        private = sum(r["private"] for r in owned); required = sum(r["required_public"] for r in owned)
        require(origin == {"module": origin["module"], "declarations": len(owned), "private": private, "required_public": required}
                and owned, "Origin counts omit or disagree with actual rows")
        private_total += private
    summary = summaries[0]
    require(set(summary) == {"origins", "declarations", "private", "required_public", "distinct_axioms"}
            and summary["origins"] == 9 and summary["declarations"] == len(rows) and summary["private"] == private_total
            and summary["required_public"] == 44 and len(summary["distinct_axioms"]) == len(set(summary["distinct_axioms"]))
            and set(summary["distinct_axioms"]) == axioms, "Aggregate audit does not reconcile")
    return summary, origins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--head", required=True, help="Independent final mathematical source SHA, not read from packet")
    for name in ("run-api", "jobs-api", "pr-api", "integration-api", "artifact-api", "job-log", "artifact-zip", "report"):
        parser.add_argument("--" + name, required=True, type=Path)
    a = parser.parse_args(); a.repo = a.repo.resolve()
    report = {"schema": "independent-disc-equation-evidence-review-31c2/v2", "accepted": False,
              "reviewer": "/root/rank_gaps", "validator_sha256": file_sha(Path(__file__)),
              "created_unix": time.time(), "expected_source_head": a.head,
              "mathematical_contract_acceptance": "separate independent contract reviews required"}
    try:
        report["independent_metadata_sha256"] = {n: file_sha(getattr(a, n)) for n in
            ("run_api", "jobs_api", "pr_api", "integration_api", "artifact_api", "job_log")}
        run, job, integration, base, event_base, checkout, delivery = verify_external(a)
        artifact, manifest, blobs, metadata, zip_hash, archive_hash = read_packet(a, run)
        hashes = verify_sources(a, run, integration, base, event_base, manifest, blobs)
        records, borrowed, outputs = verify_build(a, integration, base, manifest, blobs, metadata, hashes)
        summary, origins = verify_audit(blobs)
        report.update(accepted=True, acceptance_scope="exact-source fresh compiler evidence and exhaustive Std3 origin audit",
            repository=REPOSITORY, pr=124, source_head=a.head, integration_commit=integration, checked_base=base,
            event_base=event_base, checkout_commit=checkout, unexecuted_evidence_only_delivery_paths=delivery,
            run_id=run["id"], run_attempt=run["run_attempt"], job_id=job["id"], artifact_id=artifact["id"],
            artifact_name=artifact["name"], workflow=WORKFLOW, artifact_zip_sha256=zip_hash, evidence_archive_sha256=archive_hash,
            implementation_roots=OWNERS, audit_roots=[AUDIT], source_sha256=hashes, strict_compiler_records=len(records),
            inherited_files=len(borrowed), owned_output_files=len(outputs), audit_summary=summary, origin_summaries=origins,
            original_action_unchanged=True, reviewed_control_sha256=PINS,
            limitations=["Compiler execution is established by independently obtained hosted-run/log/artifact metadata and unchanged reviewed gate semantics; no local re-elaboration was performed.",
                         "Borrowed dependency bodies are intentionally absent; their stable input hashes, fresh owned-import links and common-gate attestations were cross-checked.",
                         "This executable does not replace independent mathematical/original-contract review or authorize a blueprint status mutation."])
        code = 0
    except (Rejected, KeyError, TypeError, ValueError, OSError, tarfile.TarError, zipfile.BadZipFile) as error:
        report["rejection"] = f"{type(error).__name__}: {error}"; code = 1
    a.report.parent.mkdir(parents=True, exist_ok=True)
    a.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"accepted": report["accepted"], "report": str(a.report), "rejection": report.get("rejection")}, sort_keys=True))
    return code


if __name__ == "__main__":
    sys.exit(main())
