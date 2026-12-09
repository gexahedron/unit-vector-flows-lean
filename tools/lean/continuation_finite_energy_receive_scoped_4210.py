#!/usr/bin/env python3
"""Token-free local verification of original scoped compiler evidence.

Provider JSON and source snapshots are supplied from authenticated GitHub
connector reads and retained with hashes. This program checks their consistency
and the complete artifact bytes; it cannot authenticate unsigned local JSON by
itself. It executes no artifact code, compiler, cache restore or repository write.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import stat
import tarfile
import zipfile
from pathlib import Path, PurePosixPath

SCHEMA = "jain-lean-checkpoint-v1"
STD3 = {"propext", "Classical.choice", "Quot.sound"}
SHA40 = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
SIX = {".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".ilean"}
CONTROLS = (".github/workflows/lean-ci.yml", "tools/lean/ci.py",
            "tools/lean/lean_gate.py", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
            "ci/lean/contributions/continuation-finite-energy-4210.json")
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(data)
    return h.hexdigest()


def json_file(path):
    return json.loads(path.read_text())


def put_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def safe_path(name):
    p = PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and "\\" not in name
         and p.as_posix() == name and name not in ("", "."),
         "Unsafe archive or output name: " + name)
    return p



def blob_sha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def provider_file(provider, name):
    path = provider / name
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 64 * 1024**2,
         "Missing, linked or oversized provider record: " + name)
    return json_file(path)


def inspect_provider(spec, provider, zip_path, work):
    run = provider_file(provider, "run.json")
    jobs = provider_file(provider, "jobs.json")
    artifacts = provider_file(provider, "artifacts.json")
    run_id, attempt = spec["producer_run_id"], spec["producer_attempt"]
    need(run["id"] == run_id and run["run_attempt"] == attempt, "Wrong producer attempt")
    need(run["status"] == "completed" and run["conclusion"] == "success",
         "Producer run has not completed successfully")
    need(run["head_sha"] == spec["producer_head"] and run["event"] == "pull_request",
         "Producer head/event differs from the reviewed integration")
    need(run["path"] == spec["producer_workflow"], "Unexpected producer workflow")
    need(all(run[key]["full_name"] == spec["repository"]
             for key in ("repository", "head_repository")), "Foreign producer repository")
    need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Unexpected producer job inventory")
    job = jobs["jobs"][0]
    need(job["name"] == "check" and job["run_id"] == run_id
         and job["status"] == "completed" and job["conclusion"] == "success",
         "Producer scoped-check job did not succeed")
    required_steps = {
        "Install the pinned Lean toolchain",
        "Verify exact proof, controls, compiler and checked PR integration",
        "Verify the unchanged common build gates", "Compute the compatible native cache key",
        "Plan the exact owned implementation and exhaustive audit roots",
        "Restore compatible incremental artifacts",
        "Restore locked package sources and official mathlib cache",
        "Run existing incremental and fresh owned-root checks",
        "Package complete scoped compiler evidence",
        "Publish small logs, receipts, hashes, and owned fresh outputs",
    }
    by_name = {step["name"]: step for step in job["steps"]}
    need(all(name in by_name and by_name[name]["conclusion"] == "success"
             for name in required_steps), "A required producer step did not succeed")
    need(len(by_name) == len(job["steps"]), "Duplicate producer step names")
    log = provider / "producer-job.log"
    need(log.is_file() and not log.is_symlink() and log.stat().st_size <= 128 * 1024**2,
         "Missing, linked or oversized original producer job log")
    need(artifacts["total_count"] == len(artifacts["artifacts"]) <= 100,
         "Artifact pagination requires explicit review")
    name = f"continuation-finite-energy-check-4210-{run_id}-{attempt}"
    selected = [a for a in artifacts["artifacts"] if a["name"] == name]
    need(len(selected) == 1 and not selected[0]["expired"], "Missing/ambiguous/expired evidence")
    artifact = selected[0]
    need(artifact.get("workflow_run", {}).get("id") == run_id
         and artifact["workflow_run"].get("head_sha") == spec["producer_head"],
         "Artifact producer identity differs")
    declared = artifact.get("digest", "")
    need(declared.startswith("sha256:") and SHA256.fullmatch(declared[7:]),
         "Provider does not supply an authenticated ZIP digest")
    need(zip_path.is_file() and not zip_path.is_symlink()
         and zip_path.stat().st_size == artifact["size_in_bytes"] <= 160 * 1024**2,
         "Provider ZIP size differs or exceeds the small-artifact bound")
    need(sha(zip_path) == declared[7:], "Artifact ZIP digest differs from provider API")
    with zipfile.ZipFile(zip_path) as archive:
        members = archive.infolist()
        need(len(members) == 3 and {m.filename for m in members}
             == {"evidence.tar.gz", "evidence.sha256", "manifest.json"},
             "Unexpected scoped-evidence ZIP inventory")
        for member in members:
            need(not member.is_dir() and not member.flag_bits & 1
                 and stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFREG),
                 "Linked, nonregular, directory or encrypted evidence ZIP member")
        need(archive.getinfo("manifest.json").file_size <= 4 * 1024**2
             and archive.getinfo("evidence.sha256").file_size <= 256
             and archive.getinfo("evidence.tar.gz").file_size <= 128 * 1024**2,
             "Oversized scoped-evidence ZIP member")
        fields = archive.read("evidence.sha256").decode("ascii").split()
        need(len(fields) == 2 and fields[1] == "evidence.tar.gz"
             and SHA256.fullmatch(fields[0]), "Malformed authenticated inner checksum")
        manifest_raw = archive.read("manifest.json")
        inner = work / "evidence.tar.gz"
        with archive.open("evidence.tar.gz") as source, inner.open("xb") as target:
            shutil.copyfileobj(source, target, 1024 * 1024)
    need(sha(inner) == fields[0], "Original scoped archive SHA256 differs")
    return run, job, artifact, log, inner, fields[0], manifest_raw


def verify_scoped_archive(archive, expected_sha, manifest_raw, spec, out):
    need(sha(archive) == expected_sha, "Scoped archive changed before verification")
    seen, unpacked = set(), 0
    metadata = None
    expected_sources = {"source/" + path for path in spec["pinned_files_sha256"]}
    expected_strict = {
        "run/strict/" + module.replace(".", "/") + suffix
        for module in spec["implementation_roots"] + spec["audit_roots"] for suffix in SIX}
    with tarfile.open(archive, "r|gz") as tar:
        for member in tar:
            name = member.name
            safe_path(name)
            need(member.isfile() and name not in seen, "Nonregular or duplicate tar member")
            seen.add(name)
            unpacked += member.size
            need(unpacked <= 388 * 1024**2, "Scoped evidence exceeds its full unpacked bound")
            source = tar.extractfile(member)
            need(source is not None, "Missing scoped member body")
            if metadata is None:
                need(name == "manifest.json" and member.size <= 4 * 1024**2,
                     "Expected bounded first scoped manifest")
                raw = source.read()
                need(raw == manifest_raw, "Outer and inner manifest bytes differ")
                metadata = json.loads(raw)
                need(metadata.get("schema") == "continuation-finite-energy-scoped-check-evidence-4210/v1",
                     "Scoped manifest schema differs")
                inventory = metadata.get("files")
                need(isinstance(inventory, dict) and "manifest.json" not in inventory,
                     "Invalid complete scoped inventory")
                for path, row in inventory.items():
                    safe_path(path)
                    need(isinstance(row, dict) and set(row) == {"bytes", "sha256"}
                         and isinstance(row["bytes"], int) and 0 <= row["bytes"] <= 384 * 1024**2
                         and isinstance(row["sha256"], str) and SHA256.fullmatch(row["sha256"]),
                         "Invalid scoped member digest or size")
                    parts = PurePosixPath(path).parts
                    need(path in expected_sources or path in expected_strict
                         or path == "transport/finite-energy-4210-donor.json"
                         or (len(parts) == 2 and parts[0] == "run" and path.endswith(".json"))
                         or (len(parts) == 3 and parts[:2] == ("run", "logs") and path.endswith(".log")),
                         "Unexpected scoped inventory namespace: " + path)
                need({p for p in inventory if p.startswith("source/")} == expected_sources,
                     "Scoped source/control inventory differs")
                need({p for p in inventory if p.startswith("run/strict/")} == expected_strict,
                     "Scoped fresh output inventory differs")
                need(metadata["uncompressed_bytes"] == sum(row["bytes"] for row in inventory.values())
                     <= 384 * 1024**2, "Scoped uncompressed inventory total differs")
                (out / "manifest.json").write_bytes(raw)
                continue
            need(name in inventory and member.size == inventory[name]["bytes"],
                 "Unlisted scoped member or differing size")
            destination = out.joinpath(*PurePosixPath(name).parts)
            destination.parent.mkdir(parents=True, exist_ok=True)
            count, h = 0, hashlib.sha256()
            with destination.open("xb") as target:
                for block in iter(lambda: source.read(1024 * 1024), b""):
                    count += len(block)
                    h.update(block)
                    target.write(block)
            need(count == member.size and h.hexdigest() == inventory[name]["sha256"],
                 "Scoped member size/hash differs: " + name)
    need(metadata is not None and seen == set(inventory) | {"manifest.json"},
         "Complete scoped member inventory differs")
    roots = spec["implementation_roots"] + spec["audit_roots"]
    need(metadata["action"] == spec["action"] and metadata["owned_roots"] == sorted(roots)
         and metadata["audit_roots"] == spec["audit_roots"],
         "Scoped producer action or owned/audit roots differ")
    need(metadata["proof_source_reference"] == spec["proof_head"]
         and metadata["build_status"] == "strict-roots-passed-review-required"
         and metadata["strict_results_present"] is True
         and metadata["borrowed_inventory_present"] is True
         and metadata["borrowed_dependency_files_included"] is False
         and metadata["acceptance"]
             == "compiler-evidence-only-independent-axiom-and-original-contract-review-required",
         "Scoped producer status or evidence scope differs")
    return metadata, {"archive_sha256": expected_sha, "complete_inventory_members": len(seen),
                      "complete_unpacked_bytes": unpacked,
                      "all_scoped_member_bodies_rehashed": True, "outer_inner_manifests_identical": True}


def tree_inventory(tree, commit):
    need(tree.get("sha") == commit["tree"]["sha"] and tree.get("truncated") is False,
         "Source tree identity differs or recursive tree is incomplete")
    entries = {}
    for entry in tree["tree"]:
        path = entry["path"]
        safe_path(path)
        need(path not in entries, "Duplicate source-tree entry")
        entries[path] = entry
    return entries


def bind_source(spec, provider, snapshot, metadata, producer_log, out, run, job):
    source_commit = metadata["source_commit"]
    producer = metadata["producer"]
    need(SHA40.fullmatch(source_commit), "Invalid executed source commit")
    for key, value in {
        "GITHUB_REPOSITORY": spec["repository"], "GITHUB_RUN_ID": str(spec["producer_run_id"]),
        "GITHUB_RUN_ATTEMPT": str(spec["producer_attempt"]), "GITHUB_EVENT_NAME": "pull_request",
        "GITHUB_SHA": source_commit, "PR_HEAD_SHA": spec["producer_head"],
        "PR_NUMBER": str(spec["pull_request"]),
        "PR_HEAD_REF": "codex/continuation-finite-energy-20261209-4210",
    }.items():
        need(producer.get(key) == value, "Original producer identity differs: " + key)
    workflow_sha = producer.get("GITHUB_WORKFLOW_SHA", "")
    checked_base, event_base = producer.get("CHECKED_BASE_SHA", ""), producer.get("BASE_SHA", "")
    need(all(SHA40.fullmatch(value) for value in (workflow_sha, checked_base, event_base)),
         "Missing workflow or genuine checked/event base identity")
    actual_commit = provider_file(provider, "checked-commit.json")
    head_commit = provider_file(provider, "producer-head-commit.json")
    workflow_commit = provider_file(provider, "workflow-commit.json")
    proof_commit = provider_file(provider, "reviewed-proof-commit.json")
    need(actual_commit["sha"] == source_commit
         and [p["sha"] for p in actual_commit["parents"]] == [checked_base, spec["producer_head"]],
         "Executed source is not the expected ordered two-parent integration")
    need(head_commit["sha"] == spec["producer_head"]
         and head_commit["tree"]["sha"] == spec["producer_head_tree"],
         "Reviewed producer head/tree differs")
    need(proof_commit["sha"] == spec["proof_head"] and proof_commit["tree"]["sha"] == spec["proof_tree"],
         "Original reviewed proof head/tree differs")
    need(workflow_commit["sha"] == workflow_sha, "Executed workflow source commit differs")
    prs = [p for p in run["pull_requests"] if p["number"] == spec["pull_request"]]
    need(len(prs) == 1 and prs[0]["head"]["sha"] == spec["producer_head"],
         "Producer API does not bind the intended PR head")
    need(prs[0]["base"]["sha"] == event_base, "Producer event base differs from recorded provider base")
    if event_base != checked_base:
        comparison = provider_file(provider, "base-ancestry.json")
        need(comparison["base_commit"]["sha"] == event_base
             and comparison["merge_base_commit"]["sha"] == event_base
             and comparison["status"] == "ahead" and comparison["behind_by"] == 0
             and comparison["total_commits"] == len(comparison["commits"]) > 0
             and comparison["commits"][-1]["sha"] == checked_base,
             "Event base is not a verified ancestor of the actual integration base")
    logged_sources = set(re.findall(r'"source_commit":\s*"([0-9a-f]{40})"', producer_log))
    need(logged_sources == {source_commit}, "Producer planning log does not bind the exact checked source")
    source_checks = [json.loads(match) for match in
                     re.findall(r'(\{"checked_source":.*?\})', producer_log)]
    need(len(source_checks) == 1 and source_checks[0]["checked_source"] == source_commit
         and source_checks[0]["checked_base"] == checked_base
         and source_checks[0]["proof_source_reference"] == spec["proof_head"]
         and source_checks[0]["abi_key"] == spec["abi_key"],
         "Original source-check transcript differs from the genuine integration")
    identity = metadata["identity"]
    need(identity.get("schema") == SCHEMA and identity.get("platform") == "Linux"
         and identity.get("architecture") == "x86_64", "Compiler platform/schema differs")
    need(identity.get("compiler_sha256") == spec["compiler_sha256"]
         and identity.get("compiler_version") == spec["compiler_version"]
         and identity.get("lake_version") == spec["lake_version"], "Compiler/Lake identity differs")
    abi = hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32]
    need(abi == spec["abi_key"], "Original complete compiler/configuration ABI differs")
    actual_tree = tree_inventory(provider_file(provider, "checked-tree.json"), actual_commit)
    workflow_tree = tree_inventory(provider_file(provider, "workflow-tree.json"), workflow_commit)
    controls = {}
    for path, expected in spec["pinned_files_sha256"].items():
        safe_path(path)
        local = snapshot / path
        exported = out / "source" / path
        need(local.is_file() and not local.is_symlink() and sha(local) == expected
             and sha(exported) == expected and local.read_bytes() == exported.read_bytes(),
             "Independent checked-source snapshot or exported bytes differ: " + path)
        entry = actual_tree.get(path, {})
        need(entry.get("type") == "blob" and entry.get("mode") in ("100644", "100755")
             and blob_sha(exported.read_bytes()) == entry.get("sha"),
             "Exported source is not the actual checked commit's file: " + path)
        controls[path] = expected
    workflow = spec["producer_workflow"]
    workflow_entry = workflow_tree.get(workflow, {})
    need(workflow_entry.get("type") == "blob" and workflow_entry.get("mode") in ("100644", "100755")
         and workflow_entry.get("sha") == blob_sha((out / "source" / workflow).read_bytes()),
         "Executed workflow bytes differ from the independently reviewed custom workflow")
    need(identity["configuration"] == {p: controls[p] for p in CONFIGS},
         "Compiler configuration differs from the actual checked source")
    donor = verify_cache_provenance(spec, provider, metadata, producer_log, out, job)
    return {"actual_source_commit": source_commit, "actual_source_tree": actual_commit["tree"]["sha"],
            "producer_head": spec["producer_head"], "reviewed_proof_head": spec["proof_head"],
            "reviewed_proof_tree": spec["proof_tree"], "event_base": event_base,
            "actual_checked_base": checked_base, "executed_workflow_sha": workflow_sha,
            "source_and_controls_sha256": controls, "cache_provenance": donor}


def verify_cache_provenance(spec, provider, metadata, log, out, job):
    prefix = "lean-v1-" + spec["abi_key"] + "-finite-energy-4210-full-48169698680-1-"
    cache_key = metadata.get("incremental_cache_matched_key")
    by_name = {step["name"]: step for step in job["steps"]}
    donor_step = by_name.get("Restore pinned full checkpoint after an owned-cache miss")
    need(donor_step is not None, "Missing explicit donor decision step")
    donor_path = out / "transport/finite-energy-4210-donor.json"
    need(metadata.get("pinned_donor_run") == 48169698680
         and metadata.get("pinned_donor_attempt") == 1
         and metadata.get("pinned_donor_artifact") == 16223281123
         and metadata["donor_receipt_present"] == donor_path.is_file(), "Pinned donor scope differs")
    if cache_key:
        keys = re.findall(r"Cache restored from key:\s*(lean-v1-[^\s]+)", log)
        need(cache_key.startswith(prefix) and cache_key in keys
             and all(key.startswith("lean-v1-" + spec["abi_key"] + "-") for key in keys)
             and donor_step["conclusion"] == "skipped" and not donor_path.exists(),
             "Compatible task-owned cache restoration is not demonstrated")
        return {"mode": "task-owned-compatible-actions-cache", "restored_key": cache_key,
                "cache_use_confers_owned_proof_acceptance": False}
    need(donor_step["conclusion"] == "success" and donor_path.is_file(),
         "Missing successful authenticated original donor restoration")
    receipt = json_file(donor_path)
    donor_run = provider_file(provider, "donor-run.json")
    donor_artifact = provider_file(provider, "donor-artifact.json")
    donor_sha = "8dff0128950400292d98f16e584be93e058ac31e"
    expected_run = {"id": 48169698680, "run_attempt": 1, "event": "push", "status": "completed",
                    "conclusion": "success", "head_sha": donor_sha, "head_branch": "main",
                    "path": ".github/workflows/lean-ci.yml"}
    expected_artifact = {"id": 16223281123, "name": "lean-checkpoint-1", "expired": False,
                         "size_in_bytes": 3599096777,
                         "digest": "sha256:c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"}
    expected_producer = {"GITHUB_REPOSITORY": spec["repository"], "GITHUB_RUN_ID": "48169698680",
                         "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
                         "GITHUB_SHA": donor_sha, "GITHUB_WORKFLOW_SHA": donor_sha}
    need(all(donor_run.get(key) == value for key, value in expected_run.items())
         and all(donor_artifact.get(key) == value for key, value in expected_artifact.items())
         and all(donor_run[key]["full_name"] == spec["repository"] for key in ("repository", "head_repository"))
         and donor_artifact["workflow_run"]["id"] == 48169698680
         and donor_artifact["workflow_run"]["head_sha"] == donor_sha,
         "Independently supplied original donor provider records differ")
    need(receipt["schema"] == "finite-energy-4210-donor-receipt/v1"
         and receipt["run"] == expected_run and receipt["artifact"] == expected_artifact
         and receipt["source_commit"] == donor_sha and receipt["producer"] == expected_producer
         and receipt["identity"] == metadata["identity"] and receipt["abi_key"] == spec["abi_key"]
         and SHA256.fullmatch(receipt["checkpoint_sha256"])
         and receipt["donor_state"] == ".lean-ci/donor-48169698680"
         and receipt["cache"] == ".lean-ci/cache"
         and receipt["acceptance"] == "dependency-cache-only-fresh-owned-root-checks-required",
         "Authenticated original donor receipt differs")
    need("Authenticated donor restored as cache only; all seven owned roots still require fresh checks." in log
         and re.search(r"Restored [0-9]+ cache/progress files; proof acceptance remains separate.", log),
         "Original donor/common restore transcript is absent")
    return {"mode": "pinned-original-common-checkpoint", "run": expected_run,
            "artifact": expected_artifact, "checkpoint_sha256": receipt["checkpoint_sha256"],
            "common_restorer_unchanged": True, "donor_receipts_isolated_from_current_run": True,
            "independent_full_donor_redownload": False, "cache_use_confers_owned_proof_acceptance": False}

def inspect_audit(log, spec):
    kinds = ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")
    rows = {kind: [] for kind in kinds}
    for line in log.splitlines():
        for kind in kinds:
            marker = "CONTINUATION_FINITE_ENERGY_" + kind + " "
            if marker in line:
                rows[kind].append(json.loads(line.split(marker, 1)[1]))
    owners = spec["implementation_roots"]
    public = spec["required_public_heads"]
    need(len(rows["TOTAL"]) == 1, "Expected exactly one exhaustive audit total")
    need(len(rows["ORIGIN"]) == len(owners)
         and {r["module"] for r in rows["ORIGIN"]} == set(owners), "Actual-origin inventory differs")
    need(len(rows["PUBLIC"]) == len(public)
         and {r["name"] for r in rows["PUBLIC"]} == set(public), "Public-head inventory differs")
    definitions = {n for n, r in public.items() if r["kind"] == "definition"}
    need(len(rows["CONTRACT"]) == len(definitions)
         and {r["name"] for r in rows["CONTRACT"]} == definitions, "Contract-body inventory differs")
    for row in rows["PUBLIC"]:
        need(row["module"] == public[row["name"]]["module"]
             and row["kind"] == public[row["name"]]["kind"], "Public kind/actual owner differs")
        need(isinstance(row.get("type"), str) and row["type"] and "⋯" not in row["type"],
             "Missing or truncated complete public type")
    for row in rows["CONTRACT"]:
        need(row["module"] == public[row["name"]]["module"]
             and isinstance(row.get("body"), str) and row["body"] and "⋯" not in row["body"],
             "Wrong owner, missing or truncated contract body")
    names = [r["name"] for r in rows["AXIOMS"]]
    need(len(names) == len(set(names)), "Duplicate actual-origin audit declaration")
    actual_by_name = {r["name"]: r for r in rows["AXIOMS"]}
    for row in rows["AXIOMS"]:
        need(row["module"] in owners and set(row["axioms"]) <= STD3,
             "Unknown actual owner or forbidden recursive axiom")
    for row in rows["PUBLIC"]:
        actual = actual_by_name.get(row["name"])
        need(actual is not None and actual["type_fingerprint"] == row["type_fingerprint"]
             and actual["kind"] == row["kind"] and actual["module"] == row["module"]
             and actual["exported"] is True and actual["private"] is False,
             "Public type/origin differs from its exhaustive actual-origin audit row")
    for origin in rows["ORIGIN"]:
        observed = [r for r in rows["AXIOMS"] if r["module"] == origin["module"]]
        need(origin["declarations"] == len(observed)
             and origin["private"] == sum(r["private"] for r in observed)
             and origin["exported"] == sum(r["exported"] for r in observed),
             "Actual-origin declaration/private/exported counts differ")
        required = [r for r in public.values() if r["module"] == origin["module"]]
        need(origin["required_public"] == len(required)
             and origin["required_theorems"] == sum(r["kind"] == "theorem" for r in required)
             and origin["required_definitions"] == sum(r["kind"] == "definition" for r in required)
             and origin["required_inductives"] == 0,
             "Actual-origin required-public kind counts differ")
        need(set(origin["distinct_axioms"]) == set().union(*(set(r["axioms"]) for r in observed)),
             "Actual-origin recursive axiom union differs")
    total = rows["TOTAL"][0]
    need(total["modules"] == len(owners) and total["declarations"] == len(names)
         and total["required_public"] == len(public)
         and total["private"] == sum(r["private"] for r in rows["AXIOMS"])
         and total["exported"] == sum(r["exported"] for r in rows["AXIOMS"])
         and total["required_theorems"] == sum(r["kind"] == "theorem" for r in public.values())
         and total["required_definitions"] == len(definitions)
         and total["required_inductives"] == 0, "Exhaustive audit totals differ")
    need(set(total["distinct_axioms"]) == set().union(*(set(r["axioms"]) for r in rows["AXIOMS"])),
         "Complete observed recursive axiom union differs")
    need(set(total["allowed_axioms"]) == STD3 and set(total["distinct_axioms"]) <= STD3,
         "Recursive axiom policy differs")
    need({r["name"] for r in rows["AXIOMS"] if r["required_public"]} == set(public),
         "Actual-origin scan did not cover all required public heads")
    return rows


def review_run(spec, metadata, out):
    run = out / "run"
    need(run.is_dir(), "Missing the original current common-checker run")
    plan = json_file(run / "plan.json")
    summary = json_file(run / "summary.json")
    strict = json_file(run / "strict-results.json")
    inherited = json_file(run / "strict-inherited.json")
    roots = spec["implementation_roots"] + spec["audit_roots"]
    need(len(roots) == len(set(roots)), "Expected root inventory contains duplicates")
    need(plan["schema"] == SCHEMA and plan["action"] == spec["action"], "Plan schema/action differs")
    need(plan["source_commit"] == metadata["source_commit"], "Plan executed source differs")
    checked_base = metadata["producer"]["CHECKED_BASE_SHA"]
    need(plan["base"] == checked_base and plan["comparison_base"] == checked_base,
         "Original scoped plan uses a different actual integration base")
    need(set(plan["roots"]) == set(roots) and len(plan["roots"]) == len(roots)
         and plan["audits"] == spec["audit_roots"] and not plan["whole_project"],
         "Fresh implementation/audit scope differs")
    need(plan["source_sha256"] == spec["source_sha256"], "Fresh owned-source hashes differ")
    need(summary["plan"] == plan and summary["identity"] == metadata["identity"],
         "Original run summary identity differs")
    need(summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0,
         "Original scoped fresh checker did not pass")
    need(inherited["inputs_stable"] is True and set(inherited["owned_roots"]) == set(roots),
         "Original inherited namespace was unstable or its ownership differs")
    need(strict["audits"] == spec["audit_roots"], "Fresh audit inventory differs")
    records = strict["records"]
    need(len(records) == len(roots) and {r["module"] for r in records} == set(roots),
         "Fresh result inventory differs")
    by_module = {row["module"]: row for row in records}
    order = {row["module"]: i for i, row in enumerate(records)}
    physical_hashes = {row["sha256"] for row in metadata["files"].values()}
    raw_present = set()
    raw_not_top_level = {}
    for path, row in inherited["borrowed"].items():
        for module in roots:
            need("/" + module.replace(".", "/") + "." not in path,
                 "An owned output was inherited")
        if row["sha256"] in physical_hashes:
            raw_present.add(row["sha256"])
        else:
            raw_not_top_level[path] = row["sha256"]
    for row in records:
        module = row["module"]
        need(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True,
             "Fresh owned root failed or inputs changed: " + module)
        need(row["source_sha256"] == spec["source_sha256"][module]
             and row["compiler_sha256"] == spec["compiler_sha256"], "Fresh source/compiler differs")
        command = row["compiler_command"]
        need(len(command) == 9 and command[1:4] == ["-DwarningAsError=true", "-j1", "-M10000"]
             and command[4] == "-o" and command[6] == "-i", "Original strict command differs")
        need(row["command"][1:] == command[1:], "Recorded gate invocation differs from compiler arguments")
        stem = "strict/" + module.replace(".", "/")
        need(command[5].endswith("/" + stem + ".olean")
             and command[7].endswith("/" + stem + ".ilean")
             and command[8].endswith("/" + module.replace(".", "/") + ".lean"),
             "Fresh source/output destinations differ")
        log = run / "logs" / (module + ".log")
        need(sha(log) == row["log_sha256"], "Fresh owned transcript digest differs")
        need(set(row["outputs_sha256"]) == {stem + suffix for suffix in SIX},
             "Expected exactly six fresh owned output facets")
        for path, value in row["outputs_sha256"].items():
            need(sha(run / path) == value, "Fresh owned artifact body differs")
        for path, value in row["imports_sha256"].items():
            if value in physical_hashes:
                raw_present.add(value)
            else:
                raw_not_top_level[path] = value
            for owned in roots:
                owned_stem = owned.replace(".", "/")
                if any(path.endswith("/" + owned_stem + suffix) for suffix in SIX):
                    suffix = path.split("/" + owned_stem, 1)[1]
                    need("/strict/" + owned_stem + suffix in path and order[owned] < order[module],
                         "Owned import was not the earlier fresh owner")
                    need(value == by_module[owned]["outputs_sha256"]["strict/" + owned_stem + suffix],
                         "Owned import differs from the earlier fresh output")
    audits = {}
    for module in spec["audit_roots"]:
        audits[module] = inspect_audit((run / "logs" / (module + ".log")).read_text(), spec)
    put_json(out / "parsed-audit.json", audits)
    put_json(out / "optional-raw-input-coverage.json", {
        "scope": "Informational only; ordinary Lake compressed facets are not unpacked or duplicated",
        "directly_present_digest_count": len(raw_present),
        "not_top_level_raw_body_count": len(raw_not_top_level),
        "not_top_level_raw_bodies": raw_not_top_level,
        "acceptance_gate": False,
    })
    return {"original_common_checker_fresh_roots_passed": roots,
            "stable_inherited_namespace_recorded": True,
            "full_owned_facets_and_logs_rehashed": True,
            "complete_actual_origin_and_public_type_audit_reviewed": True,
            "trusted_standard_lake_provenance": "Separately bound compatible donor or task cache plus unchanged common checker",
            "actual_origin_totals": {module: rows["TOTAL"][0] for module, rows in audits.items()},
            "raw_inherited_body_completeness": "Reported separately; not required for ordinary trusted-cache reuse",
            "original_contract_and_type_semantics": "Separate independent mathematical review remains required"}



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    parser.add_argument("--snapshot", type=Path, required=True)
    parser.add_argument("--zip", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    need(not args.work.exists() and not args.output.exists(), "Use new task-owned work/output directories")
    args.work.mkdir(parents=True)
    args.output.mkdir(parents=True)
    spec = json_file(args.spec)
    need(spec["repository"] == "gexahedron/unit-vector-flows-lean"
         and spec["pull_request"] == 148, "Unexpected repository or contribution PR")
    need(all(SHA40.fullmatch(spec[key]) for key in
             ("proof_head", "proof_tree", "producer_head", "producer_head_tree")),
         "Invalid reviewed proof/producer identity")
    need(isinstance(spec["producer_run_id"], int) and spec["producer_run_id"] > 0
         and isinstance(spec["producer_attempt"], int) and spec["producer_attempt"] > 0,
         "Invalid pinned producer run/attempt")
    for module, value in spec["source_sha256"].items():
        need(spec["pinned_files_sha256"].get(module.replace(".", "/") + ".lean") == value,
             "Specification owned-source pin inventories differ")
    shutil.copyfile(args.spec, args.output / "receiver-spec.json")
    input_records = {}
    provider_names = (
        "run.json", "jobs.json", "artifacts.json", "producer-job.log",
        "checked-commit.json", "producer-head-commit.json", "workflow-commit.json",
        "reviewed-proof-commit.json", "checked-tree.json", "workflow-tree.json",
        "base-ancestry.json", "donor-run.json", "donor-artifact.json")
    try:
        for name in provider_names:
            path = args.provider / name
            if path.exists():
                need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 128 * 1024**2,
                     "Unsafe or oversized supplied provider record")
                destination = args.output / "provider" / name
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, destination)
                input_records[name] = {"sha256": sha(path), "bytes": path.stat().st_size}
        run, job, artifact, log, archive, expected_sha, manifest_raw = inspect_provider(
            spec, args.provider, args.zip, args.work)
        metadata, archive_review = verify_scoped_archive(
            archive, expected_sha, manifest_raw, spec, args.output)
        source_review = bind_source(
            spec, args.provider, args.snapshot, metadata, log.read_text(), args.output, run, job)
        run_review = review_run(spec, metadata, args.output)
        report = {
            "result": "original-scoped-common-checker-evidence-reviewed",
            "proof_acceptance": "Separate original-contract/type review required; no blueprint action changed",
            "producer_run_id": run["id"], "producer_attempt": run["run_attempt"],
            "producer_job_id": job["id"], "producer_artifact_id": artifact["id"],
            "provider_zip_digest": artifact["digest"], "provider_zip_bytes": artifact["size_in_bytes"],
            "provider_input_trust": "Supplied authenticated connector records; local JSON has no independent signature",
            "archive": archive_review, "source": source_review, "fresh_and_audit": run_review,
        }
        code = 0
    except Exception as error:
        report = {"result": "rejected-or-incomplete", "error": str(error), "proof_acceptance": "none"}
        code = 1
    put_json(args.output / "independent-review.json", report)
    files = {p.relative_to(args.output).as_posix(): sha(p)
             for p in sorted(args.output.rglob("*")) if p.is_file()}
    put_json(args.output / "packet-inventory.json", {
        "schema": "jain-continuation-finite-energy-local-receiver-packet-v1",
        "files_sha256": files, "provider_inputs": input_records,
        "receiver_source_sha256": sha(Path(__file__)),
        "token_free": True, "no_network_requests": True, "no_artifact_code_execution": True,
        "no_proof_compilation": True, "no_cache_restoration": True, "no_repository_mutations": True,
    })
    print(json.dumps(report, indent=2))
    raise SystemExit(code)


if __name__ == "__main__":
    main()
