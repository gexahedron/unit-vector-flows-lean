#!/usr/bin/env python3
"""Read-only receiver for the original common Lean CI checkpoint.

No checkpoint code is executed, no compiler is invoked, no cache is restored,
and no repository ref is written. Ordinary compatible Lake provenance is
reviewed separately from optional raw inherited-artifact coverage.
"""
import argparse
import base64
import hashlib
import json
import os
import re
import shutil
import stat
import tarfile
import urllib.error
import urllib.parse
import urllib.request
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


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Github:
    def __init__(self, repository, out):
        need(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository),
             "Invalid repository")
        self.base = "https://api.github.com/repos/" + repository
        self.out = out
        self.number = 0
        self.token = os.environ.get("GITHUB_TOKEN")
        need(self.token, "Read-only GITHUB_TOKEN is required")
        self.opener = urllib.request.build_opener(NoRedirect)

    def request(self, suffix):
        need(suffix.startswith("/") and "\n" not in suffix and "\r" not in suffix,
             "Invalid API suffix")
        return urllib.request.Request(self.base + suffix, headers={
            "Accept": "application/vnd.github+json",
            "Authorization": "Bearer " + self.token,
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "jain-finite-energy-independent-receiver-4210",
        })

    def api(self, suffix, label):
        with self.opener.open(self.request(suffix), timeout=120) as response:
            raw = response.read(32 * 1024**2 + 1)
        need(len(raw) <= 32 * 1024**2, "Oversized API response")
        data = json.loads(raw)
        self.number += 1
        put_json(self.out / "provider" / ("%03d-%s.json" % (self.number, label)), data)
        return data

    def download(self, suffix, destination, maximum):
        """Send the token only to api.github.com, never to a redirect host."""
        try:
            response = self.opener.open(self.request(suffix), timeout=120)
        except urllib.error.HTTPError as error:
            need(error.code in (301, 302, 303, 307, 308), "API download did not redirect")
            target = error.headers.get("Location", "")
            parsed = urllib.parse.urlsplit(target)
            need(parsed.scheme == "https" and parsed.hostname,
                 "Download redirect is not HTTPS")
            # This request has no token/header from the API request.
            response = urllib.request.urlopen(urllib.request.Request(target, headers={
                "User-Agent": "jain-finite-energy-independent-receiver-4210"
            }), timeout=120)
        count = 0
        with response, destination.open("xb") as target:
            for block in iter(lambda: response.read(1024 * 1024), b""):
                count += len(block)
                need(count <= maximum, "Download exceeds its bound")
                target.write(block)
        return count

    def file(self, ref, path, label):
        need(SHA40.fullmatch(ref), "Invalid immutable source SHA")
        safe_path(path)
        data = self.api("/contents/" + urllib.parse.quote(path, safe="/")
                        + "?ref=" + ref, label)
        need(data.get("type") == "file" and data.get("encoding") == "base64",
             "Expected a normal GitHub source file")
        return base64.b64decode("".join(data["content"].split()), validate=True)


def inspect_provider(client, spec, work):
    run_id = spec["producer_run_id"]
    attempt = spec["producer_attempt"]
    need(isinstance(run_id, int) and run_id > 0 and isinstance(attempt, int) and attempt > 0,
         "Invalid expected producer run/attempt")
    run = client.api("/actions/runs/%d/attempts/%d" % (run_id, attempt), "producer-run")
    need(run["id"] == run_id and run["run_attempt"] == attempt, "Wrong producer attempt")
    need(run["status"] == "completed" and run["conclusion"] == "success",
         "Producer run has not completed successfully")
    need(run["head_sha"] == spec["proof_head"] and run["event"] == "pull_request",
         "Producer head/event differs from the reviewed proof")
    need(run["path"] == ".github/workflows/lean-ci.yml", "Unexpected producer workflow")
    need(run["head_repository"]["full_name"] == spec["repository"], "Foreign producer source")
    jobs = client.api("/actions/runs/%d/attempts/%d/jobs?per_page=100" % (run_id, attempt),
                      "producer-jobs")
    need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Unexpected producer job inventory")
    job = jobs["jobs"][0]
    need(job["name"] == "lean" and job["status"] == "completed"
         and job["conclusion"] == "success", "Producer Lean job did not succeed")
    required_steps = {
        "Install the pinned Lean toolchain", "Test build infrastructure",
        "Compute compatible cache key", "Plan this contribution",
        "Restore compatible incremental artifacts",
        "Restore locked package sources and official mathlib cache",
        "Incremental build and scoped fresh checks",
        "Package a portable checkpoint and complete logs", "Upload checkpoint"
    }
    by_name = {step["name"]: step for step in job["steps"]}
    need(all(name in by_name and by_name[name]["conclusion"] == "success"
             for name in required_steps), "A required producer step did not succeed")
    log = work / "producer-job.log"
    client.download("/actions/jobs/%d/logs" % job["id"], log, 128 * 1024**2)
    artifacts = client.api("/actions/runs/%d/artifacts?per_page=100" % run_id, "producer-artifacts")
    need(artifacts["total_count"] <= 100, "Artifact pagination requires explicit review")
    selected = [a for a in artifacts["artifacts"] if a["name"] == "lean-checkpoint-" + str(attempt)]
    need(len(selected) == 1 and not selected[0]["expired"], "Missing/ambiguous/expired checkpoint")
    artifact = selected[0]
    need(artifact.get("workflow_run", {}).get("id") == run_id, "Artifact run identity differs")
    declared = artifact.get("digest", "")
    need(declared.startswith("sha256:") and SHA256.fullmatch(declared[7:]),
         "Provider does not supply an authenticated ZIP digest")
    zip_path = work / "checkpoint.zip"
    count = client.download("/actions/artifacts/%d/zip" % artifact["id"], zip_path, 4 * 1024**3)
    need(count == artifact["size_in_bytes"], "Artifact ZIP size differs")
    need(sha(zip_path) == declared[7:], "Artifact ZIP digest differs from provider API")
    with zipfile.ZipFile(zip_path) as archive:
        members = archive.infolist()
        need(len(members) == 2 and {m.filename for m in members}
             == {"checkpoint.tar.gz", "checkpoint.sha256"}, "Unexpected checkpoint ZIP inventory")
        for member in members:
            mode = member.external_attr >> 16
            need(not member.is_dir() and not stat.S_ISLNK(mode), "ZIP contains a directory or link")
            need(member.file_size <= 4 * 1024**3, "Oversized ZIP member")
            with archive.open(member) as source, (work / member.filename).open("xb") as target:
                shutil.copyfileobj(source, target, 1024 * 1024)
    checksum = (work / "checkpoint.sha256").read_text().split()
    need(len(checksum) == 2 and SHA256.fullmatch(checksum[0])
         and checksum[1].lstrip("*") == "checkpoint.tar.gz", "Invalid checkpoint checksum file")
    return run, job, artifact, log, work / "checkpoint.tar.gz", checksum[0]


def verify_checkpoint(archive, expected_sha, spec, out):
    need(sha(archive) == expected_sha, "Original checkpoint archive SHA256 differs")
    seen = set()
    metadata = None
    unpacked = 0
    retained = 0
    with tarfile.open(archive, "r|gz") as tar:
        for member in tar:
            name = member.name
            safe_path(name)
            need(member.isfile() and name not in seen, "Non-regular or duplicate tar member")
            seen.add(name)
            unpacked += member.size
            need(unpacked <= 64 * 1024**3, "Checkpoint exceeds the common 64 GiB limit")
            source = tar.extractfile(member)
            need(source is not None, "Missing tar member body")
            if metadata is None:
                need(name == "checkpoint.json" and member.size <= 64 * 1024**2,
                     "Expected bounded first checkpoint metadata")
                raw = source.read()
                metadata = json.loads(raw)
                need(metadata.get("schema") == SCHEMA, "Checkpoint schema differs")
                inventory = metadata.get("files_sha256")
                need(isinstance(inventory, dict) and "checkpoint.json" not in inventory,
                     "Invalid complete checkpoint inventory")
                for path, value in inventory.items():
                    safe_path(path)
                    need(isinstance(value, str) and SHA256.fullmatch(value), "Invalid inventory digest")
                    need(path.startswith("cache/" + spec["abi_key"] + "/") or
                         re.match(r"runs/[0-9]+/", path), "Unexpected inventory namespace")
                (out / "checkpoint.json").write_bytes(raw)
                continue
            need(name in inventory, "Unlisted checkpoint member")
            keep = name.startswith("runs/")
            target = None
            if keep:
                retained += member.size
                need(retained <= 384 * 1024**2, "Raw run evidence exceeds the bounded packet size")
                destination = out.joinpath(*PurePosixPath(name).parts)
                destination.parent.mkdir(parents=True, exist_ok=True)
                target = destination.open("xb")
            h = hashlib.sha256()
            count = 0
            try:
                for block in iter(lambda: source.read(1024 * 1024), b""):
                    count += len(block)
                    h.update(block)
                    if target is not None:
                        target.write(block)
            finally:
                if target is not None:
                    target.close()
            need(count == member.size and h.hexdigest() == inventory[name],
                 "Checkpoint member size/hash differs: " + name)
    need(metadata is not None and seen == set(inventory) | {"checkpoint.json"},
         "Complete checkpoint member inventory differs")
    return metadata, {"archive_sha256": expected_sha, "complete_inventory_members": len(seen),
                      "complete_unpacked_bytes": unpacked, "retained_raw_run_bytes": retained}


def bind_source(client, spec, metadata, producer_log, out, run):
    source_commit = metadata["source_commit"]
    producer = metadata["producer"]
    need(SHA40.fullmatch(source_commit), "Invalid executed source commit")
    for key, value in {
        "GITHUB_REPOSITORY": spec["repository"],
        "GITHUB_RUN_ID": str(spec["producer_run_id"]),
        "GITHUB_RUN_ATTEMPT": str(spec["producer_attempt"]),
        "GITHUB_EVENT_NAME": "pull_request",
        "GITHUB_SHA": source_commit,
    }.items():
        need(producer.get(key) == value, "Original producer identity differs: " + key)
    workflow_sha = producer.get("GITHUB_WORKFLOW_SHA", "")
    need(SHA40.fullmatch(workflow_sha), "Missing executed workflow source SHA")
    proof_commit = client.api("/git/commits/" + spec["proof_head"], "reviewed-proof-commit")
    need(proof_commit["tree"]["sha"] == spec["proof_tree"], "Reviewed proof tree differs")
    actual_commit = client.api("/git/commits/" + source_commit, "executed-source-commit")
    pull_requests = [p for p in run["pull_requests"] if p["number"] == spec["pull_request"]]
    need(len(pull_requests) == 1, "Producer API does not bind the intended pull request")
    published_base = pull_requests[0]["base"]["sha"]
    need(len(actual_commit["parents"]) == 2
         and {spec["proof_head"], published_base} == {p["sha"] for p in actual_commit["parents"]},
         "Executed source parents differ from the reviewed proof and published producer base")
    logged_sources = set(re.findall(r'"source_commit":\s*"([0-9a-f]{40})"', producer_log))
    need(logged_sources == {source_commit}, "Producer planning log does not bind the exact source")
    identity = metadata["identity"]
    need(identity.get("schema") == SCHEMA and identity.get("platform") == "Linux"
         and identity.get("architecture") == "x86_64", "Compiler platform/schema differs")
    need(identity.get("compiler_sha256") == spec["compiler_sha256"],
         "Original compiler executable digest differs")
    need(identity.get("compiler_version") == spec["compiler_version"]
         and identity.get("lake_version") == spec["lake_version"], "Compiler/Lake version differs")
    abi = hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32]
    need(abi == spec["abi_key"], "Original complete compiler/configuration ABI differs")
    source_hashes = {}
    controls = {}
    for module, expected_sha in spec["source_sha256"].items():
        path = module.replace(".", "/") + ".lean"
        raw = client.file(source_commit, path, "executed-source-" + module.rsplit(".", 1)[-1])
        need(hashlib.sha256(raw).hexdigest() == expected_sha, "Executed owned source differs: " + module)
        destination = out / "source" / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        source_hashes[module] = expected_sha
    for path in CONTROLS:
        original = client.file(spec["proof_head"], path, "reviewed-control-" + Path(path).name)
        actual = client.file(source_commit, path, "executed-control-" + Path(path).name)
        need(actual == original, "Executed common control/configuration changed: " + path)
        value = hashlib.sha256(actual).hexdigest()
        controls[path] = value
        destination = out / "source" / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(actual)
    need(identity["configuration"] == {p: controls[p] for p in CONFIGS},
         "Checkpoint configuration differs from its actual source")
    workflow = client.file(workflow_sha, ".github/workflows/lean-ci.yml", "executed-workflow")
    need(hashlib.sha256(workflow).hexdigest() == controls[".github/workflows/lean-ci.yml"],
         "Executed workflow bytes differ from the unchanged common workflow")
    cache_keys = re.findall(r"Cache restored from key:\s*(lean-v1-[^\s]+)", producer_log)
    need(cache_keys and all(k.startswith("lean-v1-" + spec["abi_key"] + "-") for k in cache_keys),
         "Original job log does not demonstrate compatible standard cache restoration")
    return {"actual_source_commit": source_commit, "reviewed_proof_head": spec["proof_head"],
            "reviewed_proof_tree": spec["proof_tree"], "producer_published_base": published_base,
            "executed_workflow_sha": workflow_sha,
            "owned_source_sha256": source_hashes, "controls_sha256": controls,
            "compatible_restored_cache_keys": cache_keys}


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
    runs = [p for p in (out / "runs").iterdir() if p.is_dir()]
    need(len(runs) == 1, "Expected exactly one current common-checker run")
    run = runs[0]
    plan = json_file(run / "plan.json")
    summary = json_file(run / "summary.json")
    strict = json_file(run / "strict-results.json")
    inherited = json_file(run / "strict-inherited.json")
    roots = spec["implementation_roots"] + spec["audit_roots"]
    need(len(roots) == len(set(roots)), "Expected root inventory contains duplicates")
    need(plan["schema"] == SCHEMA and plan["action"] == spec["action"], "Plan schema/action differs")
    need(plan["source_commit"] == metadata["source_commit"], "Plan executed source differs")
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
    physical_hashes = set(metadata["files_sha256"].values())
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
            "trusted_standard_lake_provenance": "Compatible original cache restore plus unchanged common checker",
            "raw_inherited_body_completeness": "Reported separately; not required for ordinary trusted-cache reuse",
            "original_contract_and_type_semantics": "Separate independent mathematical review remains required"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    need(not args.work.exists() and not args.output.exists(), "Use new task-owned work/output directories")
    args.work.mkdir(parents=True)
    args.output.mkdir(parents=True)
    spec = json_file(args.spec)
    need(spec["repository"] == "gexahedron/unit-vector-flows-lean", "Unexpected repository")
    need(SHA40.fullmatch(spec["proof_head"]) and SHA40.fullmatch(spec["proof_tree"]),
         "Invalid reviewed proof identity")
    shutil.copyfile(args.spec, args.output / "receiver-spec.json")
    client = Github(spec["repository"], args.output)
    try:
        run, job, artifact, log, archive, expected_sha = inspect_provider(client, spec, args.work)
        metadata, archive_review = verify_checkpoint(archive, expected_sha, spec, args.output)
        source_review = bind_source(client, spec, metadata, log.read_text(), args.output, run)
        run_review = review_run(spec, metadata, args.output)
        shutil.copyfile(log, args.output / "producer-job.log")
        report = {"result": "original-common-checker-evidence-reviewed",
                  "proof_acceptance": "Requires the separate original-contract/type review; no blueprint action changed",
                  "producer_run_id": run["id"], "producer_attempt": run["run_attempt"],
                  "producer_job_id": job["id"], "producer_artifact_id": artifact["id"],
                  "provider_zip_digest": artifact["digest"],
                  "archive": archive_review, "source": source_review, "fresh_and_audit": run_review}
        code = 0
    except Exception as error:
        report = {"result": "rejected-or-incomplete", "error": str(error),
                  "proof_acceptance": "none"}
        code = 1
    put_json(args.output / "independent-review.json", report)
    files = {p.relative_to(args.output).as_posix(): sha(p)
             for p in sorted(args.output.rglob("*")) if p.is_file()}
    put_json(args.output / "packet-inventory.json", {
        "schema": "jain-continuation-finite-energy-receiver-packet-v1",
        "files_sha256": files,
        "receiver_source_sha256": sha(Path(__file__)),
        "receiver_commit": os.environ.get("GITHUB_SHA"),
        "receiver_workflow_sha": os.environ.get("GITHUB_WORKFLOW_SHA"),
        "receiver_run_id": os.environ.get("GITHUB_RUN_ID"),
        "receiver_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "no_checkpoint_code_execution": True, "no_proof_compilation": True,
        "no_cache_restoration": True, "no_repository_mutations": True,
    })
    print(json.dumps(report, indent=2))
    raise SystemExit(code)


if __name__ == "__main__":
    main()
