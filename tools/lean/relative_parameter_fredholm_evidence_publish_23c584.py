#!/usr/bin/env python3
"""Publish an already-reviewed, complete Fredholm receiver artifact unchanged.

Disabled until an exact independently reviewed request is supplied. This is a
transport controller: no Lean execution, cache restore, blueprint change, force
push, main update, merge, or new acceptance assertion.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tempfile
import zipfile

sys.dont_write_bytecode = True
REPO = "gexahedron/unit-vector-flows-lean"
REPO_ID = 1477884363
ACTION = "continuation-analysis--parameter-fredholm"
SCRIPT = "tools/lean/relative_parameter_fredholm_evidence_publish_23c584.py"
RECEIVER = "tools/lean/relative_parameter_fredholm_evidence_23c584.py"
RECEIVER_BLOB = "9c8d18a902529dd76579c114a10806f0cb61a007"
RECEIVER_SHA = "a1e4d306a93e9b3e336d6f2e12146a4480ddd22864203a5392a1828dd81a01b3"
INVENTORY_SHA = "075cb4a38ae9b0ec838a2c014970ac158b5d75b1db7307aec05dc047c962d7e7"
WORKFLOW = ".github/workflows/relative-parameter-fredholm-evidence-publish-23c584.yml"
CONTROL_BRANCH = "codex/23c584-fredholm-evidence-publication-control"
DOCS = "docs/validation/relative-continuation-fredholm-23c584/"
SCHEMA = "relative-parameter-fredholm-evidence-publication-23c584/v1"
REVIEW_SCHEMA = "relative-parameter-fredholm-independent-evidence-acceptance-23c584/v1"
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
MAX_CONTROL = 4 * 1024**2
CHUNK = 1024**2
COUNTS = {"fresh_roots_verified": 43, "audits_verified": 6, "origin_checks": 38,
          "distinct_origins": 37, "required_checks_verified": 69, "distinct_heads_verified": 66}


class PublicationError(Exception):
    pass


def need(test, message):
    if not test:
        raise PublicationError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def decode(raw):
    try:
        return json.loads(raw, object_pairs_hook=no_duplicates)
    except (UnicodeError, ValueError) as error:
        raise PublicationError("Invalid complete JSON") from error


def bounded(path, limit):
    with Path(path).open("rb") as stream:
        raw = stream.read(limit + 1)
    need(len(raw) <= limit, "Required file exceeds reviewed bound")
    return raw


def relative(name):
    need(isinstance(name, str) and name and "\\" not in name
         and not any(ord(c) < 32 or ord(c) == 127 for c in name), "Unsafe path spelling")
    path = PurePosixPath(name)
    need(not path.is_absolute() and path.as_posix() == name
         and all(p not in ("", ".", "..", ".git") for p in name.split("/")),
         "Unsafe or noncanonical relative path")
    return path


def hex_value(value, pattern, message):
    need(isinstance(value, str) and pattern.fullmatch(value), message)


def validate_request(request):
    need(request.get("enabled") is True, "Execution disabled: no accepted receiver artifact is bound")
    need(request.get("schema") == SCHEMA and request.get("action") == ACTION
         and request.get("repository") == {"full_name": REPO, "id": REPO_ID},
         "Wrong publication request schema or repository")
    need(request.get("transport_only") is True and request.get("blueprint_status_change") is False,
         "Request extends beyond evidence transport")
    p = request["receiver_provider"]
    for field in ("run_id", "run_attempt", "job_id", "workflow_id", "artifact_id", "artifact_bytes"):
        need(type(p.get(field)) is int and p[field] > 0, "Missing exact receiver provider field: " + field)
    for field in ("workflow_commit", "workflow_git_blob"):
        hex_value(p.get(field), HEX40, "Missing exact receiver workflow binding")
    hex_value(p.get("artifact_sha256"), HEX64, "Missing exact receiver ZIP digest")
    need(p["event"] in ("push", "workflow_dispatch")
         and isinstance(p["branch"], str) and re.fullmatch(r"codex/23c584-[a-z0-9-]+", p["branch"])
         and p["workflow_path"].startswith(".github/workflows/") and p["workflow_path"].endswith(".yml"),
         "Unexpected receiver workflow location")
    relative(p["workflow_path"])
    need(isinstance(p["job_name"], str) and p["job_name"]
         and isinstance(p["required_successful_steps"], list)
         and len(p["required_successful_steps"]) >= 2
         and len(set(p["required_successful_steps"])) == len(p["required_successful_steps"])
         and all(isinstance(s, str) and s for s in p["required_successful_steps"]),
         "Missing receiver verification/upload step binding")
    need(p["artifact_name"] == "relative-parameter-fredholm-evidence-23c584-" + str(p["run_attempt"]),
         "Receiver artifact does not name its exact attempt")
    receiver = request["reviewed_receiver"]
    hex_value(receiver["commit"], HEX40, "Missing reviewed receiver commit")
    need(receiver["path"] == RECEIVER and receiver["git_blob"] == RECEIVER_BLOB
         and receiver["sha256"] == RECEIVER_SHA, "Unreviewed receiver implementation")
    approved = request["accepted_evidence"]
    for field in ("proof_source", "compiled_checkout"):
        hex_value(approved[field], HEX40, "Missing accepted proof/checkout")
    for field in ("verification_sha256", "evidence_files_sha256", "verification_request_sha256"):
        hex_value(approved[field], HEX64, "Missing accepted evidence file digest")
    need(approved["expected_counts"] == COUNTS, "Acceptance counts changed")
    for field in ("run_id", "run_attempt", "job_id", "artifact_id"):
        need(type(approved["proof_provider"].get(field)) is int
             and approved["proof_provider"][field] > 0, "Missing proof provider binding")
    hex_value(approved["proof_provider"]["artifact_sha256"], HEX64, "Missing proof artifact digest")
    approval = approved["independent_review"]
    hex_value(approval["commit"], HEX40, "Missing immutable independent acceptance review")
    hex_value(approval["git_blob"], HEX40, "Missing review blob")
    hex_value(approval["sha256"], HEX64, "Missing review digest")
    relative(approval["path"])
    need(approval["path"].startswith(DOCS) and type(approval["bytes"]) is int
         and 0 < approval["bytes"] <= MAX_CONTROL, "Unexpected acceptance review path/size")
    control = request["control"]
    need(control["branch"] == CONTROL_BRANCH and control["workflow_path"] == WORKFLOW,
         "Unexpected native publication controller")
    hex_value(control["publisher_git_blob"], HEX40, "Missing publisher source blob")
    hex_value(control["publisher_sha256"], HEX64, "Missing publisher source digest")
    publish = request["publication"]
    for field in ("seed_commit", "expected_main_commit", "expected_branch_head"):
        hex_value(publish[field], HEX40, "Missing exact publication seed/lease")
    need(publish["seed_commit"] == publish["expected_main_commit"] == publish["expected_branch_head"],
         "Evidence branch must be separately seeded at the exact reviewed main")
    need(publish["branch"] == "codex/23c584-fredholm-evidence-accepted-" + str(p["run_id"]),
         "Unexpected evidence destination branch")
    prefix = DOCS + "accepted-receiver-run-" + str(p["run_id"]) + "-attempt-" + str(p["run_attempt"]) + "/"
    need(publish["prefix"] == prefix, "Unexpected immutable evidence prefix")
    files = publish["files"]
    need(isinstance(files, dict) and 2 < len(files) <= 512, "Missing exact complete file allowlist")
    limits = request["bounds"]
    ceilings = {"artifact_zip_bytes": 1024**3, "unpacked_bytes": 512 * 1024**2,
                "individual_git_file_bytes": 90 * 1024**2, "metadata_json_bytes": 32 * 1024**2}
    need(set(limits) == set(ceilings), "Unexpected transport bounds")
    for key, ceiling in ceilings.items():
        need(type(limits[key]) is int and 0 < limits[key] <= ceiling, "Transport bound exceeds policy")
    need(p["artifact_bytes"] <= limits["artifact_zip_bytes"], "Receiver ZIP exceeds reviewed bound")
    total = 0
    for name, row in files.items():
        relative(name)
        need(set(row) == {"bytes", "sha256", "git_blob"}
             and type(row["bytes"]) is int and 0 <= row["bytes"] <= limits["individual_git_file_bytes"],
             "Malformed or oversized complete file allowlist entry")
        hex_value(row["sha256"], HEX64, "Malformed allowed file digest")
        hex_value(row["git_blob"], HEX40, "Malformed allowed Git blob")
        total += row["bytes"]
    need(total <= limits["unpacked_bytes"], "Complete evidence exceeds reviewed transport budget")
    need({"verification.json", "evidence-files.json"} <= set(files), "Missing receiver terminal reports")
    return request


class Git:
    """No shell, no persisted credential, and no raw Git errors in output."""
    def __init__(self, root, token=None, environment=None):
        self.root = Path(root).resolve()
        self.env = dict(os.environ if environment is None else environment)
        for key in ("GIT_INDEX_FILE", "GIT_WORK_TREE", "GIT_DIR", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_COUNT"):
            self.env.pop(key, None)
        self.env.update(GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1",
                        GIT_CONFIG_GLOBAL=os.devnull, GIT_NO_REPLACE_OBJECTS="1")
        self.env.pop("GH_TOKEN", None)
        self.env.pop("GITHUB_TOKEN", None)
        if token:
            import base64
            self.env["GIT_CONFIG_COUNT"] = "1"
            self.env["GIT_CONFIG_KEY_0"] = "http.https://github.com/.extraheader"
            self.env["GIT_CONFIG_VALUE_0"] = "AUTHORIZATION: basic " + base64.b64encode(
                ("x-access-token:" + token).encode()).decode()

    def run(self, *args, data=None, extra_env=None):
        env = self.env if extra_env is None else {**self.env, **extra_env}
        result = subprocess.run(["git", *args], cwd=self.root, env=env, input=data,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
        need(result.returncode == 0, "Git operation failed: " + args[0])
        return result.stdout

    def text(self, *args, **kwargs):
        return self.run(*args, **kwargs).decode("utf-8").strip()

    def entries(self, tree, paths):
        output = {}
        for row in self.run("ls-tree", "-r", "-z", "--full-tree", tree, "--", *paths).split(b"\0"):
            if not row:
                continue
            head, raw_name = row.split(b"\t", 1)
            mode, kind, oid = head.decode("ascii").split()
            output[raw_name.decode("utf-8")] = (mode, kind, oid)
        return output

    def changes(self, before, after):
        rows = self.run("diff", "--name-status", "--no-renames", "-z", before, after, "--").split(b"\0")
        need(rows[-1] == b"" and (len(rows) - 1) % 2 == 0, "Malformed full Git tree difference")
        return [(rows[i].decode("ascii"), rows[i + 1].decode("utf-8"))
                for i in range(0, len(rows) - 1, 2)]

    def remote(self, ref):
        rows = self.text("ls-remote", "--refs", "origin", ref).splitlines()
        need(len(rows) == 1 and rows[0].split()[1] == ref, "Expected remote ref is absent or ambiguous")
        value = rows[0].split()[0]
        hex_value(value, HEX40, "Invalid remote head")
        return value


def checked_file(git, head, name, maximum):
    relative(name)
    entries = git.entries(head, [name])
    need(set(entries) == {name} and entries[name][:2] == ("100644", "blob"), "Control is not a regular tracked file")
    path = git.root / name
    need(path.is_file() and not path.is_symlink()
         and all(not p.is_symlink() for p in path.parents if p != git.root.parent),
         "Linked or missing control file")
    raw = bounded(path, maximum)
    need(blob(raw) == entries[name][2], "Control bytes differ from exact checkout")
    return raw, entries[name][2]


def bind_control(args, request, request_raw):
    root = args.control_root.resolve()
    git = Git(root)
    head = os.environ.get("GITHUB_SHA", "")
    need(os.environ.get("GITHUB_ACTIONS") == "true"
         and os.environ.get("GITHUB_REPOSITORY") == REPO
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + CONTROL_BRANCH
         and os.environ.get("GITHUB_WORKFLOW_SHA") == head
         and os.environ.get("GITHUB_WORKFLOW_REF") == REPO + "/" + WORKFLOW + "@refs/heads/" + CONTROL_BRANCH,
         "Wrong native controller repository/event/workflow")
    hex_value(head, HEX40, "Missing exact control commit")
    need(git.text("rev-parse", "HEAD") == head and not git.run("status", "--porcelain", "-z", "--untracked-files=all"),
         "Control checkout is not the exact clean event head")
    event = decode(bounded(os.environ["GITHUB_EVENT_PATH"], MAX_CONTROL))
    need(event.get("repository", {}).get("id") == REPO_ID
         and event["repository"].get("full_name") == REPO
         and event.get("ref") == "refs/heads/" + CONTROL_BRANCH
         and event.get("after") == head and not event.get("deleted"), "Control push payload differs")
    need(Path(__file__).resolve() == root / SCRIPT, "Unexpected publisher location")
    source, source_blob = checked_file(git, head, SCRIPT, MAX_CONTROL)
    need(source_blob == request["control"]["publisher_git_blob"]
         and sha(source) == request["control"]["publisher_sha256"], "Publisher implementation differs")
    request_path = args.request.resolve().relative_to(root).as_posix()
    tracked_request, request_blob = checked_file(git, head, request_path, MAX_CONTROL)
    need(tracked_request == request_raw and sha(request_raw) == args.request_sha256,
         "Reviewed request bytes differ")
    receiver_raw, receiver_blob = checked_file(git, head, RECEIVER, MAX_CONTROL)
    need(receiver_blob == RECEIVER_BLOB and sha(receiver_raw) == RECEIVER_SHA, "Local receiver helper differs")
    checked_file(git, head, WORKFLOW, MAX_CONTROL)
    spec = importlib.util.spec_from_file_location("fredholm_receiver_publish_dependency", root / RECEIVER)
    receiver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(receiver)
    return receiver, {"control_commit": head, "request_path": request_path,
                      "request_git_blob": request_blob, "request_sha256": sha(request_raw),
                      "publisher_git_blob": source_blob, "publisher_sha256": sha(source)}


def check_acceptance_review(review, request):
    approved = request["accepted_evidence"]
    expected = {
        "schema": REVIEW_SCHEMA, "action": ACTION, "decision": "accepted",
        "proof_source": approved["proof_source"], "compiled_checkout": approved["compiled_checkout"],
        "proof_provider": approved["proof_provider"], "receiver_provider": request["receiver_provider"],
        "verification_sha256": approved["verification_sha256"],
        "evidence_files_sha256": approved["evidence_files_sha256"],
        "verification_request_sha256": approved["verification_request_sha256"],
        "receiver_sha256": RECEIVER_SHA, "expected_counts": COUNTS,
        "complete_records_reviewed": True, "original_contract_reviewed": True,
        "active_selector_and_nine_cases_reviewed": True, "blueprint_status_change": False,
    }
    need(isinstance(review, dict) and all(review.get(key) == value for key, value in expected.items()),
         "Independent review is pending or does not accept this exact proof/receiver evidence")
    for key in ("complete_records_reviewed", "original_contract_reviewed",
                "active_selector_and_nine_cases_reviewed"):
        need(review.get(key) is True, "Independent review has not completed required acceptance scope")
    need(review.get("blueprint_status_change") is False, "Acceptance review is not evidence-only")


def authenticate_receiver(api, request):
    p = request["receiver_provider"]
    run = api.json(f"/repos/{REPO}/actions/runs/{p['run_id']}")
    attempt = api.json(f"/repos/{REPO}/actions/runs/{p['run_id']}/attempts/{p['run_attempt']}")
    job = api.json(f"/repos/{REPO}/actions/jobs/{p['job_id']}")
    jobs = api.json(f"/repos/{REPO}/actions/runs/{p['run_id']}/attempts/{p['run_attempt']}/jobs?per_page=100&page=1")
    artifact = api.json(f"/repos/{REPO}/actions/artifacts/{p['artifact_id']}")
    for value in (run, attempt):
        need(value.get("id") == p["run_id"] and value.get("repository", {}).get("id") == REPO_ID
             and value["repository"].get("full_name") == REPO
             and value.get("head_sha") == p["workflow_commit"] and value.get("head_branch") == p["branch"]
             and value.get("event") == p["event"] and value.get("workflow_id") == p["workflow_id"]
             and value.get("path") == p["workflow_path"], "Receiver run/attempt identity differs")
    need(attempt.get("run_attempt") == p["run_attempt"] and attempt.get("status") == "completed"
         and attempt.get("conclusion") == "success", "Receiver exact attempt has not passed")
    need(jobs.get("total_count") == 1 and len(jobs.get("jobs", [])) == 1,
         "Receiver recipe must have exactly one authenticated job")
    for value in (job, jobs["jobs"][0]):
        need(value.get("id") == p["job_id"] and value.get("run_id") == p["run_id"]
             and value.get("head_sha") == p["workflow_commit"] and value.get("name") == p["job_name"]
             and value.get("status") == "completed" and value.get("conclusion") == "success",
             "Receiver exact job did not pass or belongs to another attempt")
        if "run_attempt" in value:
            need(value["run_attempt"] == p["run_attempt"], "Receiver job attempt differs")
    for name in p["required_successful_steps"]:
        matches = [s for s in job.get("steps", []) if s.get("name") == name]
        need(len(matches) == 1 and matches[0].get("status") == "completed"
             and matches[0].get("conclusion") == "success", "Receiver required step did not pass")
    need(artifact.get("id") == p["artifact_id"] and artifact.get("name") == p["artifact_name"]
         and artifact.get("size_in_bytes") == p["artifact_bytes"] and artifact.get("expired") is False
         and artifact.get("digest") == "sha256:" + p["artifact_sha256"]
         and artifact.get("workflow_run", {}).get("id") == p["run_id"]
         and artifact["workflow_run"].get("head_sha") == p["workflow_commit"],
         "Exact receiver artifact binding differs")
    if "repository_id" in artifact["workflow_run"]:
        need(artifact["workflow_run"]["repository_id"] == REPO_ID, "Receiver artifact repository differs")
    raw, oid = api.source(p["workflow_path"], p["workflow_commit"])
    need(oid == p["workflow_git_blob"], "Executed receiver workflow differs")
    source, oid = api.source(RECEIVER, request["reviewed_receiver"]["commit"])
    need(oid == RECEIVER_BLOB and sha(source) == RECEIVER_SHA, "Reviewed receiver source differs")
    approval = request["accepted_evidence"]["independent_review"]
    review_raw, review_oid = api.source(approval["path"], approval["commit"])
    need(review_oid == approval["git_blob"] and sha(review_raw) == approval["sha256"]
         and len(review_raw) == approval["bytes"], "Independent acceptance review bytes differ")
    check_acceptance_review(decode(review_raw), request)
    return {"run": run, "attempt": attempt, "job": job, "attempt_jobs": jobs,
            "artifact": artifact, "receiver_workflow_sha256": sha(raw),
            "independent_review": approval}


def unpack_exact(archive, request, destination):
    """Hash every complete member; never extract a link, alias, or unlisted path."""
    expected, limits = request["publication"]["files"], request["bounds"]
    need(not destination.exists(), "Evidence staging directory already exists")
    destination.mkdir()
    with zipfile.ZipFile(archive) as zipped:
        infos = zipped.infolist()
        need(len(infos) <= 4096, "Too many receiver ZIP entries")
        seen, files, directories = set(), {}, set()
        for info in infos:
            name = info.filename
            need(name not in seen and not (info.flag_bits & 1), "Duplicate or encrypted receiver ZIP entry")
            seen.add(name)
            mode = (info.external_attr >> 16) & 0xFFFF
            if info.is_dir():
                relative(name[:-1])
                need(stat.S_IFMT(mode) in (0, stat.S_IFDIR), "Non-directory ZIP entry")
                directories.add(name)
                continue
            relative(name)
            need(stat.S_IFMT(mode) in (0, stat.S_IFREG) and name in expected,
                 "Linked, special, or unlisted receiver ZIP member")
            need(info.file_size == expected[name]["bytes"] <= limits["individual_git_file_bytes"],
                 "Receiver member size differs")
            files[name] = info
        need(set(files) == set(expected), "Receiver ZIP is not the complete exact file allowlist")
        need(all(any(name.startswith(d) for name in files) for d in directories),
             "Unrelated receiver ZIP directory")
        total = 0
        for name in sorted(files):
            info, row = files[name], expected[name]
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            digest, git_digest, size = hashlib.sha256(), hashlib.sha1(
                b"blob " + str(info.file_size).encode() + b"\0"), 0
            with zipped.open(info) as source, target.open("xb") as output:
                while block := source.read(CHUNK):
                    size += len(block)
                    total += len(block)
                    need(size <= row["bytes"] and total <= limits["unpacked_bytes"],
                         "Receiver ZIP expanded beyond exact complete bounds")
                    digest.update(block)
                    git_digest.update(block)
                    output.write(block)
            need(size == row["bytes"] and digest.hexdigest() == row["sha256"]
                 and git_digest.hexdigest() == row["git_blob"], "Complete receiver member bytes differ")
        need(total == sum(row["bytes"] for row in expected.values()), "Receiver total byte count differs")
    return {"files": len(files), "bytes": total, "zip_directories": len(directories)}


def bundle_json(root, name, maximum):
    return decode(bounded(root / name, maximum))


class ReadOnlyAuditSink:
    """Compare parser output with retained complete records; never rewrite them."""
    def __init__(self, path, maximum):
        self.path, self.maximum, self.observed = path, maximum, set()

    def json(self, name, value):
        need(name not in self.observed, "Repeated derived audit record")
        self.observed.add(name)
        need(bundle_json(self.path, name, self.maximum) == value,
             "Complete parsed audit/type/body record differs: " + name)


def verify_bundle(root, request, receiver):
    files, approved, limit = request["publication"]["files"], request["accepted_evidence"], request["bounds"]["individual_git_file_bytes"]
    verification_raw = bounded(root / "verification.json", MAX_CONTROL)
    index_raw = bounded(root / "evidence-files.json", MAX_CONTROL)
    vr_raw = bounded(root / "verification-request.json", MAX_CONTROL)
    need(sha(verification_raw) == approved["verification_sha256"]
         and sha(index_raw) == approved["evidence_files_sha256"]
         and sha(vr_raw) == approved["verification_request_sha256"], "Approved terminal/request bytes differ")
    status, file_index, vr = decode(verification_raw), decode(index_raw), decode(vr_raw)
    need(status.get("schema") == "relative-parameter-fredholm-evidence-23c584/v1"
         and status.get("status") == "evidence-consistent; independent mathematical review required"
         and status.get("evidence_complete") is True and status.get("checkpoint_complete") is True
         and status.get("provider_authenticated") is True and status.get("blueprint_status_change") is False
         and status.get("receiver_sha256") == RECEIVER_SHA and status.get("request_sha256") == sha(vr_raw),
         "Receiver report is incomplete, failed, or from another implementation")
    need(all(status.get(key) == value for key, value in COUNTS.items()), "Receiver 43/6/38/37/69/66 scope differs")
    need(status.get("proof_source") == approved["proof_source"]
         and status.get("compiled_checkout") == approved["compiled_checkout"],
         "Receiver accepted proof/checkout differs")
    need(vr.get("reviewed_proof_source") == approved["proof_source"]
         and vr["provider_to_bind"]["compiled_checkout"] == approved["compiled_checkout"]
         and status.get("producer") == vr["provider_to_bind"], "Retained proof provider is inconsistent")
    for key, value in approved["proof_provider"].items():
        need(vr["provider_to_bind"].get(key) == value, "Original proof provider differs from reviewed binding")
    raw_inventory = bounded(root / "expected-43-root-audit-heads.json", MAX_CONTROL)
    need(sha(raw_inventory) == INVENTORY_SHA, "Independent expected audit inventory differs")
    inventory = receiver.validate_request(vr, raw_inventory)
    retained = file_index.get("complete_retained_files")
    need(isinstance(retained, dict) and set(files) == set(retained) | {"verification.json", "evidence-files.json"}
         and not ({"verification.json", "evidence-files.json"} & set(retained)),
         "Complete retained-files inventory does not equal the exact archive")
    for name, row in retained.items():
        need(row == {key: files[name][key] for key in ("bytes", "sha256")},
             "Retained original member inventory differs")
    need(file_index.get("verification_sha256") == sha(verification_raw)
         and file_index.get("retained_bytes") == sum(row["bytes"] for row in retained.values()),
         "Receiver terminal inventory digest/byte count differs")
    roots, audits = vr["expected_scope"]["sorted_plan_roots"], vr["expected_scope"]["audits"]
    expected = {"verification.json", "evidence-files.json", "verification-request.json",
                "expected-43-root-audit-heads.json", "diagnostics.json", "fresh-provenance.json",
                "source-bindings.json", "required-head-index.json", "audit-summary.json"}
    expected.update("metadata/" + name + ".json" for name in
                    ("run", "attempt", "job", "attempt-jobs", "artifact", "workflow-commit",
                     "workflow-only-comparison", "checkpoint"))
    expected.update("progress/" + name for name in
                    ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json"))
    expected.update("progress/logs/" + module + ".log" for module in roots)
    expected.update("proof-source/" + name for name in vr["unchanged_sources"]["git_blobs"])
    expected.add("proof-source/" + vr["provider_to_bind"]["workflow_path"])
    expected.update("review-source/" + row["path"] for row in
                    vr["reviewed_contracts"]["final_active_selector_review_files"])
    expected.update(folder + "/" + module.rsplit(".", 1)[1] + ".json"
                    for folder in ("audits", "contracts") for module in audits)
    need(set(files) == expected, "Original full logs, receipts, sources, reviews or audit records are missing/extra")
    fresh = bundle_json(root, "fresh-provenance.json", limit)
    need(fresh.get("fresh_roots") == 43 and fresh.get("audits") == 6
         and fresh.get("owned_inherited_outputs") == 0 and set(fresh.get("imports", {})) == set(roots),
         "Retained fresh-provenance report differs")
    strict = bundle_json(root, "progress/strict-results.json", limit)
    need(len(strict.get("records", [])) == 43
         and {r.get("module") for r in strict["records"]} == set(roots)
         and all(r.get("status") == "passed" and r.get("exit_code") == 0 for r in strict["records"]),
         "Original strict receipt is incomplete")
    for row in strict["records"]:
        log = "progress/logs/" + row["module"] + ".log"
        need(files[log]["sha256"] == row.get("log_sha256"), "Original complete strict log digest differs")
    sink = ReadOnlyAuditSink(root, limit)
    audit_counts = receiver.verify_audits(vr, inventory, sink)
    need(audit_counts == {key: value for key, value in COUNTS.items() if key != "fresh_roots_verified"},
         "Complete actual-origin audit recount differs")
    contracts = [row for module in audits for row in bundle_json(
        root, "contracts/" + module.rsplit(".", 1)[1] + ".json", limit)]
    need(sum("complete_definition_body" in row for row in contracts) == 3,
         "Original three active-selector definition bodies are incomplete")
    return {"evidence_complete": True, **COUNTS, "complete_definition_bodies": 3,
            "complete_original_files": len(files), "bytes_rewritten": 0,
            "original_checkpoint_replayed": False, "lean_executed": False,
            "source_or_blueprint_changed": False}


def stage_tree(git, seed, prefix, files, evidence_root, index_path):
    """An isolated Git index adds exact docs blobs; the checkout stays unchanged."""
    need(not index_path.exists(), "Temporary Git index already exists")
    env = {"GIT_INDEX_FILE": str(index_path)}
    need(not git.entries(seed, [prefix]), "Immutable evidence destination already exists")
    git.run("read-tree", seed, extra_env=env)
    rows, expected = [], {}
    for name, row in sorted(files.items()):
        destination = prefix + name
        relative(destination)
        raw = bounded(evidence_root / name, row["bytes"])
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"] and blob(raw) == row["git_blob"],
             "Evidence bytes changed before Git staging")
        oid = git.text("hash-object", "-w", "--stdin", data=raw)
        need(oid == row["git_blob"], "Native Git blob differs")
        rows.append(("100644 " + oid + "\t" + destination).encode() + b"\0")
        expected[destination] = ("100644", "blob", oid)
    git.run("update-index", "-z", "--index-info", data=b"".join(rows), extra_env=env)
    tree = git.text("write-tree", extra_env=env)
    need(git.changes(seed, tree) == [("A", path) for path in sorted(expected)]
         and git.entries(tree, list(expected)) == expected,
         "Proposed full tree changes more than the exact complete docs allowlist")
    return tree


def hook_source(candidate, ref, seed, main):
    """The ordinary push must advertise precisely the previously reviewed old ID."""
    return ("#!/usr/bin/env python3\nimport subprocess,sys\n"
            "rows=[line.split() for line in sys.stdin if line.strip()]\n"
            f"ok=(len(rows)==1 and len(rows[0])==4 and rows[0][1]=={candidate!r}"
            f" and rows[0][2]=={ref!r} and rows[0][3]=={seed!r})\n"
            "if not ok: sys.exit(1)\n"
            "p=subprocess.run(['git','ls-remote','--refs','origin','refs/heads/main'],"
            "stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=False)\n"
            f"sys.exit(0 if p.returncode==0 and p.stdout.decode().split()==[{main!r},'refs/heads/main'] else 1)\n")


def write_bounded_receipt(path, value):
    raw = json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2).encode() + b"\n"
    need(len(raw) <= 4 * 1024**2, "Complete publication receipt exceeds its bound")
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as destination:
        destination.write(raw)
    return sha(raw)


def publish(git, request, evidence_root, temporary, candidate_receipt, binding):
    p, prefix = request["publication"], request["publication"]["prefix"]
    seed, ref = p["seed_commit"], "refs/heads/" + p["branch"]
    expected_url = "https://github.com/" + REPO + ".git"
    need(git.text("remote", "get-url", "--all", "origin").splitlines() == [expected_url]
         and git.text("remote", "get-url", "--push", "--all", "origin").splitlines() == [expected_url],
         "Unexpected effective publication fetch/push remote")
    need(git.text("rev-parse", "HEAD") == seed and not git.run("status", "--porcelain", "-z", "--untracked-files=all"),
         "Publication checkout is not the exact clean seed")
    need(git.remote("refs/heads/main") == p["expected_main_commit"] and git.remote(ref) == p["expected_branch_head"],
         "Main or evidence branch lease moved before publication")
    tree = stage_tree(git, seed, prefix, p["files"], evidence_root, temporary / "index")
    identity = {"GIT_AUTHOR_NAME": "github-actions[bot]", "GIT_COMMITTER_NAME": "github-actions[bot]",
                "GIT_AUTHOR_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
                "GIT_COMMITTER_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com"}
    candidate = git.text("-c", "commit.gpgsign=false", "commit-tree", tree, "-p", seed,
                         data=b"Publish complete reviewed Fredholm receiver evidence (23c584) [skip ci]\n",
                         extra_env=identity)
    need(git.text("rev-list", "--parents", "-n", "1", candidate).split() == [candidate, seed]
         and git.text("rev-parse", candidate + "^{tree}") == tree, "Unexpected evidence commit ancestry/tree")
    prepared = {"schema": SCHEMA, "stage": "exact-candidate-prepared-before-push",
                "publication_attempted": False, "publication_commit": candidate,
                "publication_tree": tree, "parent": seed, "branch": p["branch"], "docs_prefix": prefix,
                "expected_main_commit": p["expected_main_commit"], "expected_branch_head": seed,
                "changed_paths": sorted(prefix + name for name in p["files"]),
                "files": p["files"], "all_other_tree_entries_preserved": True,
                "blueprint_status_change": False, "lean_executed": False, **binding}
    candidate_receipt_sha256 = write_bounded_receipt(candidate_receipt, prepared)
    print(json.dumps({"stage": prepared["stage"], "publication_commit": candidate,
                      "publication_tree": tree, "candidate_receipt_sha256": candidate_receipt_sha256}),
          flush=True)
    hooks = temporary / "hooks"
    hooks.mkdir()
    hook = hooks / "pre-push"
    hook.write_text(hook_source(candidate, ref, seed, p["expected_main_commit"]), encoding="utf-8")
    hook.chmod(0o755)
    need(git.remote("refs/heads/main") == p["expected_main_commit"] and git.remote(ref) == seed,
         "Main or evidence branch lease moved before standard push")
    git.run("-c", "core.hooksPath=" + str(hooks), "-c", "push.followTags=false",
            "push", "--porcelain", "--no-follow-tags", "origin", candidate + ":" + ref)
    need(git.remote(ref) == candidate, "Evidence branch does not match the published candidate")
    main_stable = git.remote("refs/heads/main") == p["expected_main_commit"]
    need(not git.run("status", "--porcelain", "-z", "--untracked-files=all")
         and git.text("rev-parse", "HEAD") == seed, "Publisher changed its checkout/index")
    return {"publication_commit": candidate, "publication_tree": tree, "parent": seed, "branch": p["branch"],
            "docs_prefix": prefix, "changed_paths": sorted(prefix + name for name in p["files"]),
            "candidate_receipt_sha256": candidate_receipt_sha256,
            "all_other_tree_entries_preserved": True, "main_unchanged_after_push": main_stable,
            "main_lease_scope": "Checked before staging, before push, in pre-push, and after push; not an atomic two-ref transaction",
            "result": "complete-evidence-stored" if main_stable else "evidence-stored-main-moved-rebase-review-required"}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--control-root", required=True, type=Path)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--receipt", required=True, type=Path)
    args = parser.parse_args(argv)
    request_raw = bounded(args.request, MAX_CONTROL)
    request = decode(request_raw)
    # This gate precedes imports, credentials, API calls, temporary files, or Git.
    need(request.get("enabled") is True, "Execution disabled: no accepted receiver artifact is bound")
    hex_value(args.request_sha256, HEX64, "Unbound reviewed publication request")
    need(sha(request_raw) == args.request_sha256, "Reviewed publication request digest differs")
    validate_request(request)
    candidate_receipt = args.receipt.with_name(args.receipt.stem + ".candidate.json")
    need(not args.receipt.exists() and not candidate_receipt.exists(), "Receipt destination already exists")
    receiver, control = bind_control(args, request, request_raw)
    need(args.repo.resolve() != args.control_root.resolve(), "Use a separate exact seed checkout")
    need(not args.receipt.resolve().is_relative_to(args.repo.resolve())
         and not args.receipt.resolve().is_relative_to(args.control_root.resolve()),
         "Publication receipt must remain outside both checked-out trees")
    token = os.environ.get("GH_TOKEN")
    api = receiver.GitHub(token, request["bounds"]["metadata_json_bytes"])
    provider = authenticate_receiver(api, request)
    with tempfile.TemporaryDirectory(prefix="fredholm-evidence-publication-23c584-") as directory:
        temporary = Path(directory)
        archive = temporary / "receiver.zip"
        api.download_artifact(request["receiver_provider"], archive)
        staged = temporary / "evidence"
        unpacked = unpack_exact(archive, request, staged)
        verified = verify_bundle(staged, request, receiver)
        binding = {**control, "receiver_provider": request["receiver_provider"],
                   "accepted_evidence": request["accepted_evidence"],
                   "unpacked": unpacked, "verified": verified}
        result = publish(Git(args.repo, token), request, staged, temporary, candidate_receipt, binding)
    receipt = {"schema": SCHEMA, **control, **result, "receiver_provider": request["receiver_provider"],
               "receiver_metadata": provider, "accepted_evidence": request["accepted_evidence"],
               "unpacked": unpacked, "verified": verified,
               "files": request["publication"]["files"], "blueprint_status_change": False,
               "lean_executed": False, "new_mathematical_acceptance_asserted": False}
    write_bounded_receipt(args.receipt, receipt)
    print(json.dumps({key: result[key] for key in
                      ("result", "publication_commit", "publication_tree", "branch", "docs_prefix")}))
    return 0 if result["main_unchanged_after_push"] else 3


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as error:
        # Never stringify network/subprocess exceptions or signed artifact URLs.
        detail = str(error) if isinstance(error, PublicationError) else type(error).__name__
        print("FREDHOLM_EVIDENCE_PUBLICATION_NOT_COMPLETED: " + detail)
        raise SystemExit(2)
