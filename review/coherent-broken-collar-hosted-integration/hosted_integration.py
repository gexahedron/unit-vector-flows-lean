#!/usr/bin/env python3
"""Inactive review draft: transport real acceptance into the unchanged ad16 preparer.

This program never creates compiler or action acceptance. Preview is read-only.
Stage requires an independently authored, proposal-bound action-review JSON,
runs the real builder and verifier, and may create only one fresh candidate ref.
"""
import argparse
import base64
import collections
import difflib
import hashlib
import io
import json
import os
import pathlib
import re
import stat
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
REPO_ID = 1477884363
ACTION = "collar-coverage--broken-collar"
PREPARER_COMMIT = "e1a5dc895b7bbaf2a5e5610f0db6e136f82e4b05"
PREPARER_PATH = "review/coherent-broken-collar-integration/prepare_integration.py"
PREPARER_SHA = "ad16e7993a9a0459815fcab037dd6a18481c1798b553256e40d44417d8ba9fe2"
CHECKER_PATH = "review/coherent-broken-collar-checker/check_archive.py"
CHECKER_SHA = "6cf3f66f8fd6fdc7c040024a52512ba5188d82a8555181c5f8c6db69368d3893"
CHECKER_PIN_PATH = "review/coherent-broken-collar-checker/pin.json"
CHECKER_WORKFLOW = ".github/workflows/coherent-broken-collar-independent-review.yml"
CHECKER_WORKFLOW_SHA = "a199e30f12756d488c98616d2847d6d97a5ba6044c0d1ec81967b6a325e09428"
PREVIEW_WORKFLOW = ".github/workflows/coherent-broken-collar-hosted-preview.yml"
MANIFEST = "blueprint/evidence/native-coherent-broken-collars.sources.json"
DOCS = {MANIFEST, "blueprint/evidence/native-coherent-broken-collars.md",
        "blueprint/evidence/native-coherent-broken-collars-coverage-handoff.md",
        "blueprint/evidence/native-coherent-broken-collars-paper-correspondence.md"}
RENDERED = {"blueprint/index.html", "blueprint/dependency_graph.svg"}
CHECKER_FILES = {"acceptance-result.json", "authenticated-project-closure.json",
                 "provider-records.json", "provider-job.log", "checkpoint-provider-job.log"}
PREVIEW_FILES = {"proposal.json", "preview-report.json", "mathematical-preview.json",
                 "before-after.diff", "latest-main-node.json", "preparer-preview.log", "integration-pin.json",
                 "transport/provider-records.json", "transport/checker-job.log"} | {
                     "checker-reports/" + name for name in CHECKER_FILES}
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")
MAX_ZIP = 100_000_000
MAX_EXPANDED = 200_000_000


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob_sha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)


def relative(name):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
         "Unsafe relative path")
    path = pathlib.PurePosixPath(name)
    need(not path.is_absolute() and ".." not in path.parts and str(path) == name and name != ".",
         "Noncanonical relative path")
    return path


def regular(root, name, must_exist=True):
    path = root.joinpath(*relative(name).parts)
    need(path.resolve().is_relative_to(root.resolve()), "Path leaves its root")
    for parent in (path, *path.parents):
        if parent == root.parent:
            break
        need(not parent.is_symlink(), "Symlink is not an allowed report/source path")
    if must_exist:
        need(path.is_file(), "Missing regular file: " + name)
    return path


def write(root, name, raw):
    path = regular(root, name, False)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)


def digest(value, label):
    need(isinstance(value, str) and HEX64.fullmatch(value), "Invalid SHA-256: " + label)


def commit(value, label):
    need(isinstance(value, str) and HEX40.fullmatch(value), "Invalid commit: " + label)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Provider:
    def __init__(self):
        self.token = os.environ.get("COLLAR_INTEGRATION_TOKEN", "")
        need(self.token, "Read token required; stage also needs candidate-creation authority")
        self.records = {}
        self.opener = urllib.request.build_opener(NoRedirect)

    def request(self, suffix):
        need(suffix.startswith("/") and not suffix.startswith("//"), "Invalid provider suffix")
        return self.opener.open(urllib.request.Request(
            "https://api.github.com/repos/" + REPO + suffix,
            headers={"Authorization": "Bearer " + self.token,
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "User-Agent": "coherent-collar-integration-review"}), timeout=120)

    def get(self, suffix):
        with self.request(suffix) as response:
            need(response.status == 200, "Provider JSON failed")
            raw = response.read(8_000_001)
        need(len(raw) <= 8_000_000, "Provider JSON exceeds bound")
        result = unique_json(raw)
        self.records[suffix] = {"sha256": sha(raw), "raw_utf8": raw.decode("utf-8")}
        return result

    def bytes(self, suffix, maximum):
        try:
            response = self.request(suffix)
        except urllib.error.HTTPError as error:
            need(error.code in (301, 302, 303, 307, 308), "Provider byte redirect rejected")
            url = urllib.parse.urlparse(error.headers.get("Location", ""))
            need(url.scheme == "https" and url.hostname and not url.username and
                 not url.password and not url.fragment, "Unsafe provider redirect")
            # Deliberately new request: NEVER forward Authorization to the signed URL.
            response = self.opener.open(urllib.request.Request(
                url.geturl(), headers={"User-Agent": "coherent-collar-integration-review"}),
                timeout=120)
        with response:
            need(response.status == 200, "Provider bytes failed")
            raw = response.read(maximum + 1)
        need(len(raw) <= maximum, "Provider bytes exceed bound")
        return raw

    def file(self, revision, path, expected):
        commit(revision, "provider file ref")
        digest(expected, "provider file content")
        relative(path)
        row = self.get("/contents/" + urllib.parse.quote(path, safe="/") +
                       "?ref=" + revision)
        need(row["type"] == "file" and row["path"] == path and row["encoding"] == "base64",
             "Provider file type/path/encoding differs")
        raw = base64.b64decode("".join(row["content"].split()), validate=True)
        need(len(raw) == row["size"] and blob_sha(raw) == row["sha"] and sha(raw) == expected,
             "Provider file bytes differ")
        return raw


def run_identity(provider, run_id, attempt, job_id, head, job_name=None):
    need(all(type(v) is int and v > 0 for v in (run_id, attempt, job_id)),
         "Provider IDs must be positive integers")
    commit(head, "provider run head")
    run = provider.get("/actions/runs/" + str(run_id) + "/attempts/" + str(attempt))
    job = provider.get("/actions/jobs/" + str(job_id))
    need(run["id"] == run_id and run["run_attempt"] == attempt and
         run["repository"]["id"] == REPO_ID and run["repository"]["full_name"] == REPO and
         run["head_repository"]["id"] == REPO_ID and run["head_sha"] == head and
         run["status"] == "completed" and run["conclusion"] == "success",
         "Exact successful provider run is required")
    need(job["id"] == job_id and job["run_id"] == run_id and job["run_attempt"] == attempt and
         job["head_sha"] == head and job["status"] == "completed" and
         job["conclusion"] == "success" and (job_name is None or job["name"] == job_name),
         "Exact successful provider job is required")
    return run, job


def artifact_bytes(provider, pin, kind):
    job_name = "independent-review" if kind == "checker" else "preview"
    workflow = CHECKER_WORKFLOW if kind == "checker" else PREVIEW_WORKFLOW
    prefix = ("coherent-broken-collar-independent-review" if kind == "checker" else
              "coherent-broken-collar-integration-preview")
    step = "Preserve independently accepted reports" if kind == "checker" else "Preserve authenticated preview"
    run, job = run_identity(provider, pin["run_id"], pin["run_attempt"], pin["job_id"],
                            pin["head_sha"], job_name)
    branch = ("codex/coherent-broken-collar-review-20261206-6f8b" if kind == "checker" else
              "codex/coherent-broken-collar-hosted-preview-6f8b")
    need(type(pin["pr_number"]) is int and pin["pr_number"] > 0 and
         run["path"] == workflow and run["event"] == "pull_request" and run["head_branch"] == branch,
         "Provider workflow/branch/event differs")
    prs = [p for p in run["pull_requests"] if p["number"] == pin["pr_number"]]
    need(len(prs) == 1 and prs[0]["head"]["ref"] == branch and
         prs[0]["head"]["sha"] == pin["head_sha"] and prs[0]["base"]["ref"] == "main",
         "Provider run is not the fixed same-repository review PR")
    digest(pin["workflow_sha256"], "workflow")
    if kind == "checker":
        need(pin["workflow_sha256"] == CHECKER_WORKFLOW_SHA, "Checker workflow requires new review")
    provider.file(pin["head_sha"], workflow, pin["workflow_sha256"])
    need(any(s["name"] == step and s["conclusion"] == "success" for s in job["steps"]),
         "The selected job did not upload the required artifact")
    need(type(pin["artifact_id"]) is int and pin["artifact_id"] > 0 and
         type(pin["artifact_bytes"]) is int and 0 < pin["artifact_bytes"] <= MAX_ZIP,
         "Artifact IDs/size invalid")
    digest(pin["artifact_sha256"], "artifact ZIP")
    digest(pin["job_log_sha256"], "upload job log")
    expected_name = prefix + "-" + str(pin["run_id"]) + "-" + str(pin["run_attempt"])
    need(pin["artifact_name"] == expected_name, "Artifact name/run/attempt differs")
    artifact = provider.get("/actions/artifacts/" + str(pin["artifact_id"]))
    origin = artifact["workflow_run"]
    need(artifact["id"] == pin["artifact_id"] and artifact["name"] == expected_name and
         artifact["expired"] is False and artifact["size_in_bytes"] == pin["artifact_bytes"] and
         artifact["digest"] == "sha256:" + pin["artifact_sha256"] and
         origin["id"] == pin["run_id"] and origin["head_sha"] == pin["head_sha"] and
         origin["repository_id"] == REPO_ID and origin["head_repository_id"] == REPO_ID,
         "Artifact provider identities/digest/size differ")
    job_log = provider.bytes("/actions/jobs/" + str(pin["job_id"]) + "/logs", 40_000_000)
    need(sha(job_log) == pin["job_log_sha256"], "Authenticated upload job log differs")
    text = job_log.decode("utf-8", errors="strict")
    need(expected_name + ".zip successfully finalized. Artifact ID " + str(pin["artifact_id"]) in text and
         "SHA256 digest of uploaded artifact zip is " + pin["artifact_sha256"] in text,
         "Exact artifact ID/name/digest are not linked to the selected upload job")
    raw = provider.bytes("/actions/artifacts/" + str(pin["artifact_id"]) + "/zip", pin["artifact_bytes"])
    need(len(raw) == pin["artifact_bytes"] and sha(raw) == pin["artifact_sha256"],
         "Downloaded ZIP differs from exact provider pin")
    return raw, job_log


def unzip_exact(raw, names):
    result = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        rows = archive.infolist()
        need(len(rows) == len(names) and {r.filename for r in rows} == names,
             "Report ZIP must have the exact reviewed file inventory")
        need(sum(r.file_size for r in rows) <= MAX_EXPANDED, "Expanded reports exceed bound")
        for row in rows:
            relative(row.filename)
            kind = stat.S_IFMT(row.external_attr >> 16)
            need(not row.is_dir() and kind in (0, stat.S_IFREG) and not row.flag_bits & 1,
                 "Nonregular/encrypted ZIP member")
            content = archive.read(row)
            need(len(content) == row.file_size, "Report ZIP member size differs")
            result[row.filename] = content
    return result


def accepted_reports(provider, pin, proof):
    raw, job_log = artifact_bytes(provider, pin, "checker")
    files = unzip_exact(raw, CHECKER_FILES)
    digest(pin["acceptance_sha256"], "raw checker acceptance")
    digest(pin["inventory_sha256"], "raw authenticated project inventory")
    digest(pin["review_pin_sha256"], "checker input pin")
    need(sha(files["acceptance-result.json"]) == pin["acceptance_sha256"] and
         sha(files["authenticated-project-closure.json"]) == pin["inventory_sha256"],
         "Raw accepted reports differ")
    report = unique_json(files["acceptance-result.json"])
    inventory = unique_json(files["authenticated-project-closure.json"])
    provider.file(pin["head_sha"], CHECKER_PATH, CHECKER_SHA)
    review_pin = unique_json(provider.file(pin["head_sha"], CHECKER_PIN_PATH, pin["review_pin_sha256"]))
    need(report["schema"] == "coherent-broken-collar-independent-acceptance/v2" and
         report["status"] == "accepted-exact-scoped-artifact" and report["source_commit"] == proof and
         report["checker_sha256"] == CHECKER_SHA and report["pin_sha256"] == pin["review_pin_sha256"],
         "Real successful exact-source checker acceptance is required")
    for key in ("source_commit", "helper_commit", "run_id", "run_attempt", "job_id"):
        need(report[key] == review_pin[key], "Accepted producer identity differs from checker pin: " + key)
    need(inventory["schema"] == "full-source-authentication/v1" and inventory["source_commit"] == proof and
         report["project_source_inventory_name"] == "authenticated-project-closure.json" and
         report["project_source_inventory_sha256"] == pin["inventory_sha256"] and
         report["provider_records_sha256"] == sha(files["provider-records.json"]) and
         report["provider_job_log_sha256"] == sha(files["provider-job.log"]) and
         report["checkpoint"]["job_log_sha256"] == sha(files["checkpoint-provider-job.log"]),
         "Accepted report/inventory/provider-log linkage differs")
    # These are PRODUCER IDs; they are not the checker run or its reports artifact.
    run_identity(provider, report["run_id"], report["run_attempt"], report["job_id"], report["helper_commit"])
    producer_artifact = provider.get("/actions/artifacts/" + str(report["artifact_id"]))
    need(producer_artifact["id"] == report["artifact_id"] and
         producer_artifact["name"] == report["artifact_name"] and
         producer_artifact["digest"] == "sha256:" + report["provider_zip_sha256"] and
         producer_artifact["size_in_bytes"] == report["artifact_bytes"] and
         producer_artifact["workflow_run"]["id"] == report["run_id"] and
         producer_artifact["workflow_run"]["head_sha"] == report["helper_commit"] and
         producer_artifact["workflow_run"]["repository_id"] == REPO_ID and
         producer_artifact["workflow_run"]["head_repository_id"] == REPO_ID,
         "Accepted producer artifact metadata differs")
    return files, report, job_log


def child_environment():
    return {k: v for k, v in os.environ.items()
            if k not in {"COLLAR_INTEGRATION_TOKEN", "GITHUB_TOKEN"} and not k.startswith("ACTIONS_")}


def git_credentials(token):
    result = child_environment()
    for key in list(result):
        if key.startswith("GIT_CONFIG_"):
            del result[key]
    result.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
                  GIT_CONFIG_VALUE_0="AUTHORIZATION: basic " +
                  base64.b64encode(("x-access-token:" + token).encode()).decode())
    return result


def command(argv, cwd=None, log=None, env=None):
    result = subprocess.run([str(x) for x in argv], cwd=cwd, env=child_environment() if env is None else env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    if log is not None:
        log.write_bytes(result.stdout)
    need(result.returncode == 0, "Command failed; inspect retained log: " + str(argv[0]))
    return result.stdout


def git(root, *args):
    return command(["git", "-C", root, *args])


def tree(root, revision):
    rows = {}
    for entry in git(root, "ls-tree", "-r", "-z", revision).split(b"\0"):
        if not entry:
            continue
        header, name = entry.split(b"\t", 1)
        mode, kind, object_id = header.decode().split()
        rows[name.decode()] = {"mode": mode, "kind": kind, "blob": object_id}
    return rows


def checkout(path, revisions, revision, token):
    need(not path.exists(), "Checkout path must be new")
    path.mkdir()
    command(["git", "init", "--quiet", path])
    git(path, "remote", "add", "origin", "https://github.com/" + REPO + ".git")
    command(["git", "-C", path, "fetch", "--quiet", "--no-tags", "--depth=1", "origin", *revisions],
            env=git_credentials(token))
    git(path, "checkout", "--quiet", "--detach", revision)
    need(git(path, "rev-parse", "HEAD").decode().strip() == revision and
         not git(path, "status", "--porcelain", "--untracked-files=all").strip(),
         "Exact clean checkout required")


def current_main(provider, expected):
    row = provider.get("/git/ref/heads/main")
    need(row["object"]["sha"] == expected, "Main advanced: obtain a new base, preview and action review")


def source_base(provider, pin, work):
    base, main, proof = (pin[k] for k in ("source_base_commit", "latest_main_commit", "proof_commit"))
    current_main(provider, main)
    metadata = provider.get("/git/commits/" + base)
    need(metadata["sha"] == base and [p["sha"] for p in metadata["parents"]] == [main],
         "Source-integration base must be an exact existing single commit over pinned latest main")
    project, latest = work / "project", work / "latest-main"
    checkout(project, [base, main, proof], base, provider.token)
    checkout(latest, [main], main, provider.token)
    bt, mt, pt = tree(project, base), tree(project, main), tree(project, proof)
    manifest_raw = regular(project, MANIFEST).read_bytes()
    need(sha(manifest_raw) == pin["source_manifest_sha256"] and bt[MANIFEST] == pt[MANIFEST],
         "Source manifest is not the exact proof manifest")
    manifest = unique_json(manifest_raw)
    rows = manifest["owned"] + manifest["upstream"]
    need(len(rows) == 52 and len({r["path"] for r in rows}) == 52, "Contribution inventory differs")
    for row in rows:
        path = row["path"]
        data = regular(project, path).read_bytes()
        need(bt[path] == pt[path] and bt[path]["mode"] == "100644" and
             bt[path]["kind"] == "blob" and bt[path]["blob"] == row["blob"] and sha(data) == row["sha256"],
             "Contribution source differs from proof: " + path)
        if path in mt:
            need(mt[path] == bt[path], "A consumed main source changed: do not overwrite " + path)
    need(all(p not in mt and bt[p] == pt[p] and bt[p]["mode"] == "100644" for p in DOCS),
         "Document additions already exist or differ from proof")
    additions = {r["path"] for r in rows if r["path"] not in mt} | DOCS
    need(set(bt) - set(mt) == additions and not set(mt) - set(bt) and
         all(bt[p] == row for p, row in mt.items()),
         "Source-integration base changed a peer file, claim, status, or unreviewed path")
    milestones = unique_json(regular(latest, "blueprint/milestones.json").read_bytes())
    node = next(n for n in milestones["nodes"] if n["id"] == ACTION)
    audit_path = "blueprint/" + milestones["meta"]["sourceAudit"]
    need(relative(audit_path).parts[0] == "blueprint", "Source audit must remain in blueprint")
    audit = unique_json(regular(latest, audit_path).read_bytes())
    live_counts = dict(collections.Counter(n["status"] for n in milestones["nodes"]))
    return project, node, audit["activeContracts"][ACTION], audit["statusCounts"], live_counts, additions


def mathematical_preview(plan, node, original_contract, old_audit_counts, live_counts):
    omitted = {"baselineTracked", "baselineUntrackedSha256", "originalSourceHashes", "originalReviewFiles"}
    public = {k: v for k, v in plan.items() if k not in omitted}
    public["originalAction"] = node
    public["originalSourceReview"] = original_contract
    public["originalAuditStatusCounts"] = old_audit_counts
    public["originalLiveStatusCounts"] = live_counts
    public["largeMapIdentities"] = {
        k: {"entries": len(plan[k]), "sha256": sha(json_bytes(plan[k]))} for k in omitted}
    return public


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("preview", "stage"))
    parser.add_argument("--pin", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    args = parser.parse_args()
    pin_raw = args.pin.read_bytes()
    pin = unique_json(pin_raw)
    need(pin["schema"] == "coherent-broken-collar-hosted-integration-pin/v1" and pin["mode"] == args.mode,
         "Wrong explicit integration pin/mode")
    for key in ("proof_commit", "latest_main_commit", "source_base_commit"):
        commit(pin[key], key)
    for key in ("driver_sha256", "source_manifest_sha256"):
        digest(pin[key], key)
    self_sha = sha(pathlib.Path(__file__).read_bytes())
    need(pin["driver_sha256"] == self_sha, "Transport source was not the independently reviewed source")
    need(os.environ.get("GITHUB_REPOSITORY") == REPO, "Hosted repository scope differs")
    need(not args.work.exists() and not args.work.is_symlink(), "Work directory must be new")
    work = args.work.absolute()
    work.mkdir(parents=True)
    results = work / "results"
    results.mkdir()
    write(results, "integration-pin.json", pin_raw)
    provider = Provider()
    checker_files, acceptance, checker_log = accepted_reports(provider, pin["checker_artifact"], pin["proof_commit"])
    for name, raw in checker_files.items():
        write(results, "checker-reports/" + name, raw)
    write(results, "transport/checker-job.log", checker_log)
    project, node, original_contract, old_counts, live_counts, additions = source_base(provider, pin, work)
    write(results, "latest-main-node.json", json_bytes(node))
    preparer = work / "prepare_integration.py"
    preparer.write_bytes(provider.file(PREPARER_COMMIT, PREPARER_PATH, PREPARER_SHA))
    common = ["--checkout", project, "--base-commit", pin["source_base_commit"],
              "--proof-commit", pin["proof_commit"], "--node", results / "latest-main-node.json",
              "--receipt", results / "checker-reports/acceptance-result.json",
              "--project-inventory", results / "checker-reports/authenticated-project-closure.json",
              "--source-manifest", project / MANIFEST]
    output = work / ("preparer-" + args.mode)
    environment = dict(child_environment(), PYTHONDONTWRITEBYTECODE="1")
    if args.mode == "preview":
        command(["python3", preparer, "preview", *common, "--out", output],
                log=results / "preparer-preview.log", env=environment)
        proposal = regular(output, "proposal.json").read_bytes()
        write(results, "proposal.json", proposal)
        plan = unique_json(proposal)
        maths = mathematical_preview(plan, node, original_contract, old_counts, live_counts)
        write(results, "mathematical-preview.json", json_bytes(maths))
        before = json_bytes({"action": node, "sourceReview": original_contract}).decode().splitlines(True)
        after = json_bytes({"action": plan["proposedAction"], "sourceReview": plan["proposedSourceReview"]}).decode().splitlines(True)
        write(results, "before-after.diff", "".join(difflib.unified_diff(
            before, after, fromfile="latest-main", tofile="proposed-only")).encode())
        write(results, "transport/provider-records.json", json_bytes(provider.records))
        files = {p.relative_to(results).as_posix(): sha(p.read_bytes()) for p in results.rglob("*") if p.is_file()}
        need(set(files) == PREVIEW_FILES - {"preview-report.json"}, "Preview output inventory differs")
        report = {"schema": "coherent-broken-collar-hosted-preview/v1",
                  "state": "preview-only-no-status-change", "driver_sha256": self_sha,
                  "preparer_sha256": PREPARER_SHA, "pin_sha256": sha(pin_raw),
                  "proof_commit": pin["proof_commit"], "source_base_commit": pin["source_base_commit"],
                  "latest_main_commit": pin["latest_main_commit"], "proposal_sha256": sha(proposal),
                  "checker_artifact": pin["checker_artifact"], "base_additions": sorted(additions),
                  "files": files}
        write(results, "preview-report.json", json_bytes(report))
        print("FULL_MATHEMATICAL_PREVIEW " + json.dumps(maths, ensure_ascii=False, sort_keys=True))
        print("FULL_BEFORE_AFTER_DIFF\n" + regular(results, "before-after.diff").read_text())
        print("PREVIEW_IDENTITIES " + json.dumps(
            {**report, "preview_report_sha256": sha(json_bytes(report))}, sort_keys=True))
        return
    preview_raw, preview_log = artifact_bytes(provider, pin["preview_artifact"], "preview")
    preview = unzip_exact(preview_raw, PREVIEW_FILES)
    preview_report = unique_json(preview["preview-report.json"])
    digest(pin["preview_artifact"]["preview_report_sha256"], "raw preview report")
    digest(pin["preview_artifact"]["proposal_sha256"], "full raw proposal")
    need(sha(preview["preview-report.json"]) == pin["preview_artifact"]["preview_report_sha256"] and
         sha(preview["proposal.json"]) == pin["preview_artifact"]["proposal_sha256"],
         "The independently reviewed preview bytes differ")
    need(preview_report["schema"] == "coherent-broken-collar-hosted-preview/v1" and
         preview_report["state"] == "preview-only-no-status-change" and
         preview_report["driver_sha256"] == self_sha and preview_report["preparer_sha256"] == PREPARER_SHA and
         preview_report["proposal_sha256"] == sha(preview["proposal.json"]) and
         preview_report["pin_sha256"] == sha(preview["integration-pin.json"]) and
         preview_report["checker_artifact"] == pin["checker_artifact"] and
         set(preview_report["files"]) == PREVIEW_FILES - {"preview-report.json"} and
         all(sha(preview[n]) == h for n, h in preview_report["files"].items()),
         "Authenticated preview inventory/identity differs")
    for key in ("source_base_commit", "latest_main_commit", "proof_commit"):
        need(preview_report[key] == pin[key], "Source/base/main changed after preview")
    need(all(preview["checker-reports/" + n] == checker_files[n] for n in CHECKER_FILES) and
         preview["latest-main-node.json"] == regular(results, "latest-main-node.json").read_bytes(),
         "Acceptance or latest-main node changed after preview")
    for name, raw in preview.items():
        write(results, "accepted-preview/" + name, raw)
    write(results, "transport/preview-job.log", preview_log)
    review_pin = pin["action_review"]
    action_raw = provider.file(review_pin["commit"], review_pin["path"], review_pin["sha256"])
    write(results, "independent-action-review.json", action_raw)
    # ad16 checks the actual independent review and recomputes the ENTIRE proposal byte-for-byte.
    command(["python3", preparer, "stage", *common, "--out", output,
             "--proposal", results / "accepted-preview/proposal.json",
             "--independent-acceptance", results / "independent-action-review.json"],
            log=results / "preparer-stage.log", env=environment)
    transaction_raw = regular(output, "transaction.json").read_bytes()
    transaction = unique_json(transaction_raw)
    plan = transaction["plan"]
    expected = {"blueprint/milestones.json", "blueprint/atomic/catalogue.json",
                plan["sourceAuditPath"], *plan["destinations"].values()}
    need(len(expected) == 7 and set(transaction["stagedSha256"]) == expected,
         "Stage escaped the exact seven-file transaction")
    for name, expected_sha in transaction["stagedSha256"].items():
        raw = regular(output / "staged", name).read_bytes()
        need(sha(raw) == expected_sha, "Staged file hash differs")
        target = regular(project, name, False)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        write(results, "staged/" + name, raw)
    write(results, "transaction.json", transaction_raw)
    command(["python3", "blueprint/build.py"], cwd=project, log=results / "blueprint-build.log", env=environment)
    changed = set(git(project, "diff", "--name-only").decode().splitlines()) | set(
        git(project, "ls-files", "--others", "--exclude-standard").decode().splitlines())
    need(expected <= changed <= expected | RENDERED, "Builder/application changed an unreviewed path")
    git(project, "add", "--", *sorted(expected | RENDERED))
    need(set(git(project, "diff", "--cached", "--name-only").decode().splitlines()) == changed,
         "Staged Git scope differs")
    git(project, "-c", "core.hooksPath=/dev/null", "-c", "user.name=github-actions[bot]",
        "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
        "commit", "--quiet", "-m", "Stage independently reviewed native broken collars for review")
    candidate = git(project, "rev-parse", "HEAD").decode().strip()
    need(not git(project, "status", "--porcelain", "--untracked-files=all").strip(),
         "Candidate checkout is not clean")
    command(["python3", preparer, "verify-final", "--checkout", project,
             "--transaction", output / "transaction.json"], log=results / "verify-final.log", env=environment)
    verified = unique_json(regular(results, "verify-final.log").read_bytes())
    need(verified["state"] == "verified-applied-scoped-transaction" and
         verified["transactionSha256"] == sha(transaction_raw) and verified["currentHead"] == candidate,
         "Actual final verifier did not accept this exact candidate")
    current_main(provider, pin["latest_main_commit"])
    run_id, attempt = os.environ.get("GITHUB_RUN_ID", ""), os.environ.get("GITHUB_RUN_ATTEMPT", "")
    need(re.fullmatch(r"[1-9][0-9]*", run_id) and re.fullmatch(r"[1-9][0-9]*", attempt),
         "Actual hosted run/attempt required for the fresh candidate name")
    branch = "codex/coherent-broken-collar-candidate-6f8b-" + pin["proof_commit"][:12] + "-" + run_id + "-" + attempt
    need(re.fullmatch(r"codex/coherent-broken-collar-candidate-6f8b-[0-9a-f]{12}-[1-9][0-9]*-[1-9][0-9]*", branch),
         "Candidate branch escaped the single allowed prefix")
    try:
        provider.get("/git/ref/heads/" + urllib.parse.quote(branch, safe="/"))
    except urllib.error.HTTPError as error:
        need(error.code == 404, "Candidate absence check failed")
    else:
        raise ValueError("Candidate branch already exists; never update it")
    # The empty expected head is the ATOMIC nonexistence lease. No branch name is supplied by the pin.
    push_env = git_credentials(provider.token)
    command(["git", "-C", project, "push",
             "--force-with-lease=refs/heads/" + branch + ":",
             "https://github.com/" + REPO + ".git",
             candidate + ":refs/heads/" + branch], env=push_env, log=results / "candidate-push.log")
    need(provider.get("/git/ref/heads/" + urllib.parse.quote(branch, safe="/"))["object"]["sha"] == candidate,
         "Published candidate ref differs")
    write(results, "transport/provider-records.json", json_bytes(provider.records))
    report = {"schema": "coherent-broken-collar-hosted-candidate/v1",
              "state": "verified-new-review-candidate-only-no-merge", "candidate_branch": branch,
              "candidate_commit": candidate, "source_base_commit": pin["source_base_commit"],
              "latest_main_commit": pin["latest_main_commit"], "proof_commit": pin["proof_commit"],
              "driver_sha256": self_sha, "preparer_sha256": PREPARER_SHA, "pin_sha256": sha(pin_raw),
              "proposal_sha256": sha(preview["proposal.json"]), "transaction_sha256": sha(transaction_raw),
              "action_review_sha256": sha(action_raw), "checker_acceptance_sha256": sha(checker_files["acceptance-result.json"]),
              "verified_final_sha256": sha(regular(results, "verify-final.log").read_bytes()),
              "changed_paths": sorted(changed),
              "files": {p.relative_to(results).as_posix(): sha(p.read_bytes()) for p in results.rglob("*") if p.is_file()}}
    write(results, "candidate-report.json", json_bytes(report))
    print("CANDIDATE_IDENTITIES " + json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print("HOSTED_COLLAR_INTEGRATION_REJECTED: " + str(error), file=sys.stderr)
        raise
