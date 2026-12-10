#!/usr/bin/env python3
"""Collect one original successful GitHub job log as data; never execute its contents.

The controller must be a direct child of BASE on CONTROLLER_BRANCH. The separate
precreated DATA_BRANCH must still equal BASE. The data commit has BASE as its sole
parent and adds only PREFIX. No branch is created by this program.
"""
import base64
import hashlib
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

REPO = "gexahedron/unit-vector-flows-lean"
REPO_ID = 1477884363
REPO_NODE = "R_kgDOWBa5yw"
API = "https://api.github.com"
RP = "/repos/" + REPO
BASE = "e217512d9255978ad13acc6f20daae113f12a71a"
BASE_TREE = "bb74c41c20efeb079184eb0b20189adc2921bc45"
CONTROLLER_BRANCH = "codex/continuation-verifier-log-collector-0b33"
DATA_BRANCH = "codex/continuation-verifier-log-data-0b33-48450063674"
DATA_REF = "refs/heads/" + DATA_BRANCH
WORKFLOW = ".github/workflows/continuation-verifier-log-collect-0b33.yml"
SCRIPT = "tools/lean/continuation_verifier_log_collect_0b33.py"
PREFIX = ("blueprint/evidence/continuation-physical-phase-20261209-0b33/"
          "hosted-verifier-log-48450063674-20261210")
TARGET_RUN = 48450063674
TARGET_ATTEMPT = 1
TARGET_JOB = 148823697410
TARGET_SOURCE = "b47a1d8cb6bc4cdcdc21f2cdc3c4e8c068751fa8"
TARGET_TREE = "36a3302ea27633321cfc9a8c82c53b32bb313083"
TARGET_WORKFLOW_ID = 447675897
TARGET_WORKFLOW = ".github/workflows/continuation-phase-artifact-verify-0b33.yml"
TARGET_BRANCH = "codex/continuation-phase-artifact-verify-0b33"
TARGET_JOB_NAME = "verify-original-artifact"
TARGET_STEPS = (
    (1, "Set up job"),
    (2, "Read only the reviewed verifier and explicit producer pins"),
    (3, "Verify actual checkout and explicit pins"),
    (4, "Verify original bytes and expose complete bound transcripts and source graph"),
    (8, "Post Read only the reviewed verifier and explicit producer pins"),
    (9, "Complete job"),
)
PART_BYTES = 65536
MAX_LOG_BYTES = 256 * 1024 * 1024
MAX_JSON_BYTES = 8 * 1024 * 1024
MAX_DATA_FILE_BYTES = 4 * 1024 * 1024
MAX_POST_BYTES = 4 * 1024 * 1024
TREE_BATCH_FILES = 16
MAX_REDIRECTS = 5
REQUEST_SECONDS = 25
TOTAL_SECONDS = 1500
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
OUTPUT_NAME = re.compile(
    r"(identity/[a-z0-9-]+\.json|job\.log\.parts/[0-9]{4}\.b64|"
    r"manifest\.json|README\.md)\Z"
)


class Refuse(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Refuse(message)


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Collector:
    def __init__(self):
        self.deadline = time.monotonic() + TOTAL_SECONDS
        self.token = os.environ.get("GH_TOKEN", "")
        need(bool(self.token), "GH_TOKEN is required")
        self.opener = urllib.request.build_opener(
            urllib.request.ProxyHandler({}), NoRedirect()
        )
        self.files = {}
        self.identities = {}
        self.own_run_id = None
        self.own_sha = None
        self.last_write = 0.0
        self.write_count = 0

    def budget(self):
        need(time.monotonic() < self.deadline, "Collector wall-clock bound reached")

    def read_bounded(self, response, limit):
        size = response.headers.get("Content-Length")
        if size is not None:
            need(size.isdigit() and int(size) <= limit, "Response size bound rejected")
        chunks, count = [], 0
        while True:
            self.budget()
            piece = response.read(min(65536, limit + 1 - count))
            if not piece:
                break
            count += len(piece)
            need(count <= limit, "Response exceeded byte bound")
            chunks.append(piece)
        if size is not None:
            need(count == int(size), "Response truncated before Content-Length")
        return b"".join(chunks)

    def json_request(self, method, route, payload=None, missing_ok=False):
        self.budget()
        need(route == "/graphql" or route == RP or route.startswith(RP + "/"),
             "API repository route rejected")
        need("://" not in route and "\n" not in route and "\r" not in route,
             "API route rejected")
        if method == "POST":
            need(route in (RP + "/git/trees", RP + "/git/commits", "/graphql"),
                 "Mutation route rejected")
        else:
            need(method == "GET" and payload is None, "HTTP method rejected")
        data = None if payload is None else json.dumps(payload).encode("utf-8")
        if data is not None:
            need(len(data) <= MAX_POST_BYTES, "API request byte bound reached")
            need(self.write_count < 280, "API write-count bound reached")
            delay = 1.1 - (time.monotonic() - self.last_write)
            if delay > 0:
                time.sleep(delay)
            self.budget()
            self.last_write = time.monotonic()
            self.write_count += 1
        headers = {
            "Accept": "application/vnd.github+json",
            "Accept-Encoding": "identity",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "continuation-verifier-log-collector-0b33",
            "Authorization": "Bearer " + self.token,
        }
        if data is not None:
            headers["Content-Type"] = "application/json"
        request = urllib.request.Request(API + route, data=data, headers=headers,
                                         method=method)
        try:
            with self.opener.open(request, timeout=REQUEST_SECONDS) as response:
                need(response.status in (200, 201), "Unexpected API status")
                raw = self.read_bounded(response, MAX_JSON_BYTES)
        except urllib.error.HTTPError as error:
            code = error.code
            error.close()
            if missing_ok and code == 404:
                return None, None
            raise Refuse("GitHub API request failed with HTTP " + str(code)) from None
        except (urllib.error.URLError, TimeoutError, OSError):
            raise Refuse("GitHub API transport failed") from None
        try:
            return json.loads(raw), raw
        except (ValueError, UnicodeError):
            raise Refuse("Invalid API JSON") from None

    def snapshot(self, label, route):
        need(re.fullmatch(r"[a-z0-9-]+", label) is not None, "Snapshot name rejected")
        value, raw = self.json_request("GET", route)
        self.add_file("identity/" + label + ".json", raw)
        self.identities[label] = {
            "api_route": route, "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(), "git_blob": git_blob(raw),
        }
        return value

    def add_file(self, name, raw):
        need(OUTPUT_NAME.fullmatch(name) is not None, "Output path rejected")
        need(name not in self.files, "Duplicate output path")
        need(isinstance(raw, bytes), "Output must be raw bytes")
        need(len(raw) <= MAX_DATA_FILE_BYTES, "Individual data file bound reached")
        self.files[name] = raw

    @staticmethod
    def check_repository(value):
        need(value.get("id") == REPO_ID and value.get("node_id") == REPO_NODE
             and value.get("full_name") == REPO, "Repository identity mismatch")

    def validate_controller(self):
        env = os.environ
        need(len(sys.argv) == 1, "Arguments are not accepted")
        need(env.get("GITHUB_ACTIONS") == "true", "Actual GitHub Actions is required")
        need(env.get("GITHUB_SERVER_URL") == "https://github.com"
             and env.get("GITHUB_API_URL") == API, "GitHub service mismatch")
        need(env.get("GITHUB_REPOSITORY") == REPO
             and env.get("GITHUB_REPOSITORY_ID") == str(REPO_ID),
             "Controller repository mismatch")
        need(env.get("GITHUB_REF") == "refs/heads/" + CONTROLLER_BRANCH,
             "Controller ref mismatch")
        need(env.get("GITHUB_WORKFLOW_REF") ==
             REPO + "/" + WORKFLOW + "@refs/heads/" + CONTROLLER_BRANCH,
             "Controller workflow reference mismatch")
        need(env.get("GITHUB_JOB") == "collect-original-log",
             "Controller job identity mismatch")
        need(env.get("GITHUB_EVENT_NAME") in ("push", "workflow_dispatch"),
             "Controller event rejected")
        need(env.get("GITHUB_RUN_ATTEMPT") == "1", "Controller rerun rejected")
        run_text, self.own_sha = env.get("GITHUB_RUN_ID", ""), env.get("GITHUB_SHA", "")
        need(run_text.isdigit() and int(run_text) > 0
             and HEX40.fullmatch(self.own_sha) is not None, "Controller IDs rejected")
        self.own_run_id = int(run_text)
        self.check_repository(self.snapshot("repository", RP))
        run = self.snapshot("collector-run", RP + "/actions/runs/" + run_text)
        need(run.get("id") == self.own_run_id and run.get("run_attempt") == 1
             and run.get("head_sha") == self.own_sha
             and run.get("head_branch") == CONTROLLER_BRANCH
             and run.get("path") == WORKFLOW
             and run.get("event") == env["GITHUB_EVENT_NAME"]
             and run.get("status") == "in_progress"
             and run.get("repository", {}).get("id") == REPO_ID
             and run.get("head_repository", {}).get("id") == REPO_ID,
             "Actual controller run does not match environment")
        workflow_id = run.get("workflow_id")
        need(isinstance(workflow_id, int) and workflow_id > 0,
             "Controller workflow ID rejected")
        workflow = self.snapshot("collector-workflow",
                                 RP + "/actions/workflows/" + str(workflow_id))
        need(workflow.get("id") == workflow_id and workflow.get("path") == WORKFLOW,
             "Actual controller workflow mismatch")
        jobs = self.snapshot("collector-jobs",
                             RP + "/actions/runs/" + run_text +
                             "/attempts/1/jobs?per_page=100")
        need(jobs.get("total_count") == 1 and len(jobs.get("jobs", [])) == 1,
             "Unexpected controller job inventory")
        job = jobs["jobs"][0]
        need(job.get("name") == "collect-original-log"
             and job.get("run_id") == self.own_run_id
             and job.get("run_attempt") == 1
             and job.get("head_sha") == self.own_sha
             and job.get("status") == "in_progress",
             "Actual controller job mismatch")
        commit = self.snapshot("collector-commit", RP + "/git/commits/" + self.own_sha)
        need(commit.get("sha") == self.own_sha
             and [p.get("sha") for p in commit.get("parents", [])] == [BASE],
             "Controller must be a direct child of the pinned integration")
        ref = self.snapshot("collector-ref",
                            RP + "/git/ref/heads/" + CONTROLLER_BRANCH)
        need(ref.get("ref") == "refs/heads/" + CONTROLLER_BRANCH
             and ref.get("object", {}).get("sha") == self.own_sha,
             "Controller ref changed")
        base = self.snapshot("data-base-commit", RP + "/git/commits/" + BASE)
        need(base.get("sha") == BASE and base.get("tree", {}).get("sha") == BASE_TREE,
             "Pinned data base mismatch")
        self.check_data_ref("data-ref-before")
        exists, _ = self.json_request(
            "GET", RP + "/contents/" + PREFIX + "?ref=" + BASE, missing_ok=True
        )
        need(exists is None, "Unique evidence prefix already exists in base")

    def check_data_ref(self, label=None):
        route = RP + "/git/ref/heads/" + DATA_BRANCH
        value = self.snapshot(label, route) if label else self.json_request("GET", route)[0]
        need(value.get("ref") == DATA_REF
             and value.get("object", {}).get("type") == "commit"
             and value.get("object", {}).get("sha") == BASE,
             "Data branch must be precreated and remain at the pinned base")

    @staticmethod
    def check_original_run(run):
        need(run.get("id") == TARGET_RUN and run.get("run_attempt") == TARGET_ATTEMPT
             and run.get("head_sha") == TARGET_SOURCE
             and run.get("head_branch") == TARGET_BRANCH
             and run.get("workflow_id") == TARGET_WORKFLOW_ID
             and run.get("path") == TARGET_WORKFLOW
             and run.get("event") == "push"
             and run.get("status") == "completed" and run.get("conclusion") == "success"
             and run.get("repository", {}).get("id") == REPO_ID
             and run.get("head_repository", {}).get("id") == REPO_ID,
             "Original successful run identity mismatch")

    @staticmethod
    def check_original_job(job):
        need(job.get("id") == TARGET_JOB and job.get("run_id") == TARGET_RUN
             and job.get("run_attempt") == TARGET_ATTEMPT
             and job.get("name") == TARGET_JOB_NAME
             and job.get("head_sha") == TARGET_SOURCE
             and job.get("head_branch") == TARGET_BRANCH
             and job.get("status") == "completed" and job.get("conclusion") == "success"
             and job.get("started_at") == "2026-12-10T01:53:24Z"
             and job.get("completed_at") == "2026-12-10T01:56:42Z",
             "Original successful job identity mismatch")
        steps = job.get("steps", [])
        need([(s.get("number"), s.get("name")) for s in steps] == list(TARGET_STEPS),
             "Original step inventory mismatch")
        need(all(s.get("status") == "completed" and s.get("conclusion") == "success"
                 for s in steps), "Original step did not succeed")
        verification = steps[3]
        need(verification.get("started_at") == "2026-12-10T01:53:27Z"
             and verification.get("completed_at") == "2026-12-10T01:56:40Z",
             "Original verification-step timing mismatch")

    def validate_original(self):
        run_route = RP + "/actions/runs/" + str(TARGET_RUN)
        self.check_original_run(self.snapshot("original-run", run_route))
        self.check_original_run(self.snapshot(
            "original-attempt", run_route + "/attempts/" + str(TARGET_ATTEMPT)
        ))
        self.check_original_job(self.snapshot(
            "original-job", RP + "/actions/jobs/" + str(TARGET_JOB)
        ))
        workflow = self.snapshot("original-workflow",
                                 RP + "/actions/workflows/" + str(TARGET_WORKFLOW_ID))
        need(workflow.get("id") == TARGET_WORKFLOW_ID
             and workflow.get("path") == TARGET_WORKFLOW, "Original workflow mismatch")
        commit = self.snapshot("original-source", RP + "/git/commits/" + TARGET_SOURCE)
        need(commit.get("sha") == TARGET_SOURCE
             and commit.get("tree", {}).get("sha") == TARGET_TREE,
             "Original verifier source tree mismatch")

    @staticmethod
    def check_log_url(url, first):
        need(len(url) <= 8192 and not any(ord(c) < 32 or ord(c) == 127 for c in url),
             "Log redirect URL rejected")
        try:
            parsed = urllib.parse.urlsplit(url)
            port = parsed.port
        except ValueError:
            raise Refuse("Log redirect URL rejected") from None
        need(parsed.scheme == "https" and port in (None, 443)
             and parsed.username is None and parsed.password is None
             and not parsed.fragment, "Only credential-free HTTPS log URLs are allowed")
        host = parsed.hostname or ""
        if first:
            need(url == API + RP + "/actions/jobs/" + str(TARGET_JOB) + "/logs",
                 "Initial log route mismatch")
        else:
            allowed = (re.fullmatch(r"[a-z0-9-]+\.blob\.core\.windows\.net", host)
                       or re.fullmatch(r"[a-z0-9.-]+\.actions\.githubusercontent\.com", host))
            need(bool(allowed), "Log redirect host is not allowed")
        return host

    def download_log(self):
        url = API + RP + "/actions/jobs/" + str(TARGET_JOB) + "/logs"
        for hop in range(MAX_REDIRECTS + 1):
            self.budget()
            host = self.check_log_url(url, first=(hop == 0))
            headers = {
                "Accept": ("application/vnd.github+json" if hop == 0
                           else "application/octet-stream"),
                "Accept-Encoding": "identity",
                "User-Agent": "continuation-verifier-log-collector-0b33",
            }
            if hop == 0:
                headers["Authorization"] = "Bearer " + self.token
                headers["X-GitHub-Api-Version"] = "2022-11-28"
            request = urllib.request.Request(url, headers=headers, method="GET")
            try:
                with self.opener.open(request, timeout=REQUEST_SECONDS) as response:
                    need(response.status == 200, "Unexpected job-log status")
                    need(response.headers.get("Content-Encoding", "identity") == "identity",
                         "Compressed transport is not accepted")
                    content_type = response.headers.get("Content-Type", "").split(";")[0].lower()
                    need(content_type in ("text/plain", "application/octet-stream"),
                         "Unexpected job-log media type")
                    raw = self.read_bounded(response, MAX_LOG_BYTES)
                    need(bool(raw) and not raw.startswith((b"PK\x03\x04", b"\x1f\x8b")),
                         "Expected a nonempty plain job log, not an archive")
                    return raw, {"redirects": hop, "final_host": host,
                                 "content_type": content_type}
            except urllib.error.HTTPError as error:
                code, location = error.code, error.headers.get("Location")
                error.close()
                if code in (301, 302, 303, 307, 308) and location:
                    need(hop < MAX_REDIRECTS, "Log redirect bound reached")
                    url = urllib.parse.urljoin(url, location)
                    continue
                raise Refuse("Job-log request failed with HTTP " + str(code)) from None
            except (urllib.error.URLError, TimeoutError, OSError):
                raise Refuse("Job-log transport failed") from None
        raise Refuse("Log redirect bound reached")

    def publish(self, raw, transport):
        self.check_original_run(self.snapshot(
            "original-run-after-download", RP + "/actions/runs/" + str(TARGET_RUN)
        ))
        self.check_original_job(self.snapshot(
            "original-job-after-download", RP + "/actions/jobs/" + str(TARGET_JOB)
        ))
        self.check_data_ref("data-ref-after-download")
        parts = []
        for index, offset in enumerate(range(0, len(raw), PART_BYTES)):
            piece = raw[offset:offset + PART_BYTES]
            name = "job.log.parts/" + str(index).zfill(4) + ".b64"
            encoded = base64.b64encode(piece)
            self.add_file(name, encoded)
            parts.append({
                "index": index, "path": name, "byte_offset": offset,
                "raw_bytes": len(piece), "raw_sha256": hashlib.sha256(piece).hexdigest(),
                "raw_git_blob": git_blob(piece), "encoding": "ASCII base64; decode once",
                "text_bytes": len(encoded),
                "text_sha256": hashlib.sha256(encoded).hexdigest(),
                "git_blob": git_blob(encoded),
            })
        manifest = {
            "schema": "original-verifier-job-log-data-only-v1",
            "source": {"repository": REPO, "run_id": TARGET_RUN, "attempt": TARGET_ATTEMPT,
                       "job_id": TARGET_JOB, "source_commit": TARGET_SOURCE,
                       "source_tree": TARGET_TREE, "workflow_id": TARGET_WORKFLOW_ID,
                       "workflow_path": TARGET_WORKFLOW, "event": "push"},
            "collector": {"run_id": self.own_run_id, "source_commit": self.own_sha,
                          "workflow_path": WORKFLOW, "data_base": BASE,
                          "data_ref": DATA_REF},
            "complete_raw_log": {"bytes": len(raw),
                "sha256": hashlib.sha256(raw).hexdigest(), "git_blob": git_blob(raw),
                "utf8_bom_present": raw.startswith(b"\xef\xbb\xbf"),
                "leading_bytes_hex": raw[:16].hex()},
            "part_bytes": PART_BYTES, "part_count": len(parts), "parts": parts,
            "transport": transport, "identity_snapshots": self.identities,
            "reconstruction": ("Read each part as ASCII text in increasing index order, "
                "verify its text size/SHA256/Git blob, base64-decode exactly once, "
                "verify raw size/SHA256/Git blob, and concatenate raw bytes without "
                "separators, trimming, decoding, BOM removal or newline conversion."),
            "scope": ("Original log preservation only. No original archive, source, "
                      "or log content was executed; no verifier or acceptance "
                      "decision is performed by this collector."),
        }
        self.add_file("manifest.json", json_bytes(manifest))
        self.add_file("README.md", (
            "# Original verifier job log: data only\n\n"
            "This packet preserves the official API bytes for run 48450063674, "
            "attempt 1, job 148823697410. The fixed original successful identity "
            "was validated before download and again before publication.\n\n"
            "The ASCII .b64 files encode fixed 65,536-byte raw chunks (the last "
            "may be shorter). Follow manifest.json in index order and decode "
            "each file exactly once. Verify all text/raw/full sizes and hashes. "
            "Preserve every original byte, including any BOM.\n\n"
            "identity/ contains the exact bounded API response bytes used for "
            "identity checks. These records and the log remain data. No archive "
            "was downloaded, no original source or verifier was executed, and "
            "no mathematical or artifact-acceptance status is asserted here.\n"
        ).encode("utf-8"))
        need(len(parts) <= 4096, "Part count exceeded bound")
        # UTF-8 tree content writes batch ASCII chunks, avoiding one API write
        # per chunk. No intermediate commits or refs are created.
        tree_sha = BASE_TREE
        batch, batch_bytes = [], 0
        saved = 0
        for name, content in sorted(self.files.items()):
            need(OUTPUT_NAME.fullmatch(name) is not None, "Publication path rejected")
            text = content.decode("utf-8")
            need(text.encode("utf-8") == content, "Data text roundtrip mismatch")
            entry = {"path": PREFIX + "/" + name, "mode": "100644",
                     "type": "blob", "content": text}
            entry_bytes = len(json.dumps(entry).encode("utf-8"))
            if batch and (len(batch) >= TREE_BATCH_FILES or
                          batch_bytes + entry_bytes > 3 * 1024 * 1024):
                tree_sha = self.write_tree_batch(tree_sha, batch)
                saved += len(batch)
                print("Saved", saved, "bounded data files", flush=True)
                batch, batch_bytes = [], 0
            batch.append(entry)
            batch_bytes += entry_bytes
        if batch:
            tree_sha = self.write_tree_batch(tree_sha, batch)
            saved += len(batch)
        need(saved == len(self.files), "Data file publication count mismatch")
        self.check_data_ref()
        commit, _ = self.json_request("POST", RP + "/git/commits", {
            "message": "Preserve original verifier job 148823697410 log (data only)",
            "tree": tree_sha, "parents": [BASE],
        })
        need(HEX40.fullmatch(commit.get("sha", "")) is not None
             and commit.get("tree", {}).get("sha") == tree_sha
             and [p.get("sha") for p in commit.get("parents", [])] == [BASE],
             "Data commit ancestry mismatch")
        self.check_data_ref()
        query = ("mutation($input: UpdateRefsInput!) { "
                 "updateRefs(input: $input) { clientMutationId } }")
        result, _ = self.json_request("POST", "/graphql", {
            "query": query,
            "variables": {"input": {
                "repositoryId": REPO_NODE,
                "clientMutationId": "phase-verifier-log-48450063674",
                "refUpdates": [{"name": DATA_REF, "beforeOid": BASE,
                                "afterOid": commit["sha"], "force": False}],
            }},
        })
        need(not result.get("errors") and result.get("data", {}).get("updateRefs") is not None,
             "Atomic nonforce data-ref lease update rejected")
        actual, _ = self.json_request("GET", RP + "/git/ref/heads/" + DATA_BRANCH)
        need(actual.get("object", {}).get("sha") == commit["sha"],
             "Published data-ref readback mismatch")
        print(json.dumps({
            "status": "original-log-preserved-data-only",
            "data_ref": DATA_REF, "data_commit": commit["sha"],
            "data_tree": tree_sha, "data_parent": BASE, "evidence_prefix": PREFIX,
            "original_run": TARGET_RUN, "original_attempt": TARGET_ATTEMPT,
            "original_job": TARGET_JOB, "original_source": TARGET_SOURCE,
            "raw_bytes": len(raw), "raw_sha256": hashlib.sha256(raw).hexdigest(),
            "raw_git_blob": git_blob(raw), "parts": len(parts),
        }, sort_keys=True), flush=True)

    def write_tree_batch(self, previous, entries):
        need(HEX40.fullmatch(previous) is not None, "Invalid preceding data tree")
        need(0 < len(entries) <= TREE_BATCH_FILES, "Tree batch count rejected")
        need(all(e.get("path", "").startswith(PREFIX + "/")
                 and e.get("mode") == "100644" and e.get("type") == "blob"
                 and "sha" not in e for e in entries), "Tree batch scope rejected")
        tree, _ = self.json_request("POST", RP + "/git/trees",
                                   {"base_tree": previous, "tree": entries})
        need(HEX40.fullmatch(tree.get("sha", "")) is not None, "Invalid data tree")
        return tree["sha"]

    def run(self):
        self.validate_controller()
        self.validate_original()
        raw, transport = self.download_log()
        self.publish(raw, transport)


if __name__ == "__main__":
    try:
        Collector().run()
    except Refuse as error:
        print("Collector refused: " + str(error), file=sys.stderr)
        sys.exit(1)
    except Exception as error:
        # Do not print exception values: HTTP exceptions may contain signed URLs.
        print("Collector failed (" + type(error).__name__ + ")", file=sys.stderr)
        sys.exit(1)
