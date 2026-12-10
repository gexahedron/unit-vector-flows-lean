#!/usr/bin/env python3
"""Preserve one authenticated receiver packet on its own unchanged branch."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/homotopy-end-breaking-preglue-20261210-158e49"
HELPER = "tools/lean/homotopy_end_preglue_archive_158e49.py"
WORKFLOW = ".github/workflows/homotopy-end-preglue-archive-158e49.yml"
PREFIX = "docs/validation/homotopy-end-breaking-preglue-158e/hosted-48511475276"
RECEIVER_RUN, RECEIVER_ARTIFACT = 48514895467, 16390016158
RECEIVER_HEAD = "cda7a7237376afe0c9ca91a9e97f84cacd612b05"
RECEIVER_NAME = "homotopy-end-preglue-review-158e49-48514895467-1"
ZIP_BYTES = 9602996
ZIP_SHA = "8b86b5fcfc6b1574c5362f44e20b41289dba8c5e89d97dd67c581b34e543b9f9"
REPORT_SHA = "aaf6e04e0790c7a924046fb3421efe931f1a2ce7cf050c3138e9c31cac1a548e"
PRODUCER_SHA = "848f0727405cac7cb1309d5f0a298968c45b83060e1dd8033a11bcfa52e054f1"
PRODUCER_HEAD = "60d24de987276d04274800fdbd1a5b0e8ecc96b7"
MEMBERS = {
    "report.json", "report.md", "original-artifact.zip",
    "provider/artifact.json", "provider/run.json",
    "provider/donor-artifact.json", "provider/donor-run.json",
    "readable/all-definition-bodies.json", "readable/all-exported-types.json",
    "readable/all-inherited-contracts.json", "readable/all-origin-declarations.json",
    "readable/audit-completion.json", "readable/complete-inventory.json",
    "readable/origin-counts.json", "readable/selected-contracts.md",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def git(*args, env=None):
    result = subprocess.run(["git", "-c", "core.hooksPath=/dev/null", *args],
                            capture_output=True, text=True, env=env)
    require(result.returncode == 0, "Git operation failed: " + result.stderr[:2000])
    return result.stdout.strip()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def api(path, token):
    request = urllib.request.Request("https://api.github.com/repos/" + REPO + path,
                                    headers={"Authorization": "Bearer " + token,
                                             "Accept": "application/vnd.github+json",
                                             "X-GitHub-Api-Version": "2022-11-28"})
    with urllib.request.build_opener(NoRedirect).open(request, timeout=60) as response:
        raw = response.read(1024 * 1024 + 1)
    require(len(raw) <= 1024 * 1024, "Provider response exceeds bound")
    return json.loads(raw), raw


def download(token):
    url = f"https://api.github.com/repos/{REPO}/actions/artifacts/{RECEIVER_ARTIFACT}/zip"
    request = urllib.request.Request(url, headers={"Authorization": "Bearer " + token})
    try:
        response = urllib.request.build_opener(NoRedirect).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code in (301, 302, 303, 307, 308), "Artifact redirect failed")
        location = error.headers.get("Location", "")
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and parsed.hostname and not parsed.username
                and not parsed.password, "Invalid artifact redirect")
        # A separate request carries no GitHub credentials to the signed object URL.
        with urllib.request.urlopen(location, timeout=60) as response:
            raw = response.read(ZIP_BYTES + 1)
    else:
        with response:
            raw = response.read(ZIP_BYTES + 1)
    require(len(raw) == ZIP_BYTES and sha(raw) == ZIP_SHA, "Receiver ZIP differs")
    return raw


def main():
    root = Path.cwd().resolve()
    head = os.environ.get("GITHUB_SHA", "")
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
            and re.fullmatch(r"[0-9a-f]{40}", head), "Wrong hosted source context")
    require(git("rev-parse", "HEAD") == head
            and Path(git("rev-parse", "--show-toplevel")).resolve() == root
            and Path(__file__).resolve() == root / HELPER,
            "Checkout is not the exact activation source")
    require(not git("status", "--porcelain", "--untracked-files=all"),
            "Checkout has pre-existing work")
    require(not git("ls-tree", "-r", "--name-only", "HEAD", "--", PREFIX)
            and not (root / PREFIX).exists(), "Evidence prefix already exists")
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "")
    require(run_id.isdigit() and attempt.isdigit(), "Missing hosted run identity")
    token = os.environ.get("GH_TOKEN", "")
    require(token, "Missing scoped GitHub token")
    current, _ = api("/actions/runs/" + run_id, token)
    require(current["id"] == int(run_id) and current["run_attempt"] == int(attempt)
            and current["head_sha"] == head and current["head_branch"] == BRANCH
            and current["event"] == "push" and current["path"] == WORKFLOW
            and current["repository"]["full_name"] == REPO,
            "Provider does not bind this exact archive workflow")

    def unchanged_remote():
        reference, _ = api("/git/ref/heads/" + BRANCH, token)
        require(reference["ref"] == "refs/heads/" + BRANCH
                and reference["object"]["type"] == "commit"
                and reference["object"]["sha"] == head,
                "Own branch moved since activation; publication stopped")

    unchanged_remote()
    receiver, receiver_raw = api(f"/actions/runs/{RECEIVER_RUN}", token)
    artifact, artifact_raw = api(f"/actions/artifacts/{RECEIVER_ARTIFACT}", token)
    require(receiver["id"] == RECEIVER_RUN and receiver["run_attempt"] == 1
            and receiver["status"] == "completed" and receiver["conclusion"] == "success"
            and receiver["head_sha"] == RECEIVER_HEAD and receiver["head_branch"] == BRANCH
            and receiver["event"] == "push"
            and receiver["path"] == ".github/workflows/homotopy-end-preglue-review-158e49.yml"
            and receiver["repository"]["full_name"] == REPO, "Receiver run differs")
    require(artifact["id"] == RECEIVER_ARTIFACT and artifact["name"] == RECEIVER_NAME
            and artifact["size_in_bytes"] == ZIP_BYTES and artifact["digest"] == "sha256:" + ZIP_SHA
            and artifact["expired"] is False and artifact["workflow_run"]["id"] == RECEIVER_RUN
            and artifact["workflow_run"]["head_sha"] == RECEIVER_HEAD,
            "Receiver artifact metadata differs")
    archive = download(token)
    with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
        entries = zipped.infolist()
        require(len(entries) == len(MEMBERS) and {e.filename for e in entries} == MEMBERS
                and sum(e.file_size for e in entries) < 16 * 1024 * 1024,
                "Receiver archive members differ")
        files = {}
        for entry in entries:
            mode = entry.external_attr >> 16
            require(not entry.is_dir() and not entry.flag_bits & 1
                    and (stat.S_IFMT(mode) in (0, stat.S_IFREG)), "Nonregular ZIP member")
            with zipped.open(entry) as stream:
                raw = stream.read(16 * 1024 * 1024 + 1)
            require(len(raw) == entry.file_size, "Incomplete archive member")
            files[entry.filename] = raw
    require(sha(files["report.json"]) == REPORT_SHA and len(files["report.json"]) == 30385
            and len(files["original-artifact.zip"]) == 9273610
            and sha(files["original-artifact.zip"]) == PRODUCER_SHA,
            "Actual receiver report or embedded producer ZIP differs")
    report = json.loads(files["report.json"])
    require(report["status"] == "evidence-verified-contract-review-required"
            and report["action"] == "continuation-homotopies--end-breaking-preglue"
            and report["receiver_commit"] == RECEIVER_HEAD
            and report["receiver_run_id"] == str(RECEIVER_RUN)
            and report["receiver_run_attempt"] == "1"
            and report["request"]["producer_run_id"] == 48511475276
            and report["request"]["producer_attempt"] == 1
            and report["request"]["producer_head"] == PRODUCER_HEAD
            and report["request"]["artifact_id"] == 16387877244
            and report["request"]["artifact_sha256"] == PRODUCER_SHA,
            "Authenticated report has a different original source/run")

    # Keep one full ZIP. Its exact embedded producer ZIP remains inside it.
    del files["original-artifact.zip"]
    files["receiver-artifact.zip"] = archive
    files["archive-receiver-run.json"] = receiver_raw
    files["archive-receiver-artifact.json"] = artifact_raw
    receipt = {"schema": "homotopy-end-preglue-archive-158e49/v1",
               "status": "authenticated-original-evidence-preserved",
               "activation_commit": head, "archive_run_id": int(run_id),
               "archive_run_attempt": int(attempt), "owned_prefix": PREFIX,
               "receiver_artifact_id": RECEIVER_ARTIFACT, "receiver_zip_sha256": ZIP_SHA,
               "receiver_report_sha256": REPORT_SHA, "embedded_producer_zip_sha256": PRODUCER_SHA,
               "helper_sha256": sha((root / HELPER).read_bytes()),
               "workflow_sha256": sha((root / WORKFLOW).read_bytes()),
               "files": {name: {"bytes": len(raw), "sha256": sha(raw)}
                         for name, raw in sorted(files.items())},
               "acceptance": "Archival only; no packet code executed or mathematical status changed."}
    files["archive-receipt.json"] = (json.dumps(receipt, sort_keys=True, indent=2) + "\n").encode()
    unchanged_remote()
    for name, raw in files.items():
        destination = root / PREFIX / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
    paths = sorted(PREFIX + "/" + name for name in files)
    git("add", "-f", "--", *paths)
    require(git("diff", "--cached", "--name-only").splitlines() == paths
            and all(line.startswith("A\t") for line in git("diff", "--cached", "--name-status").splitlines())
            and not git("diff", "--name-only"), "Staged changes escaped the exact new evidence prefix")
    for name, raw in files.items():
        staged = subprocess.check_output(["git", "cat-file", "blob", ":" + PREFIX + "/" + name])
        require(staged == raw, "Git attributes or filters changed the archived bytes")
    unchanged_remote()
    git("-c", "user.name=github-actions[bot]", "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
        "commit", "-m", "Preserve authenticated homotopy preglue evidence [skip ci]")
    committed = git("rev-parse", "HEAD")
    require(git("rev-list", "--parents", "-n1", "HEAD").split() == [committed, head],
            "Archive commit has a different parent")
    unchanged_remote()
    push_env = os.environ.copy()
    push_env.update({"GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_COUNT": "1",
                     "GIT_CONFIG_KEY_0": "http.https://github.com/.extraheader",
                     "GIT_CONFIG_VALUE_0": "AUTHORIZATION: basic " +
                     base64.b64encode(("x-access-token:" + token).encode()).decode()})
    git("push", "--porcelain", "--no-force", "https://github.com/" + REPO + ".git",
        "HEAD:refs/heads/" + BRANCH, env=push_env)
    published, _ = api("/git/ref/heads/" + BRANCH, token)
    require(published["object"]["sha"] == committed, "Published own-branch head differs")
    result = {"status": "published", "activation_commit": head, "published_commit": committed,
              "owned_prefix": PREFIX, "published_paths": paths,
              "archive_receipt_sha256": sha(files["archive-receipt.json"]),
              "receiver_zip_sha256": ZIP_SHA, "receiver_report_sha256": REPORT_SHA}
    text = json.dumps(result, sort_keys=True, indent=2) + "\n"
    (Path(os.environ["RUNNER_TEMP"]) / "homotopy-archive-158e49.json").write_text(text)
    print(text, end="", flush=True)


if __name__ == "__main__":
    main()
