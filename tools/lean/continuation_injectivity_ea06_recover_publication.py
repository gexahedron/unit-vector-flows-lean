#!/usr/bin/env python3
"""Transfer one already checked publication commit from its preserved Git bundle.

The failed publisher's exact artifact, candidate, complete manifest and original
report are authenticated again. Nothing is regenerated or compiled. Normal Git
promisor hydration is allowed only while importing the bundle and sending its
exact commit to the existing contribution branch. All candidate reads disable
lazy fetching. This job cannot merge, change main, force push or create a commit.
The historical page in this candidate is not a current-main status decision.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tempfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-injectivity-ea06"
MAINTENANCE = "codex/ea06-recover-checked-publication"
SELF = "tools/lean/continuation_injectivity_ea06_recover_publication.py"
WORKFLOW = ".github/workflows/ea06-recover-checked-publication.yml"
PARENT = "3d12a63107e0584132d506dd1966787cb02f42ab"
CANDIDATE = "b8dd2272fbfb01d4ff26422efdb2036cb4db1699"
TREE = "a57488bd8f8d56b0d49e673c455cf6745c2bc916"
SOURCE_RUN = 48528356553
ARTIFACT = 16404211316
ARTIFACT_NAME = "continuation-injectivity-ea06-publication-48528356553-1"
ZIP_BYTES = 3963991
ZIP_SHA = "7141acf9811db27235e1560206e5284320dd90c3d7eb3dfcf9e8088e3934ad08"
BUNDLE_BYTES = 1470777
BUNDLE_SHA = "130a9182204617de710b20e2c94361b2d08944f0c27389d69c67b969d9d63847"
CANDIDATE_JSON_SHA = "278a075523462bbc6c144f2246429922c9d4e67ee8b96667347bcfdb1ed499f4"
FAILED_PUSH_SHA = "3777a95ad3653d2c0dbf6dd76b8195e99b2eff6ef573fd20aab00c6e613ef7ef"
MANIFEST_SHA = "511323e01635c521f4cc2d9fcae7539c7d20ad7161d023405393303e676e9b1e"
REPORT_BYTES = 12155127
REPORT_SHA = "856445513c4db0b24b010eee6ef5734c385126fa270cfafc0dde693692509b71"
INDEX_SHA = "cfafba6ad7c20533ab37ce08fcd7aa4ea732ccfcc9f524c2133b07e2b2a1e4aa"
PROOF = "464dd537240853d278e3bb76c383ebbff0ecc14e"
ACCEPTANCE_SHA = "50ae7a4334787477a8fec3422bf2f2ac183ab1bdc55460c20d9bb214882902f1"
BASELINE = "9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec"
PREFIX = "docs/validation/continuation-injectivity-ea06/hosted-48474703915-attempt-2/"
CONTROL = "docs/validation/continuation-injectivity-ea06/final-publication-control/"
SOURCE_PINS = {
    "tools/lean/continuation_injectivity_ea06_publish_reviewed.py":
        "9e0e9e0a602107b02badc5b41a8b7d47f4b2d2879c9fce020347cad2586dc9e5",
    "tools/lean/continuation_injectivity_ea06_recover_evidence.py":
        "9b209a1f4602ff128f0dc0ab1add38ad2437becbb318e5d65eb2d93a8c922649",
    "tools/lean/continuation_injectivity_ea06_materialize_final.py":
        "892ff5bd61021a6353ec783ff396ef097ba06c23fc1307931dc6978920fce15f",
    CONTROL + "approved-metadata-delta.json":
        "12c84557e50813dcf20903a3bedc05e6c6730ea511a182f84f41cc35727d23d4",
    CONTROL + "compare_final_target_delta_main9be.py":
        "890bcf71b23a2fb5644c733fd853180a09cd1a24bf168af24da21a839b3b772a",
    PREFIX + "original-contract-acceptance.md": ACCEPTANCE_SHA,
}
CORE = {
    "README.md", "blueprint/README.md", "leftover_plan.md",
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/dependency_graph.svg", "blueprint/index.html",
}
EVIDENCE = {
    "README.md", "acquisition-authority.json", "artifact-checksum.txt",
    "artifact-manifest.json", "hosted-recovery-artifact-api.json",
    "hosted-recovery-invocation.json", "hosted-recovery-resource-observations.jsonl",
    "hosted-recovery-run-api.json", "hosted-recovery-source-restoration.json",
    "hosted-recovery-summary.json", "streamed-member-index.json",
    "verification-v6-report.json.gz",
}
RECEIPTS = {
    "materialization-plan.json": "final-materialization-plan.json",
    "blueprint-build.log": "final-blueprint-build.log",
    "blueprint-build-receipt.json": "final-blueprint-build-receipt.json",
    "comparison.log": "final-blueprint-comparison.log",
    "final-target-render-review.json": "final-target-render-review.json",
    "materialization-receipt.json": "final-materialization-receipt.json",
}
ALLOWED = CORE | {PREFIX + n for n in EVIDENCE | set(RECEIPTS.values())} | {
    PREFIX + "PUBLICATION.md", PREFIX + "publication-manifest.json"}
ZIP_MEMBERS = {"ea06-evidence/publication/" + n for n in EVIDENCE} | {
    "ea06-materialization/" + n for n in RECEIPTS} | {
    "ea06-publication-candidate.bundle", "ea06-publication-candidate.json",
    "ea06-publication-result.json", "ea06-evidence/diagnostics/hosted-recovery.stdout.log",
    "ea06-evidence/diagnostics/hosted-recovery.stderr.log"}
API_ROOT = "https://api.github.com/repos/" + REPOSITORY
RUN_PATH = f"/actions/runs/{SOURCE_RUN}/attempts/1"
ARTIFACT_PATH = f"/actions/artifacts/{ARTIFACT}"
GET_PATHS = {RUN_PATH, ARTIFACT_PATH, ARTIFACT_PATH + "/zip"}
MAX_FILE = 32 * 1024**2
DIAGNOSTIC_LIMIT = 65536


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def oid(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def parse(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique)


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def record(directory, name, value):
    with (directory / name).open("xb") as stream:
        stream.write(encoded(value))


def diagnostic(data, total=None):
    text = data.decode("utf-8", errors="replace")
    text = re.sub(r"(https?://)[^/\s@]+@", r"\1[redacted]@", text)
    text = re.sub(r"(?i)(authorization:\s*)[^\r\n]+", r"\1[redacted]", text)
    text = re.sub(r"\b(?:gh[pousr]_[A-Za-z0-9]+|github_pat_[A-Za-z0-9_]+)", "[redacted]", text)
    text = re.sub(r"(https?://[^\s?]+)\?[^\s]+", r"\1?[redacted]", text)
    return {"text": text[:DIAGNOSTIC_LIMIT],
            "truncated": (total if total is not None else len(data)) > DIAGNOSTIC_LIMIT}


def git(repo, *args, hydrate=False, events=None):
    # Only the two literal operations may hydrate public promisor objects.
    require(not hydrate or args[:2] == ("bundle", "unbundle")
            or args[:2] == ("push", "--porcelain"), "Unexpected hydration operation")
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1",
               GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")
    if hydrate:
        env.pop("GIT_NO_LAZY_FETCH")
    for key in list(env):
        if key.startswith("GIT_TRACE") or key in {
            "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY",
            "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GITHUB_TOKEN", "GH_TOKEN"}:
            env.pop(key)
    command = ["git", "--no-replace-objects", "-c", "push.followTags=false",
               "-c", "remote.origin.mirror=false", "-C", str(repo), *args]
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        try:
            code = subprocess.run(command, env=env, stdout=stdout, stderr=stderr,
                                  timeout=900, check=False).returncode
        except subprocess.TimeoutExpired:
            code = -1
        out_size, err_size = stdout.tell(), stderr.tell()
        stdout.seek(0)
        stderr.seek(0)
        out = stdout.read(MAX_FILE + 1)
        err = stderr.read(DIAGNOSTIC_LIMIT + 1)
    if events is not None:
        public_args = ["ea06-publication-candidate.bundle" if a.endswith(".bundle") else a for a in args]
        events.append({"operation": public_args, "public_object_hydration": hydrate,
                       "returncode": code, "stdout": diagnostic(out, out_size),
                       "stderr": diagnostic(err, err_size)})
    if code != 0:
        raise RuntimeError("Git operation failed: " + args[0] + " (see bounded outcome)")
    require(out_size <= MAX_FILE, "Git response exceeds fixed read budget")
    return out


def valid_origin(repo):
    require(git(repo, "remote").decode().splitlines() == ["origin"], "Unexpected Git remote")
    fetch = git(repo, "remote", "get-url", "--all", "origin").decode().splitlines()
    push = git(repo, "remote", "get-url", "--push", "--all", "origin").decode().splitlines()
    require(len(fetch) == len(push) == 1, "Exactly one fetch/write destination is required")
    for value in fetch + push:
        url = urllib.parse.urlsplit(value)
        require(url.scheme == "https" and url.hostname == "github.com"
                and url.port in {None, 443} and url.username is None and url.password is None
                and url.path.rstrip("/") in {"/" + REPOSITORY, "/" + REPOSITORY + ".git"}
                and not url.query and not url.fragment, "Unauthorized Git destination")


def unchanged_checkout(repo, commit):
    require(git(repo, "rev-parse", "HEAD").decode().strip() == commit,
            "Pinned checkout moved")
    require(not git(repo, "status", "--porcelain=v1", "--untracked-files=all"),
            "Pinned checkout changed")


def remote_head(repo, expected):
    actual = git(repo, "ls-remote", "--exit-code", "origin", "refs/heads/" + BRANCH)
    require(actual.decode().splitlines() == [expected + "\trefs/heads/" + BRANCH],
            "Owned branch is not at the exact expected commit")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def api(path, token):
    require(path in GET_PATHS, "API endpoint outside the three fixed read endpoints")
    request = urllib.request.Request(API_ROOT + path, method="GET", headers={
        "Accept": "application/vnd.github+json", "User-Agent": "ea06-checked-bundle-recovery",
        "X-GitHub-Api-Version": "2022-11-28", "Authorization": "Bearer " + token})
    try:
        response = urllib.request.build_opener(NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as exc:
        require(path == ARTIFACT_PATH + "/zip" and exc.code == 302,
                "Fixed GitHub read did not succeed")
        location = exc.headers.get("Location", "")
        exc.close()
        return location
    with response:
        require(path != ARTIFACT_PATH + "/zip" and response.status == 200,
                "Unexpected GitHub response")
        data = response.read(2 * 1024**2 + 1)
        require(len(data) <= 2 * 1024**2, "API metadata exceeds fixed budget")
        return data


def acquire(output, token):
    run_raw, artifact_raw = api(RUN_PATH, token), api(ARTIFACT_PATH, token)
    run, artifact = parse(run_raw), parse(artifact_raw)
    require(run["id"] == SOURCE_RUN and run["run_attempt"] == 1
            and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["head_sha"] == PARENT and run["head_branch"] == BRANCH
            and run["event"] == "push" and run["repository"]["full_name"] == REPOSITORY
            and run["path"] == ".github/workflows/continuation-injectivity-ea06-publish-reviewed.yml",
            "Wrong completed source publication run")
    require(artifact["id"] == ARTIFACT and artifact["name"] == ARTIFACT_NAME
            and artifact["size_in_bytes"] == ZIP_BYTES and artifact["digest"] == "sha256:" + ZIP_SHA
            and artifact["expired"] is False and artifact["workflow_run"]["id"] == SOURCE_RUN
            and artifact["workflow_run"]["head_sha"] == PARENT
            and artifact["workflow_run"]["head_branch"] == BRANCH,
            "Wrong source recovery artifact")
    (output / "source-run-api.json").write_bytes(run_raw)
    (output / "source-artifact-api.json").write_bytes(artifact_raw)
    location = api(ARTIFACT_PATH + "/zip", token)
    url = urllib.parse.urlsplit(location)
    require(url.scheme == "https" and url.hostname and url.port in {None, 443}
            and url.username is None and url.password is None and not url.fragment,
            "Unsafe unsigned artifact redirect")
    archive = output / "recovery.zip"
    # This new request carries no Authorization header and follows no redirect.
    with urllib.request.build_opener(NoRedirect()).open(
            urllib.request.Request(location, method="GET"), timeout=120) as source, archive.open("xb") as sink:
        count, digest = 0, hashlib.sha256()
        require(source.status == 200, "Unsigned artifact download failed")
        while block := source.read(1024**2):
            count += len(block)
            require(count <= ZIP_BYTES, "Artifact exceeds exact transport size")
            digest.update(block)
            sink.write(block)
    require(count == ZIP_BYTES and digest.hexdigest() == ZIP_SHA, "Artifact transport differs")
    return archive


def unpack(archive, output):
    raw = output / "raw"
    raw.mkdir()
    inventory = {}
    with zipfile.ZipFile(archive) as source:
        members = source.infolist()
        require(len(members) == len(ZIP_MEMBERS)
                and {m.filename for m in members} == ZIP_MEMBERS, "ZIP member inventory differs")
        require(sum(m.file_size for m in members) <= MAX_FILE, "ZIP raw bytes exceed fixed budget")
        for member in members:
            name = member.filename
            path = PurePosixPath(name)
            require(not path.is_absolute() and ".." not in path.parts and str(path) == name
                    and not member.is_dir() and not member.flag_bits & 1
                    and stat.S_ISREG(member.external_attr >> 16), "Nonregular or unsafe ZIP member")
            target = raw / name
            target.parent.mkdir(parents=True, exist_ok=True)
            count, digest = 0, hashlib.sha256()
            with source.open(member) as stream, target.open("xb") as sink:
                while block := stream.read(1024**2):
                    count += len(block)
                    require(count <= member.file_size, "ZIP member exceeds recorded bytes")
                    digest.update(block)
                    sink.write(block)
            require(count == member.file_size, "Truncated ZIP member")
            inventory[name] = {"bytes": count, "sha256": digest.hexdigest()}
    record(output, "artifact-member-inventory.json", inventory)
    return raw


def review_artifact(raw):
    bundle = raw / "ea06-publication-candidate.bundle"
    require(bundle.stat().st_size == BUNDLE_BYTES and sha(bundle.read_bytes()) == BUNDLE_SHA,
            "Candidate bundle differs")
    candidate_raw = (raw / "ea06-publication-candidate.json").read_bytes()
    failed_raw = (raw / "ea06-publication-result.json").read_bytes()
    require(sha(candidate_raw) == CANDIDATE_JSON_SHA and sha(failed_raw) == FAILED_PUSH_SHA,
            "Original candidate/push-failure receipt changed")
    candidate, failed = parse(candidate_raw), parse(failed_raw)
    require(candidate["repository"] == REPOSITORY and candidate["branch"] == BRANCH
            and candidate["expected_parent"] == PARENT and candidate["commit"] == CANDIDATE
            and candidate["tree"] == TREE and candidate["run"] == str(SOURCE_RUN)
            and candidate["attempt"] == "1" and candidate["paths"] == sorted(ALLOWED)
            and candidate["candidate_manifest_sha256"] == MANIFEST_SHA,
            "Original exact candidate identity differs")
    require(failed["result"] == "ordinary_push_failed" and failed["forced"] is False
            and failed["commit"] == CANDIDATE, "Original failure was relabelled")
    return bundle


def check_candidate(repo, raw):
    require(git(repo, "rev-list", "--parents", "-n", "1", CANDIDATE).decode().strip()
            == CANDIDATE + " " + PARENT, "Candidate has different parent(s)")
    require(git(repo, "rev-parse", CANDIDATE + "^{tree}").decode().strip() == TREE,
            "Candidate tree differs")
    rows = git(repo, "diff-tree", "--no-commit-id", "--no-renames", "--name-status", "-r", "-z",
               PARENT, CANDIDATE).decode().split("\0")
    require(rows.pop() == "" and len(rows) == 2 * len(ALLOWED), "Candidate diff size differs")
    changes = dict(zip(rows[1::2], rows[0::2]))
    require(set(changes) == ALLOWED
            and all(changes[n] == ("M" if n in CORE else "A") for n in ALLOWED),
            "Candidate changes paths outside the checked historical publication")
    manifest_raw = git(repo, "show", CANDIDATE + ":" + PREFIX + "publication-manifest.json")
    require(sha(manifest_raw) == MANIFEST_SHA, "Complete candidate manifest differs")
    manifest = parse(manifest_raw)
    require(manifest["parent"] == PARENT and manifest["proof"] == PROOF
            and manifest["repository"] == REPOSITORY and manifest["branch"] == BRANCH
            and manifest["baseline"] == BASELINE and manifest["core_files"] == sorted(CORE)
            and manifest["publisher_sha256"] == SOURCE_PINS[
                "tools/lean/continuation_injectivity_ea06_publish_reviewed.py"]
            and set(manifest["files"]) == ALLOWED - {PREFIX + "publication-manifest.json"},
            "Candidate source or inventory boundary differs")
    files = {}
    for name in sorted(ALLOWED):
        data = git(repo, "show", CANDIDATE + ":" + name)
        actual = {"bytes": len(data), "sha256": sha(data), "git_blob": oid(data), "mode": "100644"}
        require(git(repo, "ls-tree", CANDIDATE, "--", name).decode().strip()
                == "100644 blob " + actual["git_blob"] + "\t" + name, "Candidate mode/blob differs")
        if name != PREFIX + "publication-manifest.json":
            require(actual == manifest["files"][name], "Committed candidate bytes differ from manifest")
        files[name] = actual
        if name.startswith(PREFIX):
            tail = name[len(PREFIX):]
            if tail in EVIDENCE:
                require(data == (raw / "ea06-evidence/publication" / tail).read_bytes(),
                        "Committed evidence differs from authenticated artifact")
            for original, published in RECEIPTS.items():
                if tail == published:
                    require(data == (raw / "ea06-materialization" / original).read_bytes(),
                            "Committed receipt differs from authenticated artifact")
    for name, expected in SOURCE_PINS.items():
        before = git(repo, "show", PARENT + ":" + name)
        require(sha(before) == expected and git(repo, "show", CANDIDATE + ":" + name) == before,
                "Previously reviewed source/acceptance note changed")
    publication = raw / "ea06-evidence/publication"
    count, digest = 0, hashlib.sha256()
    with gzip.open(publication / "verification-v6-report.json.gz", "rb") as stream:
        while block := stream.read(1024**2):
            count += len(block)
            require(count <= REPORT_BYTES, "Decompressed report exceeds exact original size")
            digest.update(block)
    require(count == REPORT_BYTES and digest.hexdigest() == REPORT_SHA
            and sha((publication / "streamed-member-index.json").read_bytes()) == INDEX_SHA,
            "Complete original report/index differ")
    summary = parse((publication / "hosted-recovery-summary.json").read_bytes())
    material_raw = (raw / "ea06-materialization/materialization-receipt.json").read_bytes()
    review_raw = (raw / "ea06-materialization/final-target-render-review.json").read_bytes()
    material, review = parse(material_raw), parse(review_raw)
    require(summary["report_sha256"] == REPORT_SHA and summary["streamed_index_sha256"] == INDEX_SHA
            and summary["semantic_acceptance_note_sha256"] == ACCEPTANCE_SHA
            and summary["invocation_exit_code"] == 0
            and summary["complete_original_report_and_index_reproduced"] is True,
            "Original evidence acceptance identity differs")
    require(material["result"] == "passed" and material["head"] == PARENT
            and material["builder"]["exit_code"] == 0 and material["comparison"]["exit_code"] == 0
            and review["result"] == "accepted_target_only_metadata_and_complete_rendered_delta"
            and material["comparison_receipt_sha256"] == sha(review_raw)
            and manifest["materialization_receipt_sha256"] == sha(material_raw),
            "Original build/comparison receipt binding differs")
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--controller", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo, controller, output = args.repository.resolve(), args.controller.resolve(), args.output.resolve()
    require(repo != controller and not repo.is_relative_to(controller) and not controller.is_relative_to(repo),
            "Source/controller checkouts must be disjoint")
    require(not output.exists() and not output.is_relative_to(repo) and not output.is_relative_to(controller),
            "Recovery output must be new and outside both checkouts")
    output.mkdir(parents=True)
    outcome = {"schema": "ea06-checked-bundle-transfer/v1", "result": "failed_before_push",
               "repository": REPOSITORY, "branch": BRANCH, "parent": PARENT,
               "commit": CANDIDATE, "tree": TREE, "source_run": SOURCE_RUN, "artifact": ARTIFACT,
               "artifact_sha256": ZIP_SHA, "bundle_sha256": BUNDLE_SHA,
               "ordinary_push": True, "push_attempted": False, "push_completed": False,
               "forced": False, "main_or_merge_performed": False,
               "proof_or_blueprint_regeneration": False, "new_mathematical_acceptance": False,
               "final_integration": "Preserve current main; this old graph delta is historical and must not be reintroduced.",
               "git_events": []}
    try:
        head = os.environ.get("GITHUB_SHA", "")
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
                and os.environ.get("GITHUB_REF") == "refs/heads/" + MAINTENANCE
                and os.environ.get("GITHUB_EVENT_NAME") == "push"
                and re.fullmatch(r"[0-9a-f]{40}", head), "Wrong maintenance workflow scope")
        unchanged_checkout(controller, head)
        unchanged_checkout(repo, PARENT)
        valid_origin(controller)
        valid_origin(repo)
        source = Path(__file__).read_bytes()
        require(Path(__file__).resolve() == controller / SELF
                and git(controller, "show", head + ":" + SELF) == source,
                "Recovery helper differs from immutable controller")
        workflow = (controller / WORKFLOW).read_bytes()
        require(git(controller, "show", head + ":" + WORKFLOW) == workflow,
                "Recovery workflow differs from immutable controller")
        outcome.update(controller=head, helper_sha256=sha(source), workflow_sha256=sha(workflow),
                       run=os.environ["GITHUB_RUN_ID"], attempt=os.environ["GITHUB_RUN_ATTEMPT"])
        remote_head(repo, PARENT)
        token = os.environ.get("GITHUB_TOKEN", "")
        require(token, "Missing ordinary Actions token for exact artifact reads")
        archive = acquire(output, token)
        raw = unpack(archive, output)
        bundle = review_artifact(raw)
        git(repo, "bundle", "verify", str(bundle), events=outcome["git_events"])
        git(repo, "bundle", "unbundle", str(bundle), hydrate=True, events=outcome["git_events"])
        files = check_candidate(repo, raw)
        record(output, "checked-candidate-files.json", files)
        unchanged_checkout(repo, PARENT)
        unchanged_checkout(controller, head)
        require(Path(__file__).read_bytes() == source and (controller / WORKFLOW).read_bytes() == workflow,
                "Controller changed during recovery")
        valid_origin(repo)
        remote_head(repo, PARENT)
        outcome["result"] = "ordinary_push_attempted"
        outcome["push_attempted"] = True
        git(repo, "push", "--porcelain", "--recurse-submodules=no", "origin",
            CANDIDATE + ":refs/heads/" + BRANCH, hydrate=True, events=outcome["git_events"])
        outcome["push_completed"] = True
        remote_head(repo, CANDIDATE)
        unchanged_checkout(repo, PARENT)
        outcome["result"] = "published_exact_existing_candidate"
        outcome["paths"] = sorted(files)
        outcome["report_sha256"] = REPORT_SHA
        outcome["streamed_index_sha256"] = INDEX_SHA
    except Exception as exc:
        if outcome["push_attempted"]:
            outcome["result"] = ("ordinary_push_succeeded_postcheck_failed" if outcome["push_completed"]
                                 else "ordinary_push_not_completed_successfully")
        outcome["error"] = diagnostic((type(exc).__name__ + ": " + str(exc)).encode())
        record(output, "recovery-result.json", outcome)
        print(json.dumps(outcome), flush=True)
        raise SystemExit(1) from None
    record(output, "recovery-result.json", outcome)
    print(json.dumps(outcome), flush=True)


if __name__ == "__main__":
    main()
