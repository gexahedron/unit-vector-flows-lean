#!/usr/bin/env python3
"""Phase 1: unchanged independent verification; isolated output only; no Lean build."""
import ast
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "gexahedron/unit-vector-flows-lean"
API = "https://api.github.com/repos/" + REPOSITORY
REMOTE = "https://github.com/" + REPOSITORY + ".git"
PREFIX = ".codex/native-local-fullness-recovery-e553"
WORKFLOW = ".github/workflows/native-local-fullness-recovery-phase1.yml"
HEAD_BRANCH = "codex/local-fullness-hosted-recovery-20261207-e553"
OUTPUT_BRANCH = "codex/local-fullness-recovery-output-20261207-e553"
MAIN = "f8f8ee6b8c3e0a8532ddc835149a2b9dfc7136b8"
PROOF = "1b176899008d295609fba86092ae6dcac749e21d"
CI = "651592a6d30afa96980c58c51dc14733ca45bcdc"
BASELINE = "1cabafaff1e8a0c9833e419511dd08a774218a27"
ORIGINAL_RUNTIME = "774af88159042dba6d5f06829809c2e153b7897f"
RUN = 47711828853
ARTIFACT = 16014098070
ZIP_BYTES = 29562591
ZIP_SHA = "d8410e090a1ad30e6f1a103d90d0f4c33680ab330c4707eb2008451c6aa344ac"
CORE_SHA = "7c4952562f2149a2fc945994847d39218ab76e1e4f3fa64614ee51b5fc645e12"
PROVIDER_SHA = "2f149fca21fa741591a2790c17d2e13ceda47848206e05b0eea95723a06809c8"
PRIOR_RECEIPT_SHA = "1aefa82daf601642a87437bfea47673de78ec19827078c7828b26a12cd54f21c"
RECORD_PINS = {
    "provider/run-47711828853-provider.json":
        "60cc2779b408d4fec575e62cf374488db941c235a0586b856c05deb319c87d4b",
    "provider/artifact-16014098070-provider.json":
        "af3bf81a944cd97dc4ebb55047e9c0b962f4439dad5a671cc00e38f146ea1ccb",
    "provider/workflow-774af8815904-provider.json":
        "807983ce1e3c50c4a166ccd64ed4bc2b9f91b468fa21f408df1ef036e82d571b",
    "provider/run-47711828853-provider-job.log":
        "fd88e43f6f53150598f4ed41e48cdd17e13bf1cb58af5c86959bc9f0cbbd6e1d",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def regular(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink() and
            stat.S_ISREG(path.lstat().st_mode), "Expected a direct regular input: " + str(path))
    return path.read_bytes()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def run(command, *, cwd=None, env=None):
    value = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, check=False)
    if value.returncode:
        # Commands never contain authorization headers or signed download URLs.
        raise RuntimeError("Command failed (" + str(value.returncode) + "): " +
                           " ".join(command) + "\n" +
                           value.stderr.decode("utf-8", errors="replace")[-12000:])
    return value.stdout


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def api_request(path, token, *, redirect=False):
    require(path.startswith("/") and not path.startswith("//"), "Invalid fixed API path")
    request = urllib.request.Request(API + path, headers={
        "Accept": "application/vnd.github+json", "Authorization": "Bearer " + token,
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "gexahedron-local-fullness-recovery"})
    try:
        response = urllib.request.build_opener(NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if redirect and error.code in (302, 303, 307):
            location = error.headers.get("Location", "")
            parsed = urllib.parse.urlparse(location)
            require(parsed.scheme == "https" and parsed.hostname and not parsed.username and
                    not parsed.password and
                    (parsed.hostname.endswith(".blob.core.windows.net") or
                     parsed.hostname.endswith(".githubusercontent.com") or
                     parsed.hostname.endswith(".amazonaws.com")),
                    "Unexpected artifact download host")
            return location
        raise RuntimeError("GitHub API request failed with HTTP " + str(error.code)) from None
    with response:
        require(not redirect, "Artifact endpoint did not return its download redirect")
        value = response.read(2 * 1024 * 1024 + 1)
        require(len(value) <= 2 * 1024 * 1024, "Provider response exceeds metadata bound")
        return value


def main():
    source_root = Path(__file__).resolve().parents[2]
    support = source_root / PREFIX
    event = json.loads(regular(os.environ["GITHUB_EVENT_PATH"]))
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
            os.environ.get("GITHUB_EVENT_NAME") == "pull_request" and
            os.environ.get("GITHUB_HEAD_REF") == HEAD_BRANCH and
            os.environ.get("GITHUB_BASE_REF") == "main" and
            os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted" and
            os.environ.get("RUNNER_OS") == "Linux", "Wrong recovery workflow context")
    pr = event["pull_request"]
    require(pr["head"]["repo"]["full_name"] == REPOSITORY and
            pr["base"]["repo"]["full_name"] == REPOSITORY and
            pr["head"]["ref"] == HEAD_BRANCH and pr["base"]["ref"] == "main",
            "Wrong same-repository recovery PR")
    recovery_head = run(["git", "-C", str(source_root), "rev-parse", "HEAD"]).decode().strip()
    require(recovery_head == pr["head"]["sha"], "Recovery helpers are not the event head")
    run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    require(re.fullmatch(r"[1-9][0-9]*", run_id) and
            re.fullmatch(r"[1-9][0-9]*", attempt), "Invalid recovery run identity")
    request_path = support / "phase1-request.json"
    request = json.loads(regular(request_path))
    require(request["schema"] == "jain-first.native-local-fullness-hosted-recovery-request.v1" and
            request["phase"] == 1 and request["proof_source_commit"] == PROOF and
            request["pinned_main_commit"] == MAIN and
            request["output_branch"] == OUTPUT_BRANCH and
            request["original_run_id"] == RUN and request["original_artifact_id"] == ARTIFACT and
            request["original_artifact_sha256"] == ZIP_SHA, "Recovery request pins differ")
    pins = request["input_sha256"]
    expected_inputs = {PREFIX + "/" + name for name in RECORD_PINS} | {
        PREFIX + "/accept_native_local_fullness_hosted.py",
        PREFIX + "/recovery_provider_archive.py", PREFIX + "/recover_phase1.py", WORKFLOW}
    require(set(pins) == expected_inputs, "Unexpected recovery input inventory")
    for path, digest in pins.items():
        require(re.fullmatch(r"[0-9a-f]{64}", digest) and
                hashlib.sha256(regular(source_root / path)).hexdigest() == digest,
                "Recovery input hash differs: " + path)
    require(pins[PREFIX + "/accept_native_local_fullness_hosted.py"] == CORE_SHA and
            pins[PREFIX + "/recovery_provider_archive.py"] == PROVIDER_SHA and
            all(pins[PREFIX + "/" + name] == digest for name, digest in RECORD_PINS.items()),
            "Previously reviewed source/provider bytes differ")
    token = os.environ["JAIN_RECOVERY_GITHUB_TOKEN"]
    require(token, "Missing scoped workflow token")
    work = Path(os.environ["RUNNER_TEMP"]) / "native-local-fullness-recovery-phase1-e553"
    require(not work.exists() and not work.is_symlink(), "Refuse a reused recovery workspace")
    work.mkdir()
    artifact_root = work / "evidence"
    artifact_root.mkdir()
    fresh = artifact_root / "fresh-provider"
    fresh.mkdir()
    print("Recovering original provider evidence and ZIP", flush=True)
    fresh_run = api_request("/actions/runs/" + str(RUN), token)
    fresh_artifact = api_request("/actions/artifacts/" + str(ARTIFACT), token)
    fresh_runtime = api_request("/git/commits/" + ORIGINAL_RUNTIME, token)
    fr, fa, fc = map(json.loads, (fresh_run, fresh_artifact, fresh_runtime))
    require(fr["id"] == RUN and fr["run_attempt"] == 1 and fr["status"] == "completed" and
            fr["conclusion"] == "success" and fr["head_sha"] == CI and
            fr["head_commit"]["id"] == CI and fr["repository"]["full_name"] == REPOSITORY,
            "Original successful run identity no longer matches")
    require(fa["id"] == ARTIFACT and fa["expired"] is False and
            fa["size_in_bytes"] == ZIP_BYTES and fa["digest"] == "sha256:" + ZIP_SHA and
            fa["workflow_run"]["id"] == RUN and fa["workflow_run"]["head_sha"] == CI,
            "Original artifact identity or availability differs")
    require(fc["sha"] == ORIGINAL_RUNTIME and
            [p["sha"] for p in fc["parents"]] ==
            ["e18f88e6150a6571de970f157c3f5c55c36e404b", CI],
            "Original runtime parent identities differ")
    for name, value in [("run.json", fresh_run), ("artifact.json", fresh_artifact),
                        ("runtime.json", fresh_runtime)]:
        (fresh / name).write_bytes(value)
    location = api_request("/actions/artifacts/" + str(ARTIFACT) + "/zip", token, redirect=True)
    archive_path = work / "original-run12.zip"
    count, digest = 0, hashlib.sha256()
    # Do not forward the GitHub Authorization header to signed storage.
    try:
        with urllib.request.urlopen(urllib.request.Request(location, headers={
                "User-Agent": "gexahedron-local-fullness-recovery"}), timeout=60) as response:
            with archive_path.open("xb") as target:
                for chunk in iter(lambda: response.read(1024 * 1024), b""):
                    count += len(chunk)
                    require(count <= ZIP_BYTES, "Original archive exceeds pinned size")
                    digest.update(chunk)
                    target.write(chunk)
    except urllib.error.URLError:
        raise RuntimeError("Original artifact byte download failed") from None
    require(count == ZIP_BYTES and digest.hexdigest() == ZIP_SHA,
            "Original artifact SHA-256 or size differs")
    print("Creating clean integration-start from the two pinned parents", flush=True)
    proof = work / "proof"
    run(["git", "init", str(proof)])
    git = lambda *args: run(["git", "-C", str(proof), *args])
    git("remote", "add", "origin", REMOTE)
    for key, value in {
        "user.name": "github-actions[bot]",
        "user.email": "41898282+github-actions[bot]@users.noreply.github.com",
        "core.autocrlf": "false", "commit.gpgsign": "false",
        "core.hooksPath": str(work / "disabled-hooks"),
    }.items():
        git("config", key, value)
    (work / "disabled-hooks").mkdir()
    git("fetch", "--no-tags", "origin", MAIN, PROOF, CI, BASELINE)
    for commit in (MAIN, PROOF, CI, BASELINE):
        require(git("rev-parse", commit + "^{commit}").decode().strip() == commit,
                "Fetched commit identity differs")
    git("checkout", "--detach", MAIN)
    git("merge", "--no-ff", "--no-commit", PROOF)
    require(git("rev-parse", "MERGE_HEAD").decode().strip() == PROOF,
            "Integration must merge the pinned proof")
    git("commit", "-m", "Integrate pinned main for original run12 evidence recovery")
    start = git("rev-parse", "HEAD").decode().strip()
    start_tree = git("rev-parse", "HEAD^{tree}").decode().strip()
    require(git("show", "-s", "--format=%P", start).decode().split() == [MAIN, PROOF],
            "Integration-start parents differ")
    require(not git("status", "--porcelain") and
            not git("ls-tree", "-r", "--name-only", start, "--", PREFIX, WORKFLOW),
            "Integration-start contains changes or recovery helper files")
    frozen = work / "original-ci-helpers"
    core = support / "accept_native_local_fullness_hosted.py"
    parsed = ast.parse(regular(core))
    helper_pins = next(ast.literal_eval(n.value) for n in parsed.body
                       if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)
                       and n.targets[0].id == "HELPER_HASHES")
    for name in sorted(set(helper_pins) | {"expected-sources.json"}):
        relative = (".github/workflows/native-local-fullness-validation.yml" if name == "workflow.yml"
                    else ".github/scripts/native-local-fullness/" + name)
        dest = frozen / relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(git("show", CI + ":" + relative))
    accepted, receipt = artifact_root / "accepted-export", artifact_root / "acceptance.json"
    checker = [sys.executable, "-I", str(core),
        "--artifact-zip", str(archive_path),
        "--artifact-metadata", str(support / "provider/artifact-16014098070-provider.json"),
        "--run-metadata", str(support / "provider/run-47711828853-provider.json"),
        "--workflow-commit-metadata", str(support / "provider/workflow-774af8815904-provider.json"),
        "--expected-helper-commit", CI, "--expected-run-id", str(RUN),
        "--expected-artifact-id", str(ARTIFACT), "--helper-root", str(frozen),
        "--proof-repo", str(proof), "--baseline-repo", str(proof), "--pull-request", "31",
        "--artifact-directory", str(accepted), "--output", str(receipt),
        "--expected-acceptor-sha256", CORE_SHA, "--expected-provider-helper-sha256", PROVIDER_SHA]
    print("Running unchanged independent checker; no Lean compiler invocation", flush=True)
    checked = subprocess.run(checker, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    (artifact_root / "independent-checker.log").write_bytes(checked.stdout)
    print(checked.stdout.decode("utf-8", errors="replace"), end="", flush=True)
    require(checked.returncode == 0, "Original evidence failed independent re-verification")
    result = json.loads(regular(receipt))
    expected_counts = {"ownedStrictFresh": 10, "ownedArtifactPartsRehashed": 60,
        "auditOrigins": 9, "auditedRequiredPublicHeads": 28, "auditedRequiredTheorems": 25,
        "auditedRequiredDefinitions": 3, "auditedOriginatingDeclarations": 122,
        "auditedPrivateDeclarations": 63}
    require(result["status"] == "PASS" and result["proofSourceCommit"] == PROOF and
            result["reviewedCurrentHead"] == start and result["runId"] == RUN and
            result["artifactId"] == ARTIFACT and result["artifactSha256"] == ZIP_SHA and
            result["acceptorSha256"] == CORE_SHA and
            result["providerArchiveHelperSha256"] == PROVIDER_SHA and
            all(result["validationCounts"][k] == v for k, v in expected_counts.items()),
            "Recovered receipt identity, scope, or audit differs")
    require(git("rev-parse", "HEAD").decode().strip() == start and not git("status", "--porcelain"),
            "Proof checkout changed during independent review")
    for path, digest in pins.items():
        require(hashlib.sha256(regular(source_root / path)).hexdigest() == digest,
                "Recovery input changed during execution")
    require(sha(archive_path) == ZIP_SHA, "Original archive changed after review")
    output_dir = Path("recovery-output/native-local-fullness-e553") / (run_id + "-" + attempt)
    dest, ancestor = proof / output_dir, proof
    for part in output_dir.parts:
        ancestor = ancestor / part
        require(not ancestor.is_symlink() and (not ancestor.exists() or ancestor.is_dir()),
                "Indirect or non-directory output ancestor")
    require(not dest.exists(), "Refuse existing recovery output")
    dest.mkdir(parents=True)
    shutil.copyfile(receipt, dest / "acceptance.json")
    shutil.copyfile(artifact_root / "independent-checker.log", dest / "independent-checker.log")
    for path in sorted(accepted.rglob("*")):
        if path.is_file():
            require(not path.is_symlink(), "Indirect accepted export")
            rel = path.relative_to(accepted)
            if rel.parts[0] == "target-artifacts":
                continue
            out = dest / "accepted-export" / rel
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, out)
    for path in sorted(pins):
        out = dest / "recovery-inputs" / path
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source_root / path, out)
    shutil.copyfile(request_path, dest / "phase1-request.json")
    shutil.copytree(fresh, dest / "fresh-provider")
    receipt_sha = sha(receipt)
    provenance = {
        "schema": "jain-first.native-local-fullness-hosted-recovery-provenance.v1",
        "phase": 1, "originalProofSourceCommit": PROOF, "pinnedMainCommit": MAIN,
        "integrationStartCommit": start, "integrationStartTree": start_tree,
        "integrationParents": [MAIN, PROOF], "receiptSha256": receipt_sha,
        "oldReceiptSha256": PRIOR_RECEIPT_SHA, "oldReceiptBytesRecovered": False,
        "receiptIsNewReverification": True, "originalRunId": RUN,
        "originalArtifactId": ARTIFACT, "originalArtifactSha256": ZIP_SHA,
        "originalArtifactBytes": ZIP_BYTES, "originalWorkflowHeadSha": CI,
        "originalRuntimeMergeSha": ORIGINAL_RUNTIME, "acceptorSha256": CORE_SHA,
        "providerArchiveHelperSha256": PROVIDER_SHA, "requestSha256": sha(request_path),
        "recoveryInputSha256": pins,
        "freshProviderSha256": {p.name: sha(p) for p in sorted(fresh.iterdir())},
        "recoveryRunId": run_id, "recoveryRunAttempt": attempt,
        "recoveryPullRequest": event["number"], "recoveryHeadSha": recovery_head,
        "recoveryRuntimeSha": os.environ["GITHUB_SHA"],
        "outputBranch": OUTPUT_BRANCH, "outputDirectory": str(output_dir),
        "validationCounts": result["validationCounts"], "validationScope": result["validationScope"],
        "scope": "Original run12 evidence reverified with unchanged reviewed checker. No new Lean build, metadata application, main update, or proof-branch update. Owned binary outputs remain in the recovery Actions artifact; only receipt, provenance and text evidence enter this isolated output descendant.",
    }
    write_json(dest / "recovery-provenance.json", provenance)
    require(sha(dest / "acceptance.json") == receipt_sha, "Receipt copy differs")
    git("add", "--force", "--", str(output_dir))
    changed = git("diff", "--cached", "--name-only").decode().splitlines()
    require(changed and all(p.startswith(str(output_dir) + "/") for p in changed),
            "Publication would alter unrelated paths")
    git("commit", "-m", "Record new independent verification of original run12 evidence")
    output_commit = git("rev-parse", "HEAD").decode().strip()
    output_tree = git("rev-parse", "HEAD^{tree}").decode().strip()
    require(git("show", "-s", "--format=%P", output_commit).decode().split() == [start] and
            not git("status", "--porcelain"), "Output is not the clean isolated descendant")
    receipt_relative = str(output_dir / "acceptance.json")
    receipt_blob = git("rev-parse", output_commit + ":" + receipt_relative).decode().strip()
    summary = {**provenance,
        "schema": "jain-first.native-local-fullness-hosted-recovery-phase1-summary.v1",
        "status": "independent-acceptance-reverified", "outputCommit": output_commit,
        "outputTree": output_tree, "receiptPath": receipt_relative, "receiptBlobSha": receipt_blob,
        "outputCreatesNewRefOnly": True,
        "allowedRecursiveAxioms": result["audit"]["summary"]["allowed_recursive_axioms"]}
    write_json(artifact_root / "phase1-summary.json", summary)
    # This lease permits creation only; any existing or concurrently created ref rejects publication.
    auth = base64.b64encode(("x-access-token:" + token).encode()).decode()
    push_env = dict(os.environ)
    push_env.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
                    GIT_CONFIG_VALUE_0="AUTHORIZATION: basic " + auth,
                    GIT_TRACE="0", GIT_CURL_VERBOSE="0")
    run(["git", "-C", str(proof), "push",
         "--force-with-lease=refs/heads/" + OUTPUT_BRANCH + ":",
         "origin", "HEAD:refs/heads/" + OUTPUT_BRANCH], env=push_env)
    remote = git("ls-remote", "--refs", "origin", "refs/heads/" + OUTPUT_BRANCH).decode().split()
    require(remote == [output_commit, "refs/heads/" + OUTPUT_BRANCH],
            "Published recovery output ref differs")
    print("RECOVERY_PHASE1_SUMMARY " + json.dumps(summary, sort_keys=True, separators=(",", ":")),
          flush=True)
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
        stream.write("evidence-path=" + str(artifact_root) + "\n")
        stream.write("integration-start=" + start + "\n")
        stream.write("output-commit=" + output_commit + "\n")
        stream.write("receipt-blob=" + receipt_blob + "\n")
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as stream:
        stream.write("Original run12 evidence independently reverified; no new Lean build.\n\n")
        stream.write("Integration start: " + start + "\n\n")
        stream.write("Isolated output commit: " + output_commit + "\n\n")
        stream.write("New receipt SHA-256: " + receipt_sha + "\n")


if __name__ == "__main__":
    main()
