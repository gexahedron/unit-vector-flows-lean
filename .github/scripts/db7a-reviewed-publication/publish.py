#!/usr/bin/env python3
"""Publish two reviewed source-only projections of already accepted Lean evidence.

This transport performs no Lean build and grants no mathematical acceptance.
Preparation authenticates immutable data and runs only separately reviewed scripts.
Publication requires the prepared artifact upload and atomically updates only two
owned refs: the existing proof branch under its exact lease, and a new disc branch.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
HELPER = "codex/validate-selected-broken-weights-20261207-db7a"
PROOF_BRANCH = "codex/minimal-disc-nonlinear-20261207-db7a"
DISC_BRANCH = "codex/disc-nonlinear-support-20261207-db7a"
PROOF = "9f7d01f222d062c9c1b00f3b84a7e595852b970e"
HELPER_BASE = "7b75b6341c6e9ffdeed9f527efe3fcf1a2a18cc7"
ACCEPTED_BASE = "e01e6f9d9619b18cae1524e0d3783bc415d15fef"
SCRIPT_DIR = ".github/scripts/db7a-reviewed-publication"
WORKFLOW = ".github/workflows/db7a-reviewed-publication.yml"
API = "https://api.github.com/repos/" + REPO
HOST_REPO = "/workspace/scratch/33b22a72589c/unit-vector-flows-lean"


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False,
                       allow_nan=False) + "\n").encode("utf-8")


def strict_json(data):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))


def safe_path(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "literal path required")
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name
            and all(part not in {"", ".", ".."} for part in path.parts), "canonical relative path")
    return name


def clean_env():
    result = {k: v for k, v in os.environ.items()
              if not k.startswith("GIT_") and k not in {"GH_TOKEN", "GITHUB_TOKEN", "PYTHONPATH"}}
    result.update(GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1",
                  PYTHONDONTWRITEBYTECODE="1", PYTHONHASHSEED="0")
    return result


def git(repo, *args, input=None, env=None):
    return subprocess.check_output(["git", "-c", "core.hooksPath=/dev/null", "-C", str(repo),
                                    *args], input=input, env=env or clean_env())


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class HTTPSOnly(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        require(urllib.parse.urlsplit(newurl).scheme == "https", "HTTPS artifact redirect")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def api_request(path):
    require(path.startswith("/") and "?" not in path, "fixed repository API path")
    token = os.environ.get("GH_TOKEN", "")
    require(token, "GitHub token available only to transport process")
    return urllib.request.Request(API + path, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "db7a-reviewed-publication"})


def api_json(path, missing=False):
    try:
        with urllib.request.build_opener(NoRedirect()).open(api_request(path), timeout=60) as response:
            data = response.read(4 * 1024 * 1024 + 1)
    except urllib.error.HTTPError as error:
        if missing and error.code == 404:
            return None
        raise ValueError("GitHub API status " + str(error.code) + " at " + path) from None
    require(len(data) <= 4 * 1024 * 1024, "bounded API JSON response")
    return strict_json(data)


def fetch_blob(row, destination):
    value = api_json("/git/blobs/" + row["git_blob"])
    require(value["sha"] == row["git_blob"] and value["encoding"] == "base64", "Git blob envelope")
    data = base64.b64decode(value["content"], validate=False)
    require(len(data) == row["bytes"] == value["size"]
            and digest(data) == row["sha256"] and blob_id(data) == row["git_blob"],
            "immutable Git blob bytes: " + destination.name)
    destination.write_bytes(data)
    return data


def download_zip(row, destination):
    # The API request is authenticated. The cross-origin redirect is a new request
    # with NO Authorization header; subsequent redirects remain HTTPS-only.
    try:
        response = urllib.request.build_opener(NoRedirect()).open(
            api_request("/actions/artifacts/" + str(row["id"]) + "/zip"), timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code in {301, 302, 303, 307, 308}, "artifact API redirect status")
        url = error.headers.get("Location", "")
        parsed = urllib.parse.urlsplit(url)
        require(parsed.scheme == "https" and parsed.hostname and not parsed.username
                and not parsed.password, "safe signed artifact redirect")
        response = urllib.request.build_opener(HTTPSOnly()).open(
            urllib.request.Request(url, headers={"User-Agent": "db7a-reviewed-publication"}), timeout=60)
    total, h = 0, hashlib.sha256()
    with response, destination.open("xb") as output:
        while True:
            chunk = response.read(1024 * 1024)
            if not chunk:
                break
            total += len(chunk)
            require(total <= row["bytes"], "bounded authenticated evidence ZIP")
            h.update(chunk)
            output.write(chunk)
    require(total == row["bytes"] and h.hexdigest() == row["sha256"], "exact accepted ZIP transport")


def remote_ref(branch, missing=False):
    row = api_json("/git/ref/heads/" + branch, missing=missing)
    if row is None:
        return None
    require(row["ref"] == "refs/heads/" + branch and row["object"]["type"] == "commit", "exact remote ref")
    return row["object"]["sha"]


def context(manifest, automation, require_initial_refs=True):
    require(os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_REF") == "refs/heads/" + HELPER, "owned push workflow context")
    event = strict_json(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    head = os.environ["GITHUB_SHA"]
    require(re.fullmatch(r"[0-9a-f]{40}", head) and event["after"] == head
            and event["ref"] == "refs/heads/" + HELPER and event["deleted"] is False
            and event["repository"]["full_name"] == REPO and event["repository"]["fork"] is False,
            "same-repository exact helper push")
    require(git(automation, "rev-parse", "HEAD").decode().strip() == head, "checked-out event helper")
    parent = manifest["publication_parent_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", parent) and event["before"] == parent
            and git(automation, "rev-list", "--parents", "-n", "1", head).decode().split() == [head, parent],
            "append-only publication commit follows its separately reviewed parent")
    require(git(automation, "merge-base", HELPER_BASE, head).decode().strip() == HELPER_BASE,
            "accepted helper remains an ancestor without history rewrite")
    files = set(git(automation, "diff", "--name-only", "--no-renames", "-z", HELPER_BASE, head).decode().split("\0")) - {""}
    require(files == {WORKFLOW, SCRIPT_DIR + "/publish.py", SCRIPT_DIR + "/manifest.json"},
            "helper extension changes exactly three publication files; validation untouched")
    require(set(manifest["publication_code_sha256"]) == {WORKFLOW, SCRIPT_DIR + "/publish.py"},
            "complete publication code inventory")
    for path, expected in manifest["publication_code_sha256"].items():
        file = automation / safe_path(path)
        require(file.is_file() and not file.is_symlink() and digest(file.read_bytes()) == expected,
                "reviewed publication code " + path)
    pull = api_json("/pulls/70")
    require(pull["state"] == "closed" and pull["merged"] is False
            and pull["head"]["repo"]["full_name"] == REPO and pull["head"]["ref"] == HELPER,
            "verification-only PR70 closed before publication push; no validation retrigger")
    require(remote_ref(HELPER) == head, "helper branch did not move")
    require(manifest["proof_commit"] == PROOF and manifest["accepted_base_commit"] == ACCEPTED_BASE
            and manifest["proof_branch"] == PROOF_BRANCH and manifest["disc_branch"] == DISC_BRANCH,
            "fixed publication scope")
    if require_initial_refs:
        require(remote_ref(PROOF_BRANCH) == PROOF and remote_ref(DISC_BRANCH, missing=True) is None,
                "exact proof lease and new disc branch absence")
        require(remote_ref("main") == manifest["current_integration_base_commit"],
                "main matches separately reviewed fresh integration pin; repin if main moved")
    return head


def verify_provider(manifest, output):
    pin = manifest["evidence"]
    run = api_json("/actions/runs/" + str(pin["run_id"]))
    job = api_json("/actions/jobs/" + str(pin["job_id"]))
    artifact = api_json("/actions/artifacts/" + str(pin["id"]))
    require(run["id"] == pin["run_id"] and run["run_attempt"] == 1
            and run["head_sha"] == HELPER_BASE and run["head_branch"] == HELPER
            and run["event"] == "pull_request" and run["status"] == "completed"
            and run["conclusion"] == "success" and run["repository"]["full_name"] == REPO,
            "completed successful original native producer")
    require(job["id"] == pin["job_id"] and job["run_id"] == pin["run_id"]
            and job["status"] == "completed" and job["conclusion"] == "success", "original successful native job")
    steps = {step["name"]: step["conclusion"] for step in job["steps"]}
    require(steps["Verify actual imports and compile all nine roots freshly"] == "success"
            and steps["Diagnose independent strict roots after primary failure"] == "skipped",
            "native primary success, no diagnostic substitution")
    require(artifact["id"] == pin["id"] and artifact["name"] == pin["name"]
            and artifact["size_in_bytes"] == pin["bytes"] and artifact["expired"] is False
            and artifact["digest"] == "sha256:" + pin["sha256"]
            and artifact["workflow_run"]["id"] == pin["run_id"]
            and artifact["workflow_run"]["head_sha"] == HELPER_BASE,
            "exact successful evidence artifact provider binding")
    (output / "provider.json").write_bytes(encoded({"run": run, "job": job, "artifact": artifact}))


def accepted_closure(zip_path, accepted, spec):
    # Exact original reviewed writer recipe. Member arrays retain order and flags.
    with zipfile.ZipFile(zip_path) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) and all(safe_path(n) == n for n in names), "unique safe ZIP members")
        metadata = strict_json(archive.read("manifest.json"))
        require(metadata["candidate_complete"] is True and metadata["source_commit"] == PROOF
                and str(metadata["run_id"]) == "47800117891" and str(metadata["run_attempt"]) == "1",
                "successful exact-source evidence manifest")
        files = metadata["files"]
        require(len(files) == 7930 and set(names) == set(files) | {"manifest.json"}, "complete accepted physical inventory")
        for name, row in files.items():
            raw = archive.read(name)
            require(len(raw) == row["bytes"] and digest(raw) == row["sha256"], "physical evidence member " + name)
        nodes = strict_json(archive.read("current-closure.json"))
        imports = strict_json(archive.read("exact-import-closure.json"))
        project = {m for m, n in nodes.items() if n["root"] == HOST_REPO}
        require(project == {m for m in nodes if m == "JainFirst" or m.startswith("JainFirst.")}
                and len(project) == 3045, "complete canonical project closure")
        modules = {}
        for module in sorted(project):
            parsed, node = imports["modules"][module], nodes[module]
            modules[module] = {"path": module.replace(".", "/") + ".lean", "sha256": parsed["source_sha256"],
                               "actual_imports": parsed["imports"], "scheduler_imports": node["imports"],
                               "receipt_sha256": files["receipts/" + module + ".json"]["sha256"]}
        value = {"schema": "selected-broken-weights-accepted-project-source-closure/v1",
                 "proof_source_commit": PROOF, "proof_source_tree": accepted["proof_source_tree"],
                 "integration_base_commit": accepted["integration_base_commit"],
                 "run_id": accepted["run_id"], "compiler_sha256": accepted["compiler"]["lean_binary_sha256"],
                 "configuration_files": spec["configuration_files"], "owned_source_sha256": spec["files"],
                 "module_count": len(modules), "modules": modules,
                 "originating_evidence": {"artifact_id": accepted["provider"]["artifact"]["id"],
                     "zip_sha256": accepted["input_sha256"]["evidence_zip"],
                     "current_closure_sha256": files["current-closure.json"]["sha256"],
                     "exact_import_closure_sha256": files["exact-import-closure.json"]["sha256"],
                     "native_review_sha256": accepted["input_sha256"]["native_evidence_review"]},
                 "integration_postflight": "Required separately: all 3045 project source hashes, exact actual import edges/flags, configs and owned roots must match the accepted proof at the candidate integration tree. This file does not grant that postflight."}
        return encoded(value)


def checked_command(args, output, label, cwd=None):
    log = output / (label + ".log")
    with log.open("wb") as handle:
        result = subprocess.run([str(x) for x in args], cwd=cwd, env=clean_env(), stdout=handle, stderr=subprocess.STDOUT)
    if result.returncode:
        print(log.read_text(errors="replace")[-16000:])
    require(result.returncode == 0, "reviewed command failed: " + label)


def commit_info(repo, commit):
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "full candidate commit identity")
    return {"commit": commit, "tree": git(repo, "rev-parse", commit + "^{tree}").decode().strip(),
            "parents": git(repo, "rev-list", "--parents", "-n", "1", commit).decode().split()[1:]}


def prepare(args, manifest, raw_manifest):
    repo, automation, output = args.repo.resolve(), args.automation.resolve(), args.output_dir.resolve()
    require(not output.exists() and not output.is_relative_to(repo) and not output.is_relative_to(automation),
            "fresh separate evidence output directory")
    output.mkdir(parents=True)
    inputs = output / "inputs"
    inputs.mkdir()
    head = context(manifest, automation)
    (output / "publication-manifest.json").write_bytes(raw_manifest)
    require(git(repo, "rev-parse", "HEAD").decode().strip() == PROOF
            and not git(repo, "status", "--porcelain"), "clean exact accepted proof checkout")
    base = manifest["current_integration_base_commit"]
    require(git(repo, "rev-parse", base + "^{commit}").decode().strip() == base
            and git(repo, "merge-base", ACCEPTED_BASE, base).decode().strip() == ACCEPTED_BASE,
            "pinned current base is available and descends from accepted base")
    verify_provider(manifest, output)
    for name, row in manifest["immutable_blobs"].items():
        fetch_blob(row, inputs / safe_path(name))
    accepted = strict_json((inputs / "acceptance.json").read_bytes())
    spec = strict_json((inputs / "expected-sources.json").read_bytes())
    require(accepted["verdict"] == "ACCEPT_EXACT_SOURCE_AND_ACTION_CONTRACT"
            and accepted["whole_packet_accepted"] is True and accepted["proof_source_commit"] == PROOF
            and accepted["integration_base_commit"] == ACCEPTED_BASE
            and spec["files"] == accepted["owned_source_sha256"]
            and spec["source_commit"] == PROOF and spec["source_tree"] == accepted["proof_source_tree"],
            "immutable accepted packet and source specification")
    archive_path = inputs / "run6-evidence.zip"
    download_zip(manifest["evidence"], archive_path)
    closure = accepted_closure(archive_path, accepted, spec)
    require(digest(closure) == manifest["closure"]["sha256"] == accepted["source_closure_postflight"]["sha256"]
            and blob_id(closure) == manifest["closure"]["git_blob"], "original accepted closure reproduced byte-for-byte")
    (inputs / "accepted-project-source-closure.json").write_bytes(closure)
    patch = manifest["final_docs_patch"].encode("utf-8")
    require(digest(patch) == manifest["final_docs_patch_sha256"], "reviewed Markdown patch")
    patch_path = inputs / "final-docs.patch"
    patch_path.write_bytes(patch)
    git(repo, "config", "user.name", "github-actions[bot]")
    git(repo, "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    checked_command(["git", "-c", "core.hooksPath=/dev/null", "-C", repo, "merge", "--no-ff", "--no-commit", base], output, "merge-current-main")
    require(git(repo, "rev-parse", "MERGE_HEAD").decode().strip() == base, "exact pending two-parent merge")
    for path, data in [(manifest["acceptance_path"], (inputs / "acceptance.json").read_bytes()),
                       (manifest["closure"]["path"], closure)]:
        target = repo / safe_path(path)
        require(not target.exists(), "new owned evidence path")
        target.write_bytes(data)
    for name in ("integrate.py", "update_docs.py"):
        command = [sys.executable, inputs / name, repo]
        if name == "update_docs.py":
            command.append("--apply")
        checked_command(command, output, name.removesuffix(".py"))
    git(repo, "apply", "--check", str(patch_path))
    git(repo, "apply", str(patch_path))
    for path, expected in manifest["final_docs_sha256"].items():
        require(digest((repo / safe_path(path)).read_bytes()) == expected, "final reviewed Markdown " + path)
    require(digest((repo / "blueprint/build.py").read_bytes()) == manifest["builder_sha256"], "reviewed actual blueprint builder")
    checked_command([sys.executable, repo / "blueprint/build.py"], output, "blueprint-build", cwd=repo)
    git(repo, "diff", "--check")
    paths_file = inputs / "evidence-paths.json"
    paths_file.write_bytes(encoded(manifest["evidence_paths"]))
    postflight_path = output / "combined-postflight.json"
    with postflight_path.open("wb") as destination:
        result = subprocess.run([sys.executable, str(inputs / "postflight_latest.py"), str(repo), base, PROOF,
                                 str(inputs / "expected-sources.json"), str(repo / manifest["acceptance_path"]),
                                 "--evidence-paths", str(paths_file)], env=clean_env(), stdout=destination, stderr=subprocess.STDOUT)
    require(result.returncode == 0, "combined latest-main postflight; see preserved report")
    postflight = strict_json(postflight_path.read_bytes())
    changed = [row["path"] for row in postflight["changed_files"]]
    require(postflight["verdict"] == "PASS_OWNED_INTEGRATION_POSTFLIGHT"
            and postflight["verifier_sha256"] == manifest["immutable_blobs"]["postflight_latest.py"]["sha256"]
            and postflight["accepted_project_modules_checked"] == 3045
            and sorted(changed) == sorted(manifest["combined_paths"]) and len(changed) == 25,
            "complete reviewed 25-path combined candidate")
    git(repo, "add", "--", *changed)
    require(not git(repo, "diff", "--name-only") and not git(repo, "ls-files", "--others", "--exclude-standard"),
            "only reviewed staged candidate files")
    require(set(git(repo, "diff", "--cached", "--name-only", "--no-renames", "-z", base).decode().split("\0")) - {""} == set(changed),
            "exact staged delta against current main")
    tree = git(repo, "write-tree").decode().strip()
    combined = git(repo, "commit-tree", tree, "-p", PROOF, "-p", base,
                   input=b"Reviewed combined source and blueprint integration before one-action projections\n").decode().strip()
    checked_command([sys.executable, inputs / "projector.py", "--repo", repo, "--combined-commit", combined,
                     "--fresh-main", base, "--accepted-proof", PROOF, "--expected-sources", inputs / "expected-sources.json",
                     "--acceptance", inputs / "acceptance.json", "--postflight", postflight_path,
                     "--output-dir", output / "projections"], output, "projector")
    projection_path = output / "projections/projection-report.json"
    projections = strict_json(projection_path.read_bytes())
    require(projections["verdict"] == "PASS_REVIEWED_TWO_CONTRIBUTION_PROJECTIONS"
            and projections["combined_commit"] == combined and projections["fresh_main"] == base
            and projections["accepted_proof"] == PROOF, "exact reviewed two-contribution projection report")
    weights = commit_info(repo, projections["weights"]["commit"])
    disc = commit_info(repo, projections["disc"]["commit"])
    require(weights == {key: projections["weights"][key] for key in weights}
            and weights["parents"] == [PROOF, base]
            and disc == {key: projections["disc"][key] for key in disc}
            and disc["parents"] == [weights["commit"]], "precise published parent order and trees")
    git(repo, "merge-base", "--is-ancestor", PROOF, weights["commit"])
    git(repo, "merge-base", "--is-ancestor", weights["commit"], disc["commit"])
    for label, item, start in [("weights", weights, base), ("disc", disc, weights["commit"])]:
        (output / (label + ".patch")).write_bytes(git(repo, "diff", "--binary", start, item["commit"]))
        git(repo, "diff", "--check", start, item["commit"])
    report = {"schema": "db7a-reviewed-publication-candidate/v1", "verdict": "READY_FOR_ATOMIC_OWNED_REF_PUBLICATION",
              "mathematical_acceptance_newly_granted": False, "lean_build_performed": False,
              "helper_commit": head, "run_id": os.environ["GITHUB_RUN_ID"],
              "accepted_proof": PROOF, "accepted_base": ACCEPTED_BASE, "current_integration_base": base,
              "combined": commit_info(repo, combined), "weights": weights, "disc": disc,
              "manifest_sha256": digest(raw_manifest), "postflight_sha256": digest(postflight_path.read_bytes()),
              "projection_report_sha256": digest(projection_path.read_bytes()),
              "acceptance_sha256": digest((inputs / "acceptance.json").read_bytes()),
              "closure_sha256": digest(closure), "new_branch": DISC_BRANCH,
              "existing_branch": PROOF_BRANCH, "existing_branch_lease": PROOF}
    report_path = output / "candidate-report.json"
    report_path.write_bytes(encoded(report))
    with open(os.environ["GITHUB_OUTPUT"], "a") as destination:
        destination.write("candidate_report_sha256=" + digest(report_path.read_bytes()) + "\n")
    print(json.dumps({"verdict": report["verdict"], "weights": weights, "disc": disc,
                      "candidate_report_sha256": digest(report_path.read_bytes())}, indent=2))


def publish(args, manifest, raw_manifest):
    repo, output = args.repo.resolve(), args.output_dir.resolve()
    head = context(manifest, args.automation.resolve())
    raw_report = (output / "candidate-report.json").read_bytes()
    require(digest(raw_report) == args.candidate_report_sha256, "unchanged prepared candidate report")
    report = strict_json(raw_report)
    require(report["verdict"] == "READY_FOR_ATOMIC_OWNED_REF_PUBLICATION" and report["helper_commit"] == head
            and report["manifest_sha256"] == digest(raw_manifest) and report["run_id"] == os.environ["GITHUB_RUN_ID"],
            "same reviewed prepared job and manifest")
    require(digest((output / "combined-postflight.json").read_bytes()) == report["postflight_sha256"]
            and digest((output / "projections/projection-report.json").read_bytes()) == report["projection_report_sha256"],
            "unchanged independent postflight and projection evidence")
    artifact = api_json("/actions/artifacts/" + str(args.candidate_artifact_id))
    expected_artifact_digest = args.candidate_artifact_digest.removeprefix("sha256:")
    require(re.fullmatch(r"[0-9a-f]{64}", expected_artifact_digest)
            and artifact["workflow_run"]["id"] == int(os.environ["GITHUB_RUN_ID"])
            and artifact["workflow_run"]["head_sha"] == head
            and artifact["digest"] == "sha256:" + expected_artifact_digest
            and artifact["expired"] is False, "candidate evidence uploaded before ref publication")
    weights, disc = report["weights"], report["disc"]
    require(commit_info(repo, weights["commit"]) == weights and weights["parents"] == [PROOF, manifest["current_integration_base_commit"]]
            and commit_info(repo, disc["commit"]) == disc and disc["parents"] == [weights["commit"]],
            "immutable candidate commits and parents")
    git(repo, "merge-base", "--is-ancestor", PROOF, weights["commit"])
    git(repo, "merge-base", "--is-ancestor", weights["commit"], disc["commit"])
    env = clean_env()
    auth = base64.b64encode(("x-access-token:" + os.environ["GH_TOKEN"]).encode()).decode()
    env.update(GIT_CONFIG_COUNT="2", GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
               GIT_CONFIG_VALUE_0="AUTHORIZATION: basic " + auth,
               GIT_CONFIG_KEY_1="credential.helper", GIT_CONFIG_VALUE_1="")
    # The exact lease protects the existing ref; the empty lease protects absence.
    # Both candidate ancestry checks above make the existing update fast-forward.
    git(repo, "push", "--atomic", "--porcelain",
        "--force-with-lease=refs/heads/" + PROOF_BRANCH + ":" + PROOF,
        "--force-with-lease=refs/heads/" + DISC_BRANCH + ":",
        "https://github.com/" + REPO + ".git",
        weights["commit"] + ":refs/heads/" + PROOF_BRANCH,
        disc["commit"] + ":refs/heads/" + DISC_BRANCH, env=env)
    require(remote_ref(PROOF_BRANCH) == weights["commit"] and remote_ref(DISC_BRANCH) == disc["commit"],
            "both exact owned refs published")
    result = {"verdict": "PUBLISHED_TWO_OWNED_REFS", "candidate_report_sha256": digest(raw_report),
              "candidate_artifact": artifact, "weights": weights, "disc": disc,
              "main_updated": False, "lean_build_performed": False,
              "main_observed_after_publication": remote_ref("main")}
    directory = output / "publication"
    directory.mkdir()
    (directory / "publication.json").write_bytes(encoded(result))
    print(json.dumps({key: value for key, value in result.items() if key != "candidate_artifact"}, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=["prepare", "publish"])
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--automation", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--candidate-report-sha256")
    parser.add_argument("--candidate-artifact-id", type=int)
    parser.add_argument("--candidate-artifact-digest")
    args = parser.parse_args()
    raw = args.manifest.read_bytes()
    manifest = strict_json(raw)
    require(manifest["schema"] == "db7a-reviewed-source-publication/v1"
            and manifest["publication_ready"] is True, "explicit fully reviewed publication manifest")
    (prepare if args.phase == "prepare" else publish)(args, manifest, raw)


if __name__ == "__main__":
    main()
