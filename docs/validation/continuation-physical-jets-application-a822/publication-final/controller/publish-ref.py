#!/usr/bin/env python3
"""Publish only the locally checked text-only candidate to its isolated branch."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess

INPUT = "50f2ea3f66a0060104d62bc20ee336ff7e37d478"
BRANCH = "codex/continuation-physical-jets-publication-a822"
FIVE = {
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json", "blueprint/index.html",
    "blueprint/dependency_graph.svg",
}
def require(ok, message):
    if not ok:
        raise ValueError(message)
def main(args):
    repo = Path(args.repo).resolve()
    out = Path(args.output).resolve()
    require(not out.is_relative_to(repo), "Reports must be outside source checkout")
    def git(*words, env=None):
        return subprocess.check_output(["git", "-C", str(repo), *words], env=env).decode().strip()
    replay = json.loads((out / "replay-result.json").read_text())
    source = json.loads((out / "source-check.json").read_text())
    scope = json.loads((out / "blueprint-scope-final.json").read_text())
    candidate = git("rev-parse", "HEAD")
    require(replay["candidate_commit"] == source["candidate_commit"] == scope["candidate_commit"] == candidate,
            "The actual candidate differs between reports")
    require(replay["source_commit"] == INPUT, "Replay input changed")
    require(source["status"] == "actual-tree-and-source-identity-passed", "Source identity check did not pass")
    require(scope["scope_check_passed"], "Commit-based scope guard did not pass")
    require(not replay["new_kernel_check_claimed"] and not replay["binary_replica_claimed"],
            "Unexpected acceptance claim")
    require(git("rev-list", "--parents", "-n", "1", candidate).split()[1:] == [INPUT],
            "Candidate is not a one-parent child of the reviewed input")
    require(set(git("diff", "--name-only", INPUT, candidate).splitlines()) == FIVE,
            "The actual push would change anything beyond five blueprint files")
    require(git("status", "--porcelain=v1", "--untracked-files=normal") == "", "Checkout changed after validation")
    destination = "https://github.com/gexahedron/unit-vector-flows-lean.git"
    require(git("remote", "get-url", "origin") == destination,
            "Wrong repository fetch destination")
    require(git("remote", "get-url", "--push", "--all", "origin").splitlines() == [destination],
            "Wrong or ambiguous repository push destination")
    for record in replay["files"]:
        data = (repo / record["path"]).read_bytes()
        require(hashlib.sha256(data).hexdigest() == record["sha256"], "Output changed after replay")
    ref = "refs/heads/" + BRANCH
    prior = git("ls-remote", "--refs", "origin", ref).split()
    require(prior == [INPUT, ref], "Isolated candidate branch moved; stop for review")
    token = os.environ.get("GITHUB_TOKEN")
    require(bool(token), "Workflow repository token is absent")
    push_env = {key: value for key, value in os.environ.items()
        if not key.startswith(("GIT_TRACE", "GIT_CONFIG_KEY_", "GIT_CONFIG_VALUE_"))
        and key not in {"GIT_CURL_VERBOSE", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_COUNT"}}
    push_env["GIT_CONFIG_COUNT"] = "2"
    push_env["GIT_CONFIG_KEY_0"] = "http.https://github.com/gexahedron/unit-vector-flows-lean.git.extraheader"
    push_env["GIT_CONFIG_VALUE_0"] = "AUTHORIZATION: basic " + base64.b64encode(("x-access-token:" + token).encode()).decode()
    push_env["GIT_CONFIG_KEY_1"] = "credential.helper"
    push_env["GIT_CONFIG_VALUE_1"] = ""
    require(git("remote", "get-url", "--push", "--all", "origin", env=push_env).splitlines() == [destination],
            "Effective push destination changed after environment isolation")
    git("push", "origin", candidate + ":" + ref, env=push_env)
    require(git("ls-remote", "--refs", "origin", ref).split() == [candidate, ref],
            "Published branch did not read back as the checked candidate")
    receipt = {
        "schema": "jain-a822-text-only-candidate-publication-v1",
        "candidate_commit": candidate, "candidate_tree": git("rev-parse", candidate + "^{tree}"),
        "input_commit": INPUT, "branch": BRANCH,
        "normal_non_force_push": True, "blueprint_changes": sorted(FIVE),
        "new_compiled_archive_download_or_binary_publication": False,
        "review_report_sha256": {name: hashlib.sha256((out / name).read_bytes()).hexdigest()
            for name in ("replay-result.json", "source-check.json", "blueprint-scope-final.json")},
        "status": "isolated-checked-text-candidate-published-pending-independent-final-review",
    }
    (out / "publication-result.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, indent=2))
if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True)
    p.add_argument("--output", required=True)
    main(p.parse_args())
