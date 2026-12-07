#!/usr/bin/env python3
"""Publish the already reviewed local Git tree to one isolated output branch."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess

REPOSITORY = "gexahedron/unit-vector-flows-lean"
CI_BRANCH = "codex/local-fullness-hosted-recovery-20261207-e553"
OUTPUT_BRANCH = "codex/local-fullness-final-publication-output-20261207-e553"
BASE = "f11462a0c99970999fcee83efeed265c4ed96ca6"
INTEGRATED_MAIN = "061a31d4d456b8d44fb4d56cb4e1cef3dcc6f8f0"
INTEGRATION = "efecb230ee225c92de7d37b08ffb75ae7efc813f"
COMMIT = "1bb1d12d3ac3ab74d37e66d127cd2e6bdbc3d14e"
TREE = "cc520de24f174f9f36cafa22d3853d9b4b5bcc28"
BUNDLE_REF = "refs/heads/codex/e553-final-local-fullness-integration-v5"
BUNDLE_SHA256 = "c76e2c25adcd1dc27ff07affecdb07327f181c00c8ef7dd9515b519b5bc0d183"
BUNDLE_BYTES = 263444
OWNED_SOURCES = {
    "JainFirst/Analysis/NativeCurveLocalFullness.lean",
    "JainFirst/Native/StripChartIndexTwoRealCoordinate.lean",
    "JainFirst/Native/StripChartKernelBoundRealCoordinate.lean",
    "JainFirst/Pairwise/NativeBaseStageLocalFullnessKernel.lean",
    "JainFirst/Pairwise/NativeBaseStageLocalFullnessProduct.lean",
    "JainFirst/Pairwise/NativeCoherentGluingLocalFullnessAllStages.lean",
    "JainFirst/Pairwise/NativeCoherentGluingLocalFullnessAudit.lean",
    "JainFirst/Pairwise/NativeCoherentGluingLocalFullnessBase.lean",
    "JainFirst/Pairwise/NativeCoherentGluingLocalFullnessStage.lean",
    "JainFirst/Pairwise/NativeCoherentGluingLocalFullnessTrine.lean",
}
EXPECTED_PATHS = {
    "blueprint/atomic/catalogue.json", "blueprint/atomic/manifest.json",
    "blueprint/coordination.md", "blueprint/dependency_graph.svg",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/evidence/native-coherent-local-fullness-acceptance.json",
    "blueprint/evidence/native-coherent-local-fullness-before.json",
    "blueprint/evidence/native-coherent-local-fullness-layout-transition.json",
    "blueprint/evidence/native-coherent-local-fullness-review.md",
    "blueprint/evidence/native-coherent-local-fullness.json",
    "blueprint/evidence/native-coherent-local-fullness.md",
    "blueprint/evidence/native-coherent-local-fullness/accept_native_local_fullness_hosted.py",
    "blueprint/evidence/native-coherent-local-fullness/independent-code-review.md",
    "blueprint/evidence/native-coherent-local-fullness/recovery_provider_archive.py",
    "blueprint/frozen.json", "blueprint/frozen.lock.json",
    "blueprint/frozen_layout.json", "blueprint/index.html",
    "blueprint/math-references.json", "blueprint/milestones.json",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    support = Path(__file__).resolve().parent
    repo = support.parent.parent
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    pr = event["pull_request"]
    require(os.environ["GITHUB_REPOSITORY"] == REPOSITORY, "Wrong repository")
    require(event["number"] == 52, "Wrong pull request")
    require(pr["head"]["repo"]["full_name"] == REPOSITORY, "Fork input rejected")
    require(pr["head"]["ref"] == CI_BRANCH, "Wrong automation branch")
    token = os.environ.pop("JAIN_PUBLICATION_GITHUB_TOKEN")
    safe_env = os.environ.copy()

    def git(*args, env=None):
        return subprocess.check_output(
            ["git", *args], cwd=repo, env=safe_env if env is None else env,
            text=True,
        ).strip()

    require(git("rev-parse", "HEAD") == pr["head"]["sha"], "Wrong automation checkout")
    require(not git("status", "--porcelain"), "Automation checkout is not clean")
    require(git("remote", "get-url", "origin") == "https://github.com/" + REPOSITORY,
            "Unexpected origin")
    for prerequisite in (BASE, INTEGRATED_MAIN):
        require(git("rev-parse", prerequisite + "^{commit}") == prerequisite,
                "Missing prerequisite")

    bundle = support / "final-publication.bundle"
    raw = bundle.read_bytes()
    require(len(raw) == BUNDLE_BYTES, "Bundle size mismatch")
    require(hashlib.sha256(raw).hexdigest() == BUNDLE_SHA256, "Bundle digest mismatch")
    require(git("bundle", "list-heads", str(bundle)) == COMMIT + " " + BUNDLE_REF,
            "Unexpected bundle ref")
    git("bundle", "verify", str(bundle))
    git("fetch", "--no-tags", str(bundle), BUNDLE_REF)
    require(git("rev-parse", "FETCH_HEAD") == COMMIT, "Wrong imported commit")
    require(git("rev-parse", COMMIT + "^{tree}") == TREE, "Wrong reviewed tree")
    require(git("show", "-s", "--format=%P", COMMIT) == INTEGRATION,
            "Wrong metadata parent")
    require(git("show", "-s", "--format=%P", INTEGRATION) == INTEGRATED_MAIN + " " + BASE,
            "Wrong source integration parents")
    require(set(git("diff", "--name-only", INTEGRATION, COMMIT).splitlines()) == EXPECTED_PATHS,
            "Unexpected publication file scope")
    require(set(git("diff", "--name-only", INTEGRATED_MAIN, INTEGRATION).splitlines()) == OWNED_SOURCES,
            "Source integration changed more than the ten accepted sources")
    git("diff", "--quiet", BASE, INTEGRATION, "--", *sorted(OWNED_SOURCES))
    require(set(git("diff", "--name-only", INTEGRATED_MAIN, COMMIT).splitlines()) ==
            EXPECTED_PATHS | OWNED_SOURCES, "Final contribution scope mismatch")
    git("diff", "--check", INTEGRATION, COMMIT)

    output_ref = "refs/heads/" + OUTPUT_BRANCH
    before = git("ls-remote", "--heads", "origin", output_ref)
    if before:
        require(before == COMMIT + "\t" + output_ref, "Output branch already differs")
    else:
        push_env = safe_env.copy()
        require(not push_env.get("GIT_CONFIG_COUNT"), "Unexpected inherited Git config")
        push_env["GIT_CONFIG_COUNT"] = "1"
        push_env["GIT_CONFIG_KEY_0"] = "http.https://github.com/.extraheader"
        push_env["GIT_CONFIG_VALUE_0"] = "AUTHORIZATION: basic " + base64.b64encode(
            ("x-access-token:" + token).encode()).decode()
        git("push", "--porcelain", "--force-with-lease=" + output_ref + ":",
            "origin", COMMIT + ":" + output_ref, env=push_env)
    require(git("ls-remote", "--heads", "origin", output_ref) == COMMIT + "\t" + output_ref,
            "Published output ref mismatch")
    result = {
        "status": "published-exact-reviewed-tree",
        "commit": COMMIT, "tree": TREE, "base": BASE,
        "integratedMain": INTEGRATED_MAIN, "integrationHead": INTEGRATION,
        "outputBranch": OUTPUT_BRANCH,
        "bundleSha256": BUNDLE_SHA256, "bundleBytes": BUNDLE_BYTES,
        "changedFiles": sorted(EXPECTED_PATHS),
        "automationHead": pr["head"]["sha"],
        "runId": os.environ["GITHUB_RUN_ID"],
        "runAttempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "proofBranchUpdated": False, "mainUpdated": False,
    }
    result_path = Path(os.environ["RUNNER_TEMP"]) / "native-local-fullness-publication.json"
    result_path.write_text(json.dumps(result, indent=2) + "\n")
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        output.write("result-path=" + str(result_path) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
