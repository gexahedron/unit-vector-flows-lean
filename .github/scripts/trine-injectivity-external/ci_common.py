"""Identity boundary for the owned, external-cache-only PR 33 job."""

import hashlib
import json
import os
from pathlib import Path
import subprocess

SCRIPTS = Path(__file__).resolve().parent
SPEC = json.loads((SCRIPTS / "expected-sources.json").read_text())
SOURCE_HEAD = "00ca7c95da858e0cf02173a72024a5e4d7890b74"
HEAD_BRANCH = "codex/trine-injectivity-cache-transfer-20261206-60ff"
BASE_BRANCH = "main"
BASE = Path(os.environ.get("RUNNER_TEMP", "/nonexistent-not-a-hosted-runner")) / "jain-trine-external-60ff"
REPO = BASE / "unit-vector-flows-lean"
BUILD = BASE / "build"
TOOLCHAIN = BASE / "toolchain/lean-4.36.0-linux"
BINARY_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    path = Path(path)
    before = path.stat()
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(block)
    after = path.stat()
    signature = lambda x: (x.st_dev, x.st_ino, x.st_size, x.st_mtime_ns, x.st_ctime_ns)
    require(signature(before) == signature(after), f"Changed while hashing: {path}")
    return result.hexdigest()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def guard(prepared=True):
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux",
            "Only the owned isolated GitHub-hosted Linux runner is accepted")
    require(os.environ.get("GITHUB_REPOSITORY") == "gexahedron/unit-vector-flows-lean"
            and os.environ.get("GITHUB_EVENT_NAME") == "pull_request"
            and os.environ.get("GITHUB_HEAD_REF") == HEAD_BRANCH
            and os.environ.get("GITHUB_BASE_REF") == BASE_BRANCH,
            "Unexpected repository or helper-only pull request")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    require(event["number"] == 33
            and event["pull_request"]["head"]["repo"]["full_name"]
            == "gexahedron/unit-vector-flows-lean",
            "Only the same-repository owned helper PR 33 is accepted")
    require(SPEC["source_commit"] == SOURCE_HEAD and SPEC["compiler_sha256"] == BINARY_SHA,
            "Unexpected immutable source/compiler pin")
    automation = SCRIPTS.parents[2]
    require(subprocess.check_output(["git", "-C", str(automation), "rev-parse", "HEAD"],
                                    text=True).strip() == event["pull_request"]["head"]["sha"],
            "Helper checkout is not the event's exact head")
    require(sha(SCRIPTS / "requested-artifacts.json") == SPEC["requested_artifacts_sha256"]
            and sha(SCRIPTS / "external-closure.json") == SPEC["external_closure_sha256"]
            and sha(SCRIPTS / "bootstrap_external.py") == SPEC["upstream_bootstrap_sha256"],
            "Reviewed request/closure/bootstrap bytes changed")
    if prepared:
        marker = json.loads((BASE / ".trine-external-owned.json").read_text())
        require(marker == {"run_id": os.environ["GITHUB_RUN_ID"],
                           "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                           "source_commit": SOURCE_HEAD},
                "Workspace belongs to another job/source")
        require(not REPO.is_symlink() and subprocess.check_output(
            ["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip() == SOURCE_HEAD,
            "Pinned proof/configuration checkout changed")
        require(sha(TOOLCHAIN / "bin/lean") == BINARY_SHA, "Compiler identity changed")
        require({name: sha(REPO / name) for name in SPEC["configuration_files"]}
                == SPEC["configuration_files"], "Pinned root configuration changed")
