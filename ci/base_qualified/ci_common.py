"""Explicit identity boundary for the disposable qualified BASE validation job."""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

SCRIPTS = Path(__file__).resolve().parent
SPEC = json.loads((SCRIPTS / "expected-sources.json").read_text())
SOURCE_HEAD = SPEC["source_commit"]
BASE = Path("/workspace/scratch/33b22a72589c")
REPO = BASE / "unit-vector-flows-lean"
BUILD = BASE / "build"
TOOLCHAIN = Path("/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux")
BINARY_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
BRANCH = "codex/validate-base-qualified-cache-20261207-f409"
WORKFLOW = ".github/workflows/jain-f409-base-qualified.yml"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
EVIDENCE = BUILD / "evidence-f409"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    path = Path(path)
    before = path.stat()
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    after = path.stat()
    sig = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    require(sig(before) == sig(after), "File changed while hashing: " + str(path))
    return value.hexdigest()


def blob(path):
    data = Path(path).read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def guard(prepared=True):
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux", "Only an isolated hosted Linux job may run this control")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "pull_request", "Unexpected repository or event")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    pr = event["pull_request"]
    require(pr["head"]["ref"] == BRANCH and pr["head"]["repo"]["full_name"] == REPOSITORY
            and pr["base"]["repo"]["full_name"] == REPOSITORY and pr["base"]["ref"] == "main",
            "Unexpected validation branch, base, or fork")
    helper = Path(os.environ["F409_HELPER_ROOT"]).resolve()
    require(subprocess.check_output(["git", "-C", str(helper), "rev-parse", "HEAD"], text=True).strip()
            == pr["head"]["sha"], "Control checkout differs from the exact PR head")
    require(re.fullmatch(r"[0-9a-f]{40}", SOURCE_HEAD), "Missing immutable proof source")
    require(SPEC["schema"] == "f409-base-qualified-scope/v1"
            and SPEC["action"] == "ordinary-low-dimensional-compactification--base-index-two-breaking",
            "Unexpected scope or mathematical action")
    roots = SPEC["targets"]
    require(len(roots) == len(set(roots)) == 7
            and all(m.startswith("JainFirst.Unconditional.NativeBaseIndexTwoBreaking.") for m in roots),
            "Fresh owned-root inventory differs")
    require(set(SPEC["files"]) == {m.replace(".", "/") + ".lean" for m in roots}, "Owned source map differs")
    require(SPEC["audit_module"] in roots and SPEC["consumer_module"] in roots
            and not set(roots) & set(SPEC["dependencies"]), "Owned roots overlap inherited dependencies")
    require(sha(SCRIPTS / "expected-sources.json") == os.environ.get("F409_SCOPE_SHA256"),
            "Frozen source scope differs from the reviewed workflow")
    manifest = SCRIPTS / "control-files.json"
    require(sha(manifest) == os.environ.get("F409_CONTROL_MANIFEST_SHA256"), "Control manifest differs")
    controls = json.loads(manifest.read_text())
    require(controls["schema"] == "f409-executed-control-files/v1", "Unknown control inventory")
    for name, value in controls["files"].items():
        require(Path(name).name == name and sha(SCRIPTS / name) == value,
                "Executed control bytes differ: " + name)
    require(sha(SCRIPTS / "transitive-source-replay-policy.json") == SPEC["source_replay"]["policy_sha256"],
            "Original replay policy differs")
    require(blob(SCRIPTS / "common_ci.py") == SPEC["control_driver"]["git_blob"]
            and sha(SCRIPTS / "common_ci.py") == SPEC["control_driver"]["sha256"], "External common driver differs")
    if prepared:
        require(sha(SCRIPTS / "ImportHeaders.lean") == sha(SCRIPTS / "ImportHeaders.lean.txt")
                and sha(SCRIPTS / "new-targets.txt") == sha(SCRIPTS / "targets.txt"),
                "Runtime parser/target copies differ from pinned control bytes")
        marker = json.loads((BASE / ".f409-qualified-owned.json").read_text())
        require(marker["run_id"] == os.environ["GITHUB_RUN_ID"]
                and marker["run_attempt"] == os.environ["GITHUB_RUN_ATTEMPT"]
                and marker["source_commit"] == SOURCE_HEAD, "Workspace belongs to another job/source")
        require(subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip()
                == SOURCE_HEAD, "Immutable proof checkout changed")
        require(subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD^{tree}"], text=True).strip()
                == SPEC["source_tree"], "Immutable proof tree changed")
        require(sha(TOOLCHAIN / "bin/lean") == BINARY_SHA, "Compiler identity changed")
        for path, value in SPEC["proof_files"].items():
            require(sha(REPO / path) == value["sha256"] and blob(REPO / path) == value["git_blob"],
                    "Pinned proof/control source changed: " + path)
        require({p: sha(REPO / p) for p in SPEC["configuration_files"]} == SPEC["configuration_files"],
                "Root configuration changed")
    return event


def compiler_environment():
    env = os.environ.copy()
    for key in list(env):
        if key.startswith(("MATHLIB_CACHE_", "LAKE_CACHE_")) or key in {
            "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_CONFIG", "LAKE_ARTIFACT_CACHE",
            "LAKE_RESTORE_ARTIFACTS", "LEAN", "JAIN_REAL_LEAN", "JAIN_LEAN_CACHE",
        }:
            env.pop(key)
    packages = [p["name"] for p in json.loads((REPO / "lake-manifest.json").read_text())["packages"]]
    roots = [REPO] + [REPO / ".lake/packages" / p for p in packages]
    env.update(PATH=str(TOOLCHAIN / "bin") + os.pathsep + env.get("PATH", ""),
               LEAN_PATH=os.pathsep.join(str(p / ".lake/build/lib/lean") for p in roots),
               LEAN_SRC_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS="1",
               LEAN=str(TOOLCHAIN / "bin/lean"), JAIN_REAL_LEAN=str(TOOLCHAIN / "bin/lean"))
    return env
