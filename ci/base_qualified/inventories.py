"""Complete source/control and physical compiled inventories for each phase."""
import json
import os
from pathlib import Path
import subprocess
from ci_common import REPO, BUILD, TOOLCHAIN, SCRIPTS, SPEC, PARTS, EVIDENCE, sha, require, write_json

ARTIFACT_SUFFIXES = PARTS + (".so", ".dylib", ".dll")


def control_inputs():
    names = [*json.loads((SCRIPTS / "control-files.json").read_text())["files"], "control-files.json"]
    helper = Path(os.environ["F409_HELPER_ROOT"]) / "ci/base_qualified"
    paths = {root / name for root in (SCRIPTS, helper) for name in names}
    paths.update((BUILD / "ImportHeaders.lean", BUILD / "new-targets.txt",
                  EVIDENCE / "executed-workflow.yml"))
    return {str(p): sha(p) for p in sorted(paths)}


def source_inputs():
    paths = set()
    for root in [REPO, *sorted((REPO / ".lake/packages").glob("*"))]:
        if not root.is_dir():
            continue
        tracked = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"], cwd=root)
        for name in tracked.decode().split("\0"):
            if name:
                paths.add(root / name)
        paths.update(root / name for name in ("lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json")
                     if (root / name).is_file())
    paths.update(REPO / name for name in SPEC["proof_files"])
    paths.update((REPO / "ci/lean/contributions").glob("*f409.json"))
    paths.update((REPO / ".github/workflows").glob("*f409*.yml"))
    return {str(p): sha(p) for p in sorted(paths)}


def search_paths():
    packages = [p["name"] for p in json.loads((REPO / "lake-manifest.json").read_text())["packages"]]
    return [REPO / ".lake/build/lib/lean",
            *(REPO / ".lake/packages" / p / ".lake/build/lib/lean" for p in packages),
            TOOLCHAIN / "lib/lean"]


def compiled_inputs():
    paths = set()
    for root in search_paths():
        if not root.is_dir():
            continue
        files = [p for p in root.rglob("*") if p.is_file()]
        stems = {(p.parent, p.stem) for p in files if p.suffix == ".olean"}
        for path in files:
            companion = any((path.parent, path.name[:i]) in stems for i, char in enumerate(path.name) if char == ".")
            if companion or path.name.endswith(ARTIFACT_SUFFIXES):
                paths.add(path)
    return {str(p): sha(p) for p in sorted(paths)}


def shards(name, values):
    entries = sorted(values.items())
    destination = EVIDENCE / name
    require(not destination.exists(), "Refusing to overwrite inventory shards: " + name)
    destination.mkdir()
    for number, offset in enumerate(range(0, len(entries), 500)):
        write_json(destination / f"part-{number:04d}.json", {"source_commit": SPEC["source_commit"],
                   "inventory": name, "sha256": dict(entries[offset:offset + 500])})


def record_phase(name):
    values = {"source_inputs": source_inputs(), "compiled_inputs": compiled_inputs(), "control_inputs": control_inputs()}
    for key, value in values.items():
        write_json(EVIDENCE / f"{name}-{key}.json", value)
    return values, {key: sha(EVIDENCE / f"{name}-{key}.json") for key in values}
