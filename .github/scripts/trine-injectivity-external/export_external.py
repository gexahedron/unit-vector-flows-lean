#!/usr/bin/env python3
"""Export only the 130 requested external modules from the exact official cache.

The established official-cache bootstrap implementation is retained byte-for-byte.
Only its plan provider is specialized to this already pinned external-source closure.
Every inherited package/source/compiler/six-part/no-proof-build guard remains active.
"""

import json
import os
from pathlib import Path
import re
import shutil
import sys

from ci_common import BASE, REPO, BUILD, TOOLCHAIN, SCRIPTS, SPEC, PARTS
from ci_common import guard, require, sha, write_json
from bootstrap_external import Bootstrap, CONFIG_NAMES, PINS

MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
HEX256 = re.compile(r"[0-9a-f]{64}\Z")
MAX_PART_BYTES = 480 * 1024 * 1024
MAX_PARTS = 8


def requests():
    request = json.loads((SCRIPTS / "requested-artifacts.json").read_text())
    modules = request["modules"]
    require(len(modules) == SPEC["expected_module_count"] == 130
            and len({row["module"] for row in modules}) == 130,
            "Expected exactly 130 distinct requested modules")
    require(sorted(row["module"] for row in modules) == SPEC["targets"],
            "Requested module inventory changed")
    for row in modules:
        require(MODULE.fullmatch(row["module"]) and row["module"].startswith("TauCeti.")
                and HEX256.fullmatch(row["source_sha256"])
                and len(row["parts"]) == 6 and set(row["parts"]) == set(PARTS),
                "Malformed or non-TauCeti module request")
    require(len(request["expected_parts"]) == SPEC["expected_direct_part_count"] == 102,
            "Expected all 102 known direct six-part hashes")
    return request


class ExternalSupplement(Bootstrap):
    def plan(self):
        closure = json.loads((SCRIPTS / "external-closure.json").read_text())
        require(len(closure) == SPEC["expected_external_closure_count"] == 5362,
                "Reviewed external closure count changed")
        request = requests()
        allowed_roots = {self.repo, *(self.packages / name for name in PINS)}
        for module, row in closure.items():
            require(MODULE.fullmatch(module) and row["package"] in PINS
                    and HEX256.fullmatch(row["source_sha256"])
                    and isinstance(row["imports"], list)
                    and all(isinstance(dep, str) and MODULE.fullmatch(dep) for dep in row["imports"]),
                    f"Invalid external planning record: {module}")
            root = self.packages / row["package"]
            source = root.joinpath(*module.split(".")).with_suffix(".lean")
            require(source.is_file() and not source.is_symlink()
                    and source.resolve().is_relative_to(root.resolve())
                    and sha(source) == row["source_sha256"],
                    f"Pinned external source mismatch: {module}")
            self.nodes[module] = {
                "root": str(root), "source": str(source), "imports": row["imports"],
                "output": str(root / ".lake/build/lib/lean" /
                              Path(*module.split(".")).with_suffix(".olean"))}
        for row in request["modules"]:
            require(row["module"] in closure and closure[row["module"]]["package"] == "TauCeti"
                    and closure[row["module"]]["source_sha256"] == row["source_sha256"],
                    f"Requested module not bound to the exact closure: {row['module']}")
        sources = {Path(node["source"]) for node in self.nodes.values()}
        for root in allowed_roots:
            sources.update(root / name for name in CONFIG_NAMES if (root / name).is_file())
        sources.update(p for p in SCRIPTS.iterdir() if p.is_file())
        self.source_snapshot = {str(path): sha(path) for path in sorted(sources)}
        write_json(self.record_dir / "source-config-before.json", self.source_snapshot)
        self.record.update(
            plan_kind="Frozen external-only source closure; no Lean project planner or proof compiler",
            closure_sha256=SPEC["external_closure_sha256"], closure_count=len(self.nodes),
            request_sha256=SPEC["requested_artifacts_sha256"], requested_module_count=130)


def export(task):
    guard()
    request = requests()
    inventory = json.loads((task.record_dir / "external-artifacts.json").read_text())
    require(task.record["status"] == "ready" and task.record["all_six_external_parts"]
            and task.record["sources_and_configurations_unchanged"],
            "Official cache bootstrap did not finish its complete checks")
    expected = request["expected_parts"]
    prefix = ".lake/packages/TauCeti/.lake/build/lib/lean/"
    observed_direct = {}
    for relative, digest in expected.items():
        require(relative.startswith(prefix) and HEX256.fullmatch(digest), "Malformed expected cache path")
        relative_path = Path(relative)
        require(not relative_path.is_absolute() and ".." not in relative_path.parts,
                "Unsafe expected cache path")
        path = REPO / relative_path
        require(path.is_file() and not path.is_symlink()
                and path.resolve().is_relative_to((REPO / ".lake/packages/TauCeti").resolve()),
                f"Missing or unsafe direct external output: {relative}")
        observed_direct[relative] = sha(path)
        require(observed_direct[relative] == digest, f"Historical direct external bytes differ: {relative}")
    require(len([name for name in expected if name.endswith(".olean")]) == 17,
            "Direct known-module count changed")
    output = BASE / "export"
    require(not output.exists(), "Refusing to overwrite an existing export")
    metadata = output / "metadata"
    metadata.mkdir(parents=True)
    exported = {}
    part = 0
    part_bytes = 0
    file_records = []
    for row in sorted(request["modules"], key=lambda x: x["module"]):
        module = row["module"]
        source_row = inventory[module]
        require(source_row["source_sha256"] == row["source_sha256"]
                and set(source_row["artifacts"]) == set(PARTS),
                f"Official inventory differs from the requested source/parts: {module}")
        exported[module] = {"source_sha256": row["source_sha256"], "artifacts": {}}
        for suffix in PARTS:
            recorded = source_row["artifacts"][suffix]
            source = Path(recorded["path"])
            expected_source = REPO / ".lake/packages/TauCeti/.lake/build/lib/lean" / Path(*module.split("."))
            expected_source = Path(str(expected_source) + suffix)
            require(source == expected_source and source.is_file() and not source.is_symlink()
                    and source.resolve().is_relative_to((REPO / ".lake/packages/TauCeti").resolve()),
                    f"Unsafe official output path: {module}{suffix}")
            size = source.stat().st_size
            require(size == recorded["bytes"] and sha(source) == recorded["sha256"],
                    f"Official output changed before export: {module}{suffix}")
            require(size <= MAX_PART_BYTES, "A single external output exceeds the bounded upload part")
            if part_bytes and part_bytes + size > MAX_PART_BYTES:
                part += 1
                part_bytes = 0
            require(part < MAX_PARTS, "External supplement exceeds the eight bounded upload parts")
            relative = Path("artifacts") / Path(*module.split("."))
            relative = Path(str(relative) + suffix)
            destination = output / f"part-{part:02d}" / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, destination)
            require(not destination.is_symlink() and destination.stat().st_size == size
                    and sha(destination) == recorded["sha256"] and sha(source) == recorded["sha256"],
                    f"Byte-preserving export failed: {module}{suffix}")
            exported[module]["artifacts"][suffix] = {
                "path": str(relative), "sha256": recorded["sha256"], "bytes": size}
            file_records.append({"part": part, "path": str(relative),
                                 "sha256": recorded["sha256"], "bytes": size})
            part_bytes += size
    require(len(exported) == 130 and len(file_records) == 780, "Wrong exact export inventory")
    write_json(metadata / "external-artifacts.json", exported)
    write_json(metadata / "direct-checkpoint-comparison.json", {
        "status": "matched", "modules": 17, "parts": 102, "observed_sha256": observed_direct})
    for name in ("ci-prepare.json", "disk-preflight.json"):
        shutil.copyfile(BUILD / name, metadata / name)
    for name in ("provenance.json", "source-config-before.json", "source-config-after.json",
                 "external-targets.json", "missing-external-parts.json", "lake-config.toml"):
        shutil.copyfile(task.record_dir / name, metadata / name)
    for name in ("expected-sources.json", "requested-artifacts.json", "external-closure.json"):
        shutil.copyfile(SCRIPTS / name, metadata / name)
    shutil.copytree(task.logs, metadata / "bootstrap-logs")
    write_json(metadata / "export-provenance.json", {
        "schema": "jain-trine-injectivity-external-supplement/v1", "status": "exported",
        "source_commit": SPEC["source_commit"], "compiler_sha256": SPEC["compiler_sha256"],
        "TauCeti_revision": PINS["TauCeti"][1], "configuration_files": SPEC["configuration_files"],
        "request_sha256": SPEC["requested_artifacts_sha256"],
        "external_closure_sha256": SPEC["external_closure_sha256"],
        "upstream_bootstrap_sha256": SPEC["upstream_bootstrap_sha256"],
        "external_inventory_sha256": sha(metadata / "external-artifacts.json"),
        "bootstrap_provenance_sha256": sha(metadata / "provenance.json"),
        "source_config_before_sha256": sha(metadata / "source-config-before.json"),
        "source_config_after_sha256": sha(metadata / "source-config-after.json"),
        "module_count": 130, "artifact_part_count": 780, "known_direct_parts_matched": 102,
        "upload_part_count": part + 1, "maximum_upload_part_raw_bytes": MAX_PART_BYTES,
        "part_files": file_records,
        "ci": task.record["ci"], "external_proof_build_fallback": False,
        "scope": "Official pinned external-cache supplement. No project-source compilation, "
                 "fresh inherited proof-kernel replay, or blueprint proof-status acceptance."})
    require(sum(path.stat().st_size for path in metadata.rglob("*") if path.is_file())
            <= MAX_PART_BYTES, "Metadata artifact exceeds the bounded upload limit")
    # All source/configuration/producer output checks are repeated after copying.
    require({path: sha(Path(path)) for path in task.source_snapshot} == task.source_snapshot,
            "Source/configuration changed during export")
    for relative, digest in expected.items():
        require(sha(REPO / relative) == digest, "Known direct external output changed during export")
    guard()
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        stream.write(f"part_count={part + 1}\n")
    print(f"Exported 130 modules / 780 exact parts in {part + 1} bounded artifacts", flush=True)


def main():
    guard()
    task = ExternalSupplement()
    try:
        task.checkout_packages()
        task.plan()
        task.fetch()
        task.finish()
        export(task)
    except Exception as error:
        task.record.update(status="blocked", error=str(error))
        task.save()
        raise


if __name__ == "__main__":
    main()
