#!/usr/bin/env python3
"""Preserve exact moving-section source, diagnostics, receipts and owned outputs.

This is an evidence transport utility, not an acceptance checker. In particular,
it preserves failed/interrupted diagnostics honestly and never upgrades reused
dependency artifacts to proof acceptance. The independent audit and original
contract reviews remain separate.
"""

import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--build", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--strict-run", type=Path)
    args = parser.parse_args()
    repo, build = args.repo.resolve(), args.build.resolve()
    validation = Path("docs/validation/relative-moving-sections-0d075")
    contribution = Path("ci/lean/contributions/relative-moving-sections-0d075.json")
    spec = json.loads((repo / contribution).read_text())
    modules = spec["roots"] + spec["audits"]
    selected = {}

    def add(name, path):
        if name in selected:
            raise ValueError(f"Duplicate evidence member: {name}")
        if not path.is_file():
            raise FileNotFoundError(path)
        selected[name] = path

    def add_tree(prefix, root):
        if root.exists():
            for path in sorted(root.rglob("*")):
                if path.is_file() and "__pycache__" not in path.parts:
                    add(prefix + "/" + path.relative_to(root).as_posix(), path)

    for module in modules:
        path = Path(*module.split(".")).with_suffix(".lean")
        add("source/" + path.as_posix(), repo / path)
    for path in [contribution, Path("tools/lean/ci.py"), Path("lean-toolchain"),
                 Path("lake-manifest.json"), Path("lakefile.toml"), Path("lakefile.lean")]:
        if (repo / path).is_file():
            add("source/" + path.as_posix(), repo / path)
    add_tree("review", repo / validation)
    for path in sorted(build.iterdir()):
        if path.is_file() and path.suffix in {".py", ".log", ".json"}:
            if path.name not in {"measured-file-hashes.json", "active.json"}:
                add("build/" + path.name, path)
    for directory in ["receipts", "logs", "history", "resource-samples", "evidence-inputs"]:
        add_tree("build/" + directory, build / directory)

    suffixes = [".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig"]
    # Include the bytes actually present, without asserting that any are accepted.
    for module in modules:
        stem = Path(*module.split("."))
        for suffix in suffixes:
            path = build / "namespace" / (str(stem) + suffix)
            if path.is_file():
                add("diagnostic-owned-output/" + str(stem) + suffix, path)
    if args.strict_run:
        run = args.strict_run.resolve()
        for path in sorted(run.rglob("*")):
            if not path.is_file():
                continue
            relative = path.relative_to(run)
            if relative.parts[0] == "strict" and not any(
                    relative.as_posix() == "strict/" + module.replace(".", "/") + suffix
                    for module in modules for suffix in suffixes):
                continue
            add("common-strict-run/" + relative.as_posix(), path)

    files = {name: {"sha256": sha256(path.read_bytes()), "bytes": path.stat().st_size}
             for name, path in selected.items()}
    metadata = {
        "schema": "jain-relative-moving-sections-evidence/v1",
        "action": spec["action"],
        "action_status": "Open",
        "source_commit": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip(),
        "source_worktree_status": subprocess.check_output(
            ["git", "status", "--porcelain"], cwd=repo, text=True),
        "acceptance": "Transport only; inspect exact compiler receipts and independent reviews.",
        "modules": modules,
        "files": files,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    pending = args.output.with_suffix(args.output.suffix + ".tmp")
    with pending.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as zipped:
        with tarfile.open(fileobj=zipped, mode="w") as archive:
            content = json.dumps(metadata, indent=2, sort_keys=True).encode() + b"\n"
            entries = [("manifest.json", content)]
            for name, path in sorted(selected.items()):
                data = path.read_bytes()
                if sha256(data) != files[name]["sha256"]:
                    raise ValueError(f"Evidence input changed while packaging: {path}")
                entries.append((name, data))
            for name, data in entries:
                info = tarfile.TarInfo(name)
                info.size, info.mode, info.mtime = len(data), 0o644, 0
                archive.addfile(info, io.BytesIO(data))
    pending.replace(args.output)
    result = {"archive": str(args.output.resolve()),
              "sha256": sha256(args.output.read_bytes()),
              "bytes": args.output.stat().st_size, "members": len(files) + 1}
    args.output.with_suffix(args.output.suffix + ".json").write_text(
        json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
