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
import os
from pathlib import Path
import re
import subprocess
import tarfile


BLOCK_SIZE = 1024 * 1024
SENSITIVE_NAMES = ("private", "download-token", "signed")
CANONICAL_LEAN_MEMBER = re.compile(
    r"^JainFirst(?:\.[A-Za-z_][A-Za-z0-9_']*)+\."
    r"(?:json|log|lean|olean(?:\.private|\.server)?|ilean|ir(?:\.sig)?)$")
CREDENTIAL_PATTERNS = (
    re.compile(rb"(?:[?&]|%3f|%26|\\u003f|\\u0026)"
               rb"(?:x-amz-(?:credential|signature|security-token)|"
               rb"x-goog-(?:credential|signature)|sig|signature|access_token|token)"
               rb"(?:=|%3d|\\u003d)[^&\s\"'<>\\]{8,}", re.IGNORECASE),
    re.compile(rb"(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,})"),
)


def sensitive_name(path):
    # Mathematical module names such as TrineSignedIntersection are legitimate
    # receipt/log names. Their contents are still scanned before inclusion.
    if CANONICAL_LEAN_MEMBER.fullmatch(path.name) or path.name.endswith(".olean.private"):
        return False
    return any(marker in path.name.lower() for marker in SENSITIVE_NAMES)


def signature(stat):
    return stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns


class CheckedReader:
    """Hash and inspect streamed bytes without retaining complete file bodies."""

    def __init__(self, stream, member, scan=True):
        self.stream, self.member, self.scan = stream, member, scan
        self.hasher = hashlib.sha256()
        self.bytes = 0
        self.tail = b""

    def read(self, size=-1):
        data = self.stream.read(size)
        if self.scan and data:
            window = self.tail + data
            if any(pattern.search(window) for pattern in CREDENTIAL_PATTERNS):
                # Never echo the matching bytes or signed URL.
                raise ValueError(f"Potential credential material in evidence member: {self.member}")
            self.tail = window[-8192:]
        self.hasher.update(data)
        self.bytes += len(data)
        return data

    def result(self):
        return {"sha256": self.hasher.hexdigest(), "bytes": self.bytes}


def inspect_file(path, member, scan=True):
    with path.open("rb") as stream:
        before = signature(os.fstat(stream.fileno()))
        reader = CheckedReader(stream, member, scan=scan)
        while reader.read(BLOCK_SIZE):
            pass
        if signature(os.fstat(stream.fileno())) != before or signature(path.stat()) != before:
            raise ValueError(f"Evidence input changed while inspecting: {member}")
    return reader.result(), before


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
    excluded_sensitive_members = 0

    def add(name, path):
        nonlocal excluded_sensitive_members
        if sensitive_name(path):
            excluded_sensitive_members += 1
            return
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

    files, signatures = {}, {}
    for name, path in selected.items():
        files[name], signatures[name] = inspect_file(path, name)
    metadata = {
        "schema": "jain-relative-moving-sections-evidence/v1",
        "action": spec["action"],
        "action_status": "Open",
        "source_commit": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip(),
        "source_worktree_status": subprocess.check_output(
            ["git", "status", "--porcelain"], cwd=repo, text=True),
        "acceptance": "Transport only; inspect exact compiler receipts and independent reviews.",
        "excluded_sensitive_members": excluded_sensitive_members,
        "modules": modules,
        "files": files,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    pending = args.output.with_suffix(args.output.suffix + ".tmp")
    try:
        with pending.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as zipped:
            with tarfile.open(fileobj=zipped, mode="w") as archive:
                content = json.dumps(metadata, indent=2, sort_keys=True).encode() + b"\n"
                manifest = CheckedReader(io.BytesIO(content), "manifest.json")
                info = tarfile.TarInfo("manifest.json")
                info.size, info.mode, info.mtime = len(content), 0o644, 0
                archive.addfile(info, manifest)
                for name, path in sorted(selected.items()):
                    with path.open("rb") as stream:
                        if signature(os.fstat(stream.fileno())) != signatures[name]:
                            raise ValueError(f"Evidence input changed before packaging: {name}")
                        reader = CheckedReader(stream, name)
                        info = tarfile.TarInfo(name)
                        info.size, info.mode, info.mtime = files[name]["bytes"], 0o644, 0
                        archive.addfile(info, reader)
                        if (reader.read(1) or reader.result() != files[name]
                                or signature(os.fstat(stream.fileno())) != signatures[name]
                                or signature(path.stat()) != signatures[name]):
                            raise ValueError(f"Evidence input changed while packaging: {name}")
    except BaseException:
        pending.unlink(missing_ok=True)
        raise
    pending.replace(args.output)
    archive_record, _ = inspect_file(args.output, "completed-archive", scan=False)
    result = {"archive": str(args.output.resolve()),
              **archive_record, "members": len(files) + 1}
    args.output.with_suffix(args.output.suffix + ".json").write_text(
        json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
