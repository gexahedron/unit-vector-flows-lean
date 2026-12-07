#!/usr/bin/env python3
"""Encode an explicit bounded set of repository-ready blueprint files.

This is byte-preserving transport only. It neither grants proof acceptance nor
writes GitHub. It can also transport outputs of a later separately reviewed
blueprint/build.py step using that step's exact path allowlist and context.
"""
import argparse
import base64
import hashlib
import json
from pathlib import Path, PurePosixPath
import stat

CHUNK_BYTES = 12 * 1024
MAX_FILE_BYTES = 16 * 1024 * 1024
MAX_TOTAL_BYTES = 32 * 1024 * 1024

def require(ok, message):
    if not ok:
        raise ValueError(message)

def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    def invalid(value):
        raise ValueError("Nonfinite JSON: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)

def dump(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))

def main(args):
    root = args.root.resolve(strict=True)
    paths = unique_json(args.paths.read_bytes())
    context = unique_json(args.context.read_bytes())
    require(isinstance(paths, list) and paths and len(paths) == len(set(paths))
            and all(isinstance(path, str) for path in paths), "Expected a unique explicit output path list")
    require(isinstance(context, dict) and context, "Expected producing-step context")
    entries, contents, total = [], [], 0
    for relative in sorted(paths):
        path = PurePosixPath(relative)
        require(not path.is_absolute() and ".." not in path.parts and str(path) == relative
                and (path.parts[0] == "blueprint" or relative in {"README.md", "leftover_plan.md"}),
                "Output must be in blueprint or an explicitly allowed root summary")
        target = root / relative
        require(target.resolve(strict=True).is_relative_to(root), "Output escapes the chosen root")
        for parent in (target, *target.parents):
            if parent == root:
                break
            require(not parent.is_symlink(), "Refusing a linked output path")
        require(stat.S_ISREG(target.lstat().st_mode), "Output is not a regular file")
        size = target.stat().st_size
        require(size <= MAX_FILE_BYTES, "Output exceeds the per-file transport bound")
        total += size
        require(total <= MAX_TOTAL_BYTES, "Outputs exceed the total transport bound")
        with target.open("rb") as stream:
            raw = stream.read(MAX_FILE_BYTES + 1)
        require(len(raw) == size and target.stat().st_size == size, "Output size changed during transport snapshot")
        encoded = base64.b64encode(raw).decode("ascii")
        chunks = [encoded[i:i + CHUNK_BYTES * 4 // 3] for i in range(0, len(encoded), CHUNK_BYTES * 4 // 3)]
        if not chunks:
            chunks = [""]
        entries.append({"path": relative, "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                        "base64_characters": len(encoded), "chunks": len(chunks)})
        contents.append(chunks)
    manifest = {"schema": "continuation-universal-file-transport/v1", "context": context,
                "files": entries, "total_bytes": total,
                "scope": "Transport only. The producing workflow and its independent verification report determine acceptance."}
    raw_manifest = dump(manifest)
    print("CONTINUATION_EVIDENCE_EXPORT_MANIFEST " + raw_manifest, flush=True)
    count = 0
    for file_index, chunks in enumerate(contents):
        for chunk_index, data in enumerate(chunks):
            print("CONTINUATION_EVIDENCE_EXPORT_CHUNK " + dump(
                {"file": file_index, "chunk": chunk_index, "data": data}), flush=True)
            count += 1
    print("CONTINUATION_EVIDENCE_EXPORT_COMPLETE " + dump(
        {"manifest_sha256": hashlib.sha256(raw_manifest.encode()).hexdigest(),
         "files": len(entries), "chunks": count, "total_bytes": total}), flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--paths", type=Path, required=True)
    parser.add_argument("--context", type=Path, required=True)
    main(parser.parse_args())
