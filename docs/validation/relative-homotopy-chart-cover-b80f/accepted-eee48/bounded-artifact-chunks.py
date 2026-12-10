#!/usr/bin/env python3
"""Lossless 32 KiB Git-blob transport for an already prepared owned evidence archive.
This tool verifies bytes only. It neither extracts archives nor accepts proofs.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import tempfile

CHUNK_BYTES = 32768
PAGE_CHUNKS = 64
MAX_ARCHIVE_BYTES = 16 * 1024**2
SCHEMA = "b80f-owned-evidence-chunks/v1"
HEX = re.compile(r"[0-9a-f]{64}")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()

def unique(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON key")
        value[key] = item
    return value

def load_json(data):
    require(len(data) <= 65536, "Manifest byte limit exceeded")
    return json.loads(data, object_pairs_hook=unique,
                      parse_constant=lambda _: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))

def real_directory(path):
    require(path.is_dir() and not any(p.is_symlink() for p in [path, *path.parents]),
            "Directory must exist without symbolic-link ancestors")

def read_regular(path, limit):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        require(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= limit,
                "Expected bounded regular file")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            data = stream.read(limit + 1)
        after = os.fstat(fd)
        fields = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
        require(fields(before) == fields(after) == fields(path.stat(follow_symlinks=False)),
                "Input changed during read")
        require(len(data) == before.st_size, "Input size differs")
        return data
    finally:
        os.close(fd)

def row(path, data, **extra):
    return {"path": path, "bytes": len(data), "sha256": sha(data),
            "git_blob_sha1": git_blob(data), **extra}

def check_row(value, path, data):
    require(value["path"] == path and type(value["bytes"]) is int
            and value["bytes"] == len(data) and value["sha256"] == sha(data)
            and value["git_blob_sha1"] == git_blob(data), "Transport byte identity mismatch")

def split_archive(archive, directory):
    archive, directory = Path(archive).absolute(), Path(directory).absolute()
    real_directory(archive.parent)
    real_directory(directory.parent)
    require(not os.path.lexists(directory), "Output directory already exists")
    data = read_regular(archive, MAX_ARCHIVE_BYTES)
    require(data, "Archive must not be empty")
    directory.mkdir()
    (directory / "chunks").mkdir()
    chunks = []
    for index, offset in enumerate(range(0, len(data), CHUNK_BYTES)):
        body = data[offset:offset + CHUNK_BYTES]
        name = f"chunks/{index:05d}.bin"
        with (directory / name).open("xb") as stream:
            stream.write(body)
        chunks.append(row(name, body, index=index, offset=offset))
    pages = []
    for page_index, offset in enumerate(range(0, len(chunks), PAGE_CHUNKS)):
        name = f"manifest-{page_index:03d}.json"
        body = encoded({"schema": SCHEMA, "page": page_index,
                        "chunks": chunks[offset:offset + PAGE_CHUNKS]})
        require(len(body) <= 65536, "Page manifest too large")
        with (directory / name).open("xb") as stream:
            stream.write(body)
        pages.append(row(name, body, page=page_index))
    manifest = {"schema": SCHEMA, "archive_bytes": len(data), "archive_sha256": sha(data),
                "chunk_bytes": CHUNK_BYTES, "chunk_count": len(chunks), "page_chunks": PAGE_CHUNKS,
                "pages": pages, "proof_acceptance": "not-performed-independent-review-required"}
    body = encoded(manifest)
    require(len(body) <= 65536, "Top manifest too large")
    with (directory / "manifest.json").open("xb") as stream:
        stream.write(body)
    return {"manifest": str(directory / "manifest.json"), "manifest_sha256": sha(body),
            "manifest_git_blob_sha1": git_blob(body), "chunks": len(chunks), "pages": len(pages),
            "archive_bytes": len(data), "archive_sha256": sha(data),
            "proof_acceptance": manifest["proof_acceptance"]}

def join_archive(directory, output):
    directory, output = Path(directory).absolute(), Path(output).absolute()
    real_directory(directory)
    real_directory(directory / "chunks")
    real_directory(output.parent)
    require(directory not in output.parents and output != directory,
            "Reassembled output must be outside the chunk directory")
    require(not os.path.lexists(output), "Output already exists")
    value = load_json(read_regular(directory / "manifest.json", 65536))
    require(set(value) == {"schema", "archive_bytes", "archive_sha256", "chunk_bytes",
            "chunk_count", "page_chunks", "pages", "proof_acceptance"}, "Unexpected top manifest fields")
    size = value["archive_bytes"]
    require(value["schema"] == SCHEMA and type(size) is int and 0 < size <= MAX_ARCHIVE_BYTES,
            "Invalid archive manifest")
    count = math.ceil(size / CHUNK_BYTES)
    require(value["chunk_bytes"] == CHUNK_BYTES and value["page_chunks"] == PAGE_CHUNKS
            and type(value["chunk_count"]) is int and value["chunk_count"] == count
            and HEX.fullmatch(value["archive_sha256"] or "")
            and value["proof_acceptance"] == "not-performed-independent-review-required",
            "Invalid fixed transport bounds")
    pages = value["pages"]
    require(isinstance(pages, list) and len(pages) == math.ceil(count / PAGE_CHUNKS),
            "Wrong page inventory")
    allowed_top = {"manifest.json", "chunks"} | {f"manifest-{i:03d}.json" for i in range(len(pages))}
    require({p.name for p in directory.iterdir()} == allowed_top, "Unexpected or missing transport files")
    require({p.name for p in (directory / "chunks").iterdir()}
            == {f"{i:05d}.bin" for i in range(count)}, "Unexpected or missing chunks")
    complete = hashlib.sha256()
    offset = 0
    with tempfile.NamedTemporaryFile(prefix=".b80f-reassemble-", dir=output.parent, delete=False) as stream:
        pending = Path(stream.name)
        try:
            for page_index, descriptor in enumerate(pages):
                name = f"manifest-{page_index:03d}.json"
                require(set(descriptor) == {"path", "bytes", "sha256", "git_blob_sha1", "page"}
                        and descriptor["page"] == page_index, "Invalid page descriptor")
                raw = read_regular(directory / name, 65536)
                check_row(descriptor, name, raw)
                page = load_json(raw)
                require(set(page) == {"schema", "page", "chunks"} and page["schema"] == SCHEMA
                        and page["page"] == page_index and isinstance(page["chunks"], list)
                        and len(page["chunks"]) == min(PAGE_CHUNKS, count - page_index * PAGE_CHUNKS),
                        "Invalid page body")
                for chunk_index, descriptor in enumerate(page["chunks"]):
                    index = page_index * PAGE_CHUNKS + chunk_index
                    name = f"chunks/{index:05d}.bin"
                    require(set(descriptor) == {"path", "bytes", "sha256", "git_blob_sha1", "index", "offset"}
                            and descriptor["index"] == index and descriptor["offset"] == offset
                            and descriptor["bytes"] == min(CHUNK_BYTES, size - offset),
                            "Noncanonical chunk index or byte range")
                    body = read_regular(directory / name, CHUNK_BYTES)
                    check_row(descriptor, name, body)
                    stream.write(body)
                    complete.update(body)
                    offset += len(body)
            require(offset == size and complete.hexdigest() == value["archive_sha256"],
                    "Whole archive digest or size mismatch")
            stream.flush()
            os.fsync(stream.fileno())
            # Exclusive link publishes complete verified bytes and never replaces an existing output.
            os.link(pending, output, follow_symlinks=False)
        finally:
            pending.unlink(missing_ok=True)
    return {"output": str(output), "archive_bytes": offset, "archive_sha256": complete.hexdigest(),
            "chunks_verified": count, "pages_verified": len(pages),
            "proof_acceptance": "not-performed-independent-review-required"}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    split = commands.add_parser("split")
    split.add_argument("archive", type=Path)
    split.add_argument("directory", type=Path)
    join = commands.add_parser("join")
    join.add_argument("directory", type=Path)
    join.add_argument("output", type=Path)
    args = parser.parse_args()
    result = split_archive(args.archive, args.directory) if args.command == "split" else join_archive(args.directory, args.output)
    print(json.dumps(result, sort_keys=True, indent=2))

if __name__ == "__main__":
    main()
