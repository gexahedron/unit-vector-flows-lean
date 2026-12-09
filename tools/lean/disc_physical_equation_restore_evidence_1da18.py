#!/usr/bin/env python3
"""Restore exact received evidence from the pinned original reception ZIP.

This copies already-existing receiver bytes. It neither reruns proof acceptance
nor creates verification, contract-acceptance, or mathematical-status records.
The bulk producer cache/input bodies are not part of this durable small packet.
Lossless transport parts are joined only in a temporary file and must reproduce
the same complete original ZIP byte count and SHA256.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import secrets
import stat
import struct
import tempfile
import zipfile

SCHEMA = "disc-physical-equation-durable-reception-archive-1da18/v1"
RECEIVER_SCHEMA = "disc-physical-equation-original-checkpoint-review-1da18/v2"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
ACTION = "face-pregluing--disc-coherent-physical-equation"
ARCHIVE_NAME = "original-reception.zip"
HASH = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
MAX_ARCHIVE = 512 * 1024**2
MAX_EXPANDED = 2 * 1024**3
MAX_MEMBER = 256 * 1024**2
MAX_JSON = 16 * 1024**2
MAX_MEMBERS = 20000
MAX_PARTS = 64
CHUNK = 1024**2
ALLOWED_PREFIXES = {"received", "controller", "incoming"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))


def natural(value, label, positive=False):
    require(type(value) is int and value >= (1 if positive else 0), "Invalid integer: " + label)
    return value


def digest(value, label):
    require(type(value) is str and HASH.fullmatch(value), "Invalid SHA256: " + label)
    return value


def canonical(name):
    require(type(name) is str and 0 < len(name) <= 1024
            and "\\" not in name and not any(ord(c) < 32 or ord(c) == 127 for c in name),
            "Invalid archive/evidence path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name
            and name != ".", "Noncanonical or escaping path: " + name)
    return name


def hash_map(value):
    require(type(value) is dict and 0 < len(value) <= MAX_MEMBERS, "Invalid received inventory")
    for name, value_hash in value.items():
        canonical(name)
        require(name not in {ARCHIVE_NAME, "archive-manifest.json"}, "Evidence overlaps archive controls")
        digest(value_hash, name)
    files = set(value)
    for name in files:
        require(all(parent.as_posix() not in files for parent in PurePosixPath(name).parents
                    if parent.as_posix() != "."), "File/directory collision in received inventory")
    return value


def directory_flags():
    require(hasattr(os, "O_NOFOLLOW") and hasattr(os, "O_DIRECTORY"),
            "Restoration requires POSIX no-follow directory support")
    return os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW


def directory(path, create=False):
    """Open every ancestor without following symlinks."""
    absolute = Path(os.path.abspath(os.fspath(path)))
    fd = os.open(absolute.anchor, directory_flags())
    try:
        for component in absolute.parts[1:]:
            try:
                child = os.open(component, directory_flags(), dir_fd=fd)
            except FileNotFoundError:
                if not create:
                    raise
                try:
                    os.mkdir(component, 0o755, dir_fd=fd)
                except FileExistsError:
                    pass
                child = os.open(component, directory_flags(), dir_fd=fd)
            os.close(fd)
            fd = child
        return fd
    except BaseException:
        os.close(fd)
        raise


def relative_directory(base_fd, parts, create=False):
    fd = os.dup(base_fd)
    try:
        for component in parts:
            try:
                child = os.open(component, directory_flags(), dir_fd=fd)
            except FileNotFoundError:
                if not create:
                    raise
                try:
                    os.mkdir(component, 0o755, dir_fd=fd)
                except FileExistsError:
                    pass
                child = os.open(component, directory_flags(), dir_fd=fd)
            os.close(fd)
            fd = child
        return fd
    except BaseException:
        os.close(fd)
        raise


def regular_file(path, bound):
    absolute = Path(os.path.abspath(os.fspath(path)))
    parent = directory(absolute.parent)
    try:
        fd = os.open(absolute.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent)
    finally:
        os.close(parent)
    try:
        info = os.fstat(fd)
        require(stat.S_ISREG(info.st_mode) and info.st_size <= bound, "Nonregular or oversized input")
        return os.fdopen(fd, "rb")
    except BaseException:
        os.close(fd)
        raise


def file_hash(stream):
    stream.seek(0)
    result = hashlib.sha256()
    while block := stream.read(CHUNK):
        result.update(block)
    stream.seek(0)
    return result.hexdigest()


def check_archive_bytes(stream, expected_size, expected_hash):
    natural(expected_size, "archive bytes", True)
    digest(expected_hash, "archive")
    require(expected_size <= MAX_ARCHIVE and os.fstat(stream.fileno()).st_size == expected_size,
            "Original reception ZIP byte count differs")
    require(file_hash(stream) == expected_hash, "Original reception ZIP SHA256 differs")
    # Bound central-directory allocation before zipfile constructs its member list.
    stream.seek(max(0, expected_size - 65557))
    tail = stream.read()
    end = tail.rfind(b"PK\x05\x06")
    require(end >= 0 and end + 22 <= len(tail), "Missing ZIP end record")
    signature, disk, central_disk, local_count, count, size, offset, comment = struct.unpack_from(
        "<4s4H2LH", tail, end)
    require(signature == b"PK\x05\x06" and end + 22 + comment == len(tail)
            and disk == central_disk == 0 and local_count == count
            and 0 < count <= MAX_MEMBERS
            and size != 0xffffffff and offset != 0xffffffff
            and size + offset <= expected_size - 22 - comment,
            "Unbounded, split, or unsupported ZIP directory")
    stream.seek(0)


def archive_specification(value):
    require(type(value) is dict and {"sha256", "bytes"} <= set(value)
            and set(value) <= {"path", "sha256", "bytes", "parts"}
            and ("path" in value or "parts" in value), "Invalid archive transport fields")
    if "path" in value:
        require(value["path"] == ARCHIVE_NAME, "Wrong original reception ZIP path")
    digest(value["sha256"], "archive")
    require(natural(value["bytes"], "archive bytes", True) <= MAX_ARCHIVE, "Oversized reception ZIP")
    if "parts" in value:
        parts = value["parts"]
        require(type(parts) is list and 0 < len(parts) <= MAX_PARTS, "Unbounded archive parts")
        for index, part in enumerate(parts):
            require(type(part) is dict and set(part) == {"path", "sha256", "bytes"}, "Invalid archive part fields")
            require(canonical(part["path"]) == f"{ARCHIVE_NAME}.parts/{index:06d}.bin",
                    "Archive parts must have unique consecutive canonical names")
            digest(part["sha256"], "archive part")
            require(natural(part["bytes"], "part bytes", True) <= MAX_ARCHIVE, "Oversized archive part")
        require(sum(p["bytes"] for p in parts) == value["bytes"], "Archive part byte counts do not sum to original ZIP")
    return value


def verify_parts(base, specification, target=None):
    """Hash exact ordered parts; optionally join them only into a temporary file."""
    require("parts" in specification, "Original reception ZIP is absent and no parts are recorded")
    combined, total = hashlib.sha256(), 0
    for part in specification["parts"]:
        with regular_file(base / part["path"], MAX_ARCHIVE) as stream:
            before = os.fstat(stream.fileno())
            require(before.st_size == part["bytes"], "Archive part byte count differs: " + part["path"])
            count, h = 0, hashlib.sha256()
            while block := stream.read(CHUNK):
                count += len(block)
                require(count <= part["bytes"], "Archive part grew during read")
                h.update(block)
                combined.update(block)
                if target is not None:
                    target.write(block)
            after = os.fstat(stream.fileno())
            require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
                    (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
                    "Archive part changed during read")
            require(count == part["bytes"] and h.hexdigest() == part["sha256"],
                    "Archive part SHA256 differs: " + part["path"])
            total += count
    require(total == specification["bytes"] and combined.hexdigest() == specification["sha256"],
            "Concatenated parts differ from the original reception ZIP")
    if target is not None:
        target.flush()
        target.seek(0)


@contextmanager
def archive_source(base, specification):
    """Only a missing standalone file permits fallback; corruption never does."""
    specification = archive_specification(specification)
    standalone = None
    if "path" in specification:
        try:
            standalone = regular_file(base / specification["path"], MAX_ARCHIVE)
        except FileNotFoundError:
            pass
    if standalone is not None:
        with standalone:
            parts_present = "parts" in specification and any(
                os.path.lexists(base / part["path"]) for part in specification["parts"])
            if parts_present:
                # If any recorded part is supplied, require the entire exact transport.
                verify_parts(base, specification)
            yield standalone, "standalone", bool(parts_present)
    else:
        require("parts" in specification, "Original reception ZIP is absent and no parts are recorded")
        with tempfile.TemporaryFile(mode="w+b") as joined:
            verify_parts(base, specification, joined)
            yield joined, "verified-parts", True


def inspect_archive(archive, received):
    """Verify every bounded member and exact received hashes before any writes."""
    hash_map(received)
    infos = archive.infolist()
    require(0 < len(infos) <= MAX_MEMBERS, "Unbounded ZIP member count")
    entries, files, selected = set(), set(), {}
    expanded = 0
    for info in infos:
        require(info.orig_filename == info.filename, "ZIP filename was truncated or rewritten")
        is_directory = info.filename.endswith("/")
        name = canonical(info.filename[:-1] if is_directory else info.filename)
        require(name not in entries, "Duplicate or aliased ZIP member: " + name)
        entries.add(name)
        parts = PurePosixPath(name).parts
        require(parts[0] in ALLOWED_PREFIXES and (len(parts) > 1 or is_directory),
                "Unexpected reception ZIP prefix: " + name)
        mode = stat.S_IFMT(info.external_attr >> 16)
        require(mode in ({0, stat.S_IFDIR} if is_directory else {0, stat.S_IFREG}),
                "Linked or special ZIP member: " + name)
        require(not info.flag_bits & 1 and info.compress_type in {zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED},
                "Encrypted or unsupported ZIP member: " + name)
        require(not (info.external_attr & 0x10) or is_directory, "Inconsistent ZIP directory marker")
        require(0 <= info.file_size <= MAX_MEMBER and (not is_directory or info.file_size == 0),
                "Oversized/nonempty-directory ZIP member: " + name)
        expanded += info.file_size
        require(expanded <= MAX_EXPANDED, "Unbounded expanded reception ZIP")
        if not is_directory:
            files.add(name)
            if parts[0] == "received":
                relative = "/".join(parts[1:])
                require(relative in received, "Uninventoried received member: " + relative)
                selected[relative] = info
    require(set(selected) == set(received), "Missing received ZIP member")
    for name in entries:
        require(all(p.as_posix() not in files for p in PurePosixPath(name).parents
                    if p.as_posix() != "."), "File/directory collision in ZIP")
    for info in infos:
        count, result = 0, hashlib.sha256()
        with archive.open(info) as member:
            while block := member.read(CHUNK):
                count += len(block)
                require(count <= info.file_size, "ZIP body exceeds recorded size")
                result.update(block)
        require(count == info.file_size, "Truncated ZIP body")
        if info.filename.startswith("received/") and not info.is_dir():
            name = info.filename[len("received/"):]
            require(result.hexdigest() == received[name], "Received member SHA256 differs: " + name)
    return selected, expanded


def load_manifest(raw, expected_hash):
    digest(expected_hash, "manifest")
    require(sha(raw) == expected_hash, "Archive manifest SHA256 differs")
    value = decode(raw)
    require(type(value) is dict and set(value) == {
        "schema", "repository", "action", "source_commit", "archive", "reception_provider",
        "verification_sha256", "received_files_sha256"}, "Archive manifest fields differ")
    require(value["schema"] == SCHEMA and value["repository"] == REPOSITORY and value["action"] == ACTION
            and type(value["source_commit"]) is str and COMMIT.fullmatch(value["source_commit"]),
            "Wrong reception manifest scope")
    archive_specification(value["archive"])
    provider = value["reception_provider"]
    require(type(provider) is dict and set(provider) == {"run_id", "run_attempt", "artifact_id", "artifact_name"},
            "Reception provider identity fields differ")
    for field in ("run_id", "run_attempt", "artifact_id"):
        natural(provider[field], field, True)
    require(type(provider["artifact_name"]) is str and 0 < len(provider["artifact_name"]) <= 512
            and not any(ord(c) < 32 or ord(c) == 127 for c in provider["artifact_name"]),
            "Invalid reception artifact name")
    received = hash_map(value["received_files_sha256"])
    require(received.get("verification.json") == digest(value["verification_sha256"], "verification"),
            "Verification is not bound by the exact received map")
    return value


def check_verification(archive, selected, manifest):
    info = selected["verification.json"]
    require(info.file_size <= MAX_JSON, "Oversized received verification JSON")
    raw = archive.read(info)
    require(sha(raw) == manifest["verification_sha256"], "Received verification bytes changed")
    result = decode(raw)
    require(result["schema"] == RECEIVER_SCHEMA and result["result"] == "original-bytes-and-reviewed-audit-consistent"
            and result["acceptance"] == "no-mathematical-status-change; independent-original-contract-review-required",
            "Incompatible original receiver result")
    for field, expected in (("repository", REPOSITORY), ("action", ACTION),
                            ("source_commit", manifest["source_commit"]), ("reviewed_commit", manifest["source_commit"])):
        require(field not in result or result[field] == expected, "Received verification scope differs: " + field)
    retained = hash_map(result["retained_files_sha256"])
    require("verification.json" not in retained and
            {**retained, "verification.json": manifest["verification_sha256"]} == manifest["received_files_sha256"],
            "Manifest does not copy the exact receiver retained map")


def existing(parent_fd, leaf, expected_hash, expected_size):
    try:
        fd = os.open(leaf, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent_fd)
    except FileNotFoundError:
        return False
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        require(stat.S_ISREG(info.st_mode) and info.st_size == expected_size
                and file_hash(stream) == expected_hash, "Existing evidence differs: " + leaf)
    return True


def check_destinations(destination, selected, received):
    try:
        base = directory(destination)
    except FileNotFoundError:
        return 0
    found = 0
    try:
        for name, info in selected.items():
            parts = PurePosixPath(name).parts
            try:
                parent = relative_directory(base, parts[:-1])
            except FileNotFoundError:
                continue
            try:
                found += existing(parent, parts[-1], received[name], info.file_size)
            finally:
                os.close(parent)
    finally:
        os.close(base)
    return found


def materialize(archive, destination, selected, received):
    """Use no-follow directory descriptors and atomic no-overwrite hard links."""
    base = directory(destination, create=True)
    created = 0
    try:
        for name in sorted(selected):
            info = selected[name]
            parts = PurePosixPath(name).parts
            parent = relative_directory(base, parts[:-1], create=True)
            temporary = None
            try:
                if existing(parent, parts[-1], received[name], info.file_size):
                    continue
                candidate = ".disc-reception-" + secrets.token_hex(16)
                fd = os.open(candidate, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                             0o644, dir_fd=parent)
                temporary = candidate
                with os.fdopen(fd, "wb") as target, archive.open(info) as source:
                    count, h = 0, hashlib.sha256()
                    while block := source.read(CHUNK):
                        count += len(block)
                        require(count <= info.file_size, "ZIP body changed during restoration")
                        target.write(block)
                        h.update(block)
                    require(count == info.file_size and h.hexdigest() == received[name],
                            "Received bytes changed during restoration")
                    target.flush()
                    os.fsync(target.fileno())
                try:
                    os.link(temporary, parts[-1], src_dir_fd=parent, dst_dir_fd=parent, follow_symlinks=False)
                    created += 1
                except FileExistsError:
                    require(existing(parent, parts[-1], received[name], info.file_size),
                            "Destination appeared with different bytes")
                os.fsync(parent)
            finally:
                if temporary is not None:
                    os.unlink(temporary, dir_fd=parent)
                os.close(parent)
    finally:
        os.close(base)
    return created


def restore(manifest_path, manifest_hash, destination=None, check_only=False):
    manifest_path = Path(os.path.abspath(os.fspath(manifest_path)))
    with regular_file(manifest_path, MAX_JSON) as stream:
        manifest = load_manifest(stream.read(), manifest_hash)
    destination = Path(os.path.abspath(os.fspath(destination))) if destination is not None else manifest_path.parent
    with archive_source(manifest_path.parent, manifest["archive"]) as (stream, archive_input, parts_verified):
        before = os.fstat(stream.fileno())
        check_archive_bytes(stream, manifest["archive"]["bytes"], manifest["archive"]["sha256"])
        with zipfile.ZipFile(stream) as archive:
            selected, expanded = inspect_archive(archive, manifest["received_files_sha256"])
            check_verification(archive, selected, manifest)
            unchanged = check_destinations(destination, selected, manifest["received_files_sha256"])
            after = os.fstat(stream.fileno())
            require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
                    (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
                    "Original reception ZIP changed during verification")
            created = 0 if check_only else materialize(archive, destination, selected, manifest["received_files_sha256"])
    return {"result": "received-evidence-byte-check-passed" if check_only else "received-evidence-bytes-restored",
            "acceptance": "none; exact byte restoration only",
            "manifest_sha256": manifest_hash, "archive_sha256": manifest["archive"]["sha256"],
            "archive_input": archive_input, "archive_parts_verified": parts_verified,
            "source_commit": manifest["source_commit"], "received_files": len(selected),
            "existing_identical_files": unchanged, "new_files": created, "expanded_archive_bytes": expanded,
            "destination": str(destination), "reception_provider": manifest["reception_provider"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True, help="Pinned archive-manifest.json")
    parser.add_argument("--manifest-sha256", required=True, help="Independently recorded manifest SHA256")
    parser.add_argument("--destination", help="Explicit alternative directory; default is manifest.parent")
    parser.add_argument("--check-only", action="store_true", help="Verify all ZIP/member/destination bytes without writes")
    args = parser.parse_args()
    print(json.dumps(restore(args.manifest, args.manifest_sha256, args.destination, args.check_only),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
