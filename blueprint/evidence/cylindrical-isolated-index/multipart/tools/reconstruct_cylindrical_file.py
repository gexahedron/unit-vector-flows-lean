#!/usr/bin/env python3
"""Verify ordered binary parts and reconstruct exactly one original evidence file."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat

SCHEMA = 'gexahedron.concatenated-file-parts/v1'
MAX_PART = 8 * 1024 * 1024


def require(ok, message):
    if not ok:
        raise ValueError(message)


def safe_rel(name):
    require(isinstance(name, str) and name and '\\' not in name and '\x00' not in name, 'Invalid relative path')
    p = PurePosixPath(name)
    require(p.parts and not p.is_absolute() and p.as_posix() == name and '..' not in p.parts,
            'Unsafe relative path: ' + name)
    return name


def plain(path):
    path = Path(path).absolute()
    require('..' not in path.parts, 'Parent traversal is forbidden')
    for parent in (path, *path.parents):
        require(not parent.is_symlink(), 'Symlink is forbidden: ' + str(parent))
    return path


def fingerprint(path):
    s = plain(path).lstat()
    require(stat.S_ISREG(s.st_mode), 'Expected a regular file: ' + str(path))
    return s.st_dev, s.st_ino, s.st_mode, s.st_size, s.st_mtime_ns, s.st_ctime_ns


def info(path):
    before = fingerprint(path)
    with Path(path).open('rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    require(fingerprint(path) == before, 'File changed during hashing: ' + str(path))
    return {'sha256': digest, 'bytes': before[3]}


def verify_parts(manifest_path, expected_manifest_sha256, sink=None):
    manifest_path = plain(manifest_path)
    before = fingerprint(manifest_path)
    raw = manifest_path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == expected_manifest_sha256, 'Parts manifest hash mismatch')
    data = json.loads(raw)
    require(data['schema'] == SCHEMA and data['operation'] == 'byte-concatenation'
            and data['referenceBase'] == 'manifest-directory', 'Unsupported parts manifest')
    safe_rel(data['originalPublicationPath'])
    size, limit, rows = data['bytes'], data['partBytes'], data['parts']
    require(type(size) is int and size > 0 and type(limit) is int and 0 < limit <= MAX_PART,
            'Invalid original size or part limit')
    require(re.fullmatch('[0-9a-f]{64}', data['sha256']) is not None, 'Invalid original digest')
    require(isinstance(rows, list) and len(rows) == (size + limit - 1) // limit, 'Part count mismatch')
    names = {manifest_path.name} | {row['path'] for row in rows}
    require(len(names) == len(rows) + 1 and {p.name for p in manifest_path.parent.iterdir()} == names,
            'Duplicate, missing or extra parts')
    total, whole, seen = 0, hashlib.sha256(), {}
    for index, row in enumerate(rows, 1):
        require(row['index'] == index and row['offset'] == total
                and row['path'] == f'part-{index:05d}.bin'
                and row['bytes'] == min(limit, size - total), 'Out-of-order or malformed part')
        path = manifest_path.parent / safe_rel(row['path'])
        seen[path] = fingerprint(path)
        require(seen[path][3] == row['bytes'], 'Part size mismatch')
        part = hashlib.sha256()
        count = 0
        with path.open('rb') as stream:
            while chunk := stream.read(1024 * 1024):
                part.update(chunk); whole.update(chunk); count += len(chunk)
                if sink is not None:
                    sink.write(chunk)
        require(count == row['bytes'] and part.hexdigest() == row['sha256'], 'Part bytes mismatch')
        total += count
    require(total == size and whole.hexdigest() == data['sha256'], 'Reconstructed original digest/size mismatch')
    require(fingerprint(manifest_path) == before, 'Parts manifest changed')
    for path, old in seen.items():
        require(fingerprint(path) == old, 'Part changed during reconstruction')
    require({p.name for p in manifest_path.parent.iterdir()} == names, 'Parts directory changed')
    return {'sha256': whole.hexdigest(), 'bytes': total}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--manifest', required=True, type=Path)
    p.add_argument('--manifest-sha256', required=True)
    p.add_argument('--output', required=True, type=Path)
    a = p.parse_args()
    output = plain(a.output)
    partial = plain(output.with_name(output.name + '.partial'))
    require(output.parent.is_dir() and not output.exists() and not partial.exists(),
            'Use a new output under an existing directory')
    with partial.open('xb') as stream:
        expected = verify_parts(a.manifest, a.manifest_sha256, stream)
    require(info(partial) == expected, 'Written reconstruction differs')
    os.link(partial, output)  # Exclusive destination; never overwrites an existing file.
    partial.unlink()
    print(json.dumps({'output': str(output), **expected}, indent=2))


if __name__ == '__main__':
    main()
