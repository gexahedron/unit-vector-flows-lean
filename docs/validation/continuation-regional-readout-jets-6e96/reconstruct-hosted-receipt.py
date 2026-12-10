#!/usr/bin/env python3
"""Check and optionally reconstruct the exact original hosted inherited receipt."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json

HERE = Path(__file__).resolve().parent
EXPECTED_BYTES = 2270056
EXPECTED_SHA256 = '3a79494a09630e3cf5647664c4134281f0fe56dcc5a1229f8823643df0965fdd'
EXPECTED_GIT_BLOB = 'cf12a2a9719f1323ffca6e721c6af1ce1c4cdeb2'

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', type=Path, default=HERE /
        'hosted-run-48500224010-attempt1/strict-inherited-parts/parts.json')
    parser.add_argument('--output', type=Path,
        help='Optional destination; a different existing file is never overwritten')
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_bytes())
    require(manifest['original_bytes'] == EXPECTED_BYTES and
        manifest['original_sha256'] == EXPECTED_SHA256 and
        manifest['original_git_blob_sha'] == EXPECTED_GIT_BLOB and
        manifest['original_member'] == 'run/strict-inherited.json' and
        manifest['encoding'] == 'utf-8' and manifest['maximum_part_bytes'] == 65536,
        'Original receipt identity differs')
    chunks, names, offset, first_line = [], set(), 0, 1
    for order, row in enumerate(manifest['parts'], 1):
        relative = PurePosixPath(row['path'])
        require(len(relative.parts) == 1 and relative.name not in {'.', '..'} and
            row['path'] not in names and row['path'] == f'part-{order:04d}.txt',
            'Invalid, duplicate, or unordered part path')
        names.add(row['path'])
        path = args.manifest.parent / row['path']
        require(path.is_file() and not path.is_symlink(), 'Part is not an ordinary file')
        data = path.read_bytes()
        data.decode('utf-8')
        require(row['order'] == order and row['byte_offset'] == offset and
            row['first_line'] == first_line and 0 < len(data) <= 65536 and
            len(data) == row['bytes'] and sha(data) == row['sha256'] and
            data.endswith(b'\n') and data.count(b'\n') == row['line_count'],
            'Part size/hash/order/line-boundary mismatch')
        git_blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        require(git_blob == row['git_blob_sha'], 'Part Git blob identity differs')
        chunks.append(data)
        offset += len(data)
        first_line += row['line_count']
    data = b''.join(chunks)
    require(len(data) == EXPECTED_BYTES and sha(data) == EXPECTED_SHA256,
        'Reconstructed original receipt differs')
    require(hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == EXPECTED_GIT_BLOB,
        'Reconstructed Git blob differs')
    if args.output is not None:
        if args.output.exists():
            require(args.output.is_file() and not args.output.is_symlink() and
                args.output.read_bytes() == data, 'A different destination already exists')
        else:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            with args.output.open('xb') as stream:
                stream.write(data)
    print(json.dumps({'status': 'PASS-exact-original-text-reconstruction',
        'parts': len(chunks), 'bytes': len(data), 'sha256': sha(data),
        'git_blob_sha': EXPECTED_GIT_BLOB,
        'output': str(args.output) if args.output is not None else None}, indent=2))

if __name__ == '__main__':
    main()
