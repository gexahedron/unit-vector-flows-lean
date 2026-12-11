#!/usr/bin/env python3
"""Reassemble and authenticate one exact original GitHub evidence ZIP."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import zipfile

def main():
    if not __debug__:
        raise RuntimeError('Run without -O or PYTHONOPTIMIZE; integrity checks must remain enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if os.path.lexists(args.output):
        raise ValueError('Choose a new output path; existing files are never overwritten')
    manifest = json.loads(args.manifest.read_bytes())
    assert manifest['schema'] == 'jain-0d075-exact-provider-zip-chunks/v1'
    args.output.parent.mkdir(parents=True, exist_ok=True)
    temporary = args.output.with_suffix(args.output.suffix + '.partial')
    if os.path.lexists(temporary):
        raise ValueError('Partial output path already exists')
    total, whole = 0, hashlib.sha256()
    owned_inode = None
    try:
        with temporary.open('xb') as output:
            own_stat = os.fstat(output.fileno())
            owned_inode = (own_stat.st_dev, own_stat.st_ino)
            for number, expected in enumerate(manifest['parts']):
                assert expected['index'] == number
                assert Path(expected['name']).name == expected['name']
                assert expected['name'] not in {'.', '..'}
                source = args.manifest.parent / expected['name']
                assert not source.is_symlink()
                data = source.read_bytes()
                prefix = b'blob ' + str(len(data)).encode() + b'\0'
                assert len(data) == expected['bytes']
                assert hashlib.sha256(data).hexdigest() == expected['sha256']
                assert hashlib.sha1(prefix + data).hexdigest() == expected['git_blob_sha1']
                assert hashlib.sha256(prefix + data).hexdigest() == expected['git_blob_sha256']
                output.write(data)
                whole.update(data)
                total += len(data)
        assert total == manifest['provider']['size_in_bytes']
        assert whole.hexdigest() == manifest['provider']['digest'].removeprefix('sha256:')
        with zipfile.ZipFile(temporary) as archive:
            assert sorted(archive.namelist()) == ['evidence.sha256', 'evidence.tar.gz']
            inner = hashlib.sha256()
            with archive.open('evidence.tar.gz') as source:
                for block in iter(lambda: source.read(1024 * 1024), b''):
                    inner.update(block)
            assert inner.hexdigest() == manifest['inner_tar_sha256']
            assert archive.read('evidence.sha256').decode().split()[0] == inner.hexdigest()
        # Same-directory hard linking publishes atomically without replacing any
        # destination created after the initial check, including dangling links.
        os.link(temporary, args.output)
        temporary.unlink()
        owned_inode = None
    except BaseException:
        # Exclusive creation may have failed because another writer won the
        # race. Remove only the actual inode this invocation created.
        try:
            current = temporary.lstat()
            if owned_inode == (current.st_dev, current.st_ino):
                temporary.unlink()
        except FileNotFoundError:
            pass
        raise
    print(json.dumps({'status': 'verified', 'run_id': manifest['run_id'],
                      'provider_zip_sha256': whole.hexdigest(), 'provider_zip_bytes': total,
                      'inner_tar_sha256': inner.hexdigest(), 'chunks': len(manifest['parts']),
                      'acceptance': 'Exact transport reconstruction only; compiler and mathematical acceptance remain separate.'},
                     indent=2))

if __name__ == '__main__':
    main()
