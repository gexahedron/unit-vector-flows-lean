"""Recover one verified official Lean runtime into this task's disk cache."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import tarfile
import time

import zstandard

STATE = Path('/home/agent/jain-0b33-validation')
RUNTIME = Path(json.loads((STATE / 'runtime-location.json').read_text())['runtime_root'])
ARCHIVE = RUNTIME / 'lean-4.36.0-linux.tar.zst'
DESTINATION = RUNTIME / 'toolchain'
ALIAS = Path('/home/agent/jain-0b33-toolchain')
URL = 'https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst'
ARCHIVE_BYTES = 607649028
ARCHIVE_SHA256 = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
COMPILER_SHA256 = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def relative(name):
    path = PurePosixPath(name)
    assert not path.is_absolute() and '..' not in path.parts
    assert path.parts[0] == 'lean-4.36.0-linux'
    return Path(*path.parts[1:])


def wanted(path):
    if not path.parts:
        return False
    if path.suffix in ('.a', '.o'):
        return False
    return (path.parts[0] in ('lib', 'include', 'src', 'LICENSES')
            or path.as_posix() in ('bin/lean', 'bin/lake', 'LICENSE'))


def main():
    assert not DESTINATION.exists() and not ALIAS.exists() and not ALIAS.is_symlink()
    assert shutil.disk_usage(RUNTIME).free > 4 * 1024**3
    print('Downloading the pinned official archive to the isolated disk cache.', flush=True)
    subprocess.run(['curl', '--fail', '--location', '--retry', '2', '--connect-timeout', '20',
                    '--max-time', '600', '--silent', '--show-error', '--output', str(ARCHIVE), URL],
                   check=True)
    assert ARCHIVE.stat().st_size == ARCHIVE_BYTES
    assert sha(ARCHIVE) == ARCHIVE_SHA256
    print('Official archive byte count and SHA-256 verified; extracting minimal runtime.', flush=True)
    DESTINATION.mkdir()
    count, total, links = 0, 0, []
    with ARCHIVE.open('rb') as compressed:
        with zstandard.ZstdDecompressor().stream_reader(compressed) as expanded:
            with tarfile.open(fileobj=expanded, mode='r|') as tar:
                for member in tar:
                    rel = relative(member.name)
                    if not wanted(rel):
                        continue
                    target = DESTINATION / rel
                    assert target.parent.resolve().is_relative_to(DESTINATION.resolve())
                    if member.isdir():
                        target.mkdir(parents=True, exist_ok=True)
                        continue
                    target.parent.mkdir(parents=True, exist_ok=True)
                    if member.isfile():
                        assert not target.exists()
                        with tar.extractfile(member) as source, target.open('wb') as output:
                            shutil.copyfileobj(source, output, length=1024**2)
                        target.chmod(member.mode & 0o755)
                        count += 1
                        total += member.size
                    elif member.issym():
                        link = PurePosixPath(member.linkname)
                        assert not link.is_absolute()
                        assert (target.parent / Path(*link.parts)).resolve().is_relative_to(DESTINATION.resolve())
                        target.symlink_to(member.linkname)
                    elif member.islnk():
                        links.append((target, DESTINATION / relative(member.linkname)))
                    else:
                        raise ValueError('Non-regular official archive member')
    for target, source in links:
        assert source.is_file() and source.resolve().is_relative_to(DESTINATION.resolve())
        os.link(source, target)
    assert sha(DESTINATION / 'bin/lean') == COMPILER_SHA256
    version = subprocess.check_output([str(DESTINATION / 'bin/lean'), '--version'], text=True).strip()
    lake_version = subprocess.check_output([str(DESTINATION / 'bin/lake'), '--version'], text=True).strip()
    assert 'version 4.36.0' in version
    manifest = {'schema': 'jain-0b33-official-runtime/v1', 'status': 'verified-official-minimal-runtime',
                'official_url': URL, 'release_id': 447243369, 'asset_id': 755416458,
                'archive_bytes': ARCHIVE_BYTES, 'archive_sha256': ARCHIVE_SHA256,
                'compiler_sha256': COMPILER_SHA256, 'compiler_version': version,
                'lake_version': lake_version, 'runtime_root': str(RUNTIME),
                'destination': str(DESTINATION), 'regular_files': count, 'regular_bytes': total,
                'selection': 'lib/include/src plus lean/lake executables and licenses; omit static .a/.o files',
                'recovery_script_sha256': sha(Path(__file__)), 'completed_unix': time.time(),
                'scope': 'Compiler distribution only; no proof or action acceptance.'}
    (DESTINATION / 'official-release-extraction.json').write_text(json.dumps(manifest, indent=2) + '\n')
    (STATE / 'official-release-extraction.json').write_text(json.dumps(manifest, indent=2) + '\n')
    ALIAS.symlink_to(DESTINATION, target_is_directory=True)
    ARCHIVE.unlink()
    print(json.dumps(manifest), flush=True)


if __name__ == '__main__':
    main()
