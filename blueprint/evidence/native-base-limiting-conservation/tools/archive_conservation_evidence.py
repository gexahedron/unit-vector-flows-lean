#!/usr/bin/env python3
"""Archive complete, independently verified CI evidence without proof acceptance.

Inputs must already come from authenticated provider retrieval and the reviewed
candidate verifier. This helper checks the externally pinned whole-ZIP digest,
the exact extraction, candidate-pass/accepted:false, and every payload hash.
It omits only the 21*6 inventory-derived compiled output parts, retaining their
hashes and all other candidate bytes. It neither authenticates an arbitrary
provider digest nor grants proof acceptance or permanence to omitted outputs.
Only a fresh scratch directory outside every Git worktree may be written.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import tarfile
import zipfile

SCRATCH = Path('/workspace/scratch/33b22a72589c/recovery')
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
COUNTS = {'closure': 11608, 'project': 3316, 'external': 8292,
          'strict': 11, 'source_replay': 14, 'forced_fresh': 21}
MAX_BYTES = 512 * 1024 * 1024
MAX_MEMBERS = 100000


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest_stream(stream):
    value, size = hashlib.sha256(), 0
    for block in iter(lambda: stream.read(1024 * 1024), b''):
        value.update(block)
        size += len(block)
        require(size <= MAX_BYTES + 64 * 1024 * 1024, 'File exceeds fixed byte bound')
    return {'sha256': value.hexdigest(), 'bytes': size}


def fingerprint(path):
    require(path.is_file() and not path.is_symlink(), 'Expected regular file: ' + str(path))
    before = path.stat()
    with path.open('rb') as stream:
        value = digest_stream(stream)
    after = path.stat()
    sig = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    require(sig(before) == sig(after) and value['bytes'] == after.st_size,
            'Source changed while hashing: ' + str(path))
    return value


def read_json(path):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            require(key not in value, 'Duplicate JSON key: ' + key)
            value[key] = item
        return value
    def invalid(value):
        raise ValueError('Non-finite JSON value: ' + value)
    return json.loads(path.read_text(), object_pairs_hook=unique, parse_constant=invalid)


def safe_name(name):
    require(isinstance(name, str) and name and '\\' not in name and '\x00' not in name
            and ':' not in name, 'Unsafe member name')
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name
            and all(p not in {'.', '..'} for p in path.parts), 'Unsafe member path: ' + name)
    return name


def candidate_inventory(root, result_path):
    require(root.is_dir() and not root.is_symlink(), 'Expected a real candidate directory')
    manifest_path = root / 'manifest.json'
    manifest_hash = fingerprint(manifest_path)
    result_hash = fingerprint(result_path)
    manifest, result = read_json(manifest_path), read_json(result_path)
    require(manifest['schema'] == 'gexahedron.base-conservation-proof-evidence/v1'
            and manifest['kind'] == 'separate-complete-ci-verification-candidate'
            and manifest['packaging_status'] == 'complete'
            and manifest['verification_status'] == 'candidate-pass'
            and manifest['accepted'] is False and not manifest['errors']
            and manifest['counts'] == COUNTS, 'Refuse an incomplete or accepted candidate')
    require(result['verification_status'] == 'candidate-pass' and result['accepted'] is False
            and result['counts'] == COUNTS, 'Independent candidate-pass result is required')
    for key in ('proof_source_commit', 'implementation_digest', 'source_dag_sha256'):
        require(result[key] == manifest[key], 'Independent result belongs to another candidate: ' + key)
    identity = manifest['ci_execution']
    require(result['run_id'] == identity['GITHUB_RUN_ID']
            and result['run_attempt'] == identity['GITHUB_RUN_ATTEMPT']
            and result['workflow_commit'] == identity['GITHUB_SHA'] == identity['CONSERVATION_CI_WORKFLOW_SHA'],
            'Independent verifier/run identities differ')
    files = manifest['files']
    require('manifest.json' not in files and len(files) + 1 <= MAX_MEMBERS, 'Invalid candidate inventory')
    expected = {}
    for name, row in files.items():
        safe_name(name)
        require(set(row) == {'sha256', 'bytes'} and re.fullmatch(r'[0-9a-f]{64}', row['sha256'])
                and type(row['bytes']) is int and row['bytes'] >= 0, 'Invalid payload row: ' + name)
        expected[name] = row
    expected['manifest.json'] = manifest_hash
    actual = set()
    for path in root.rglob('*'):
        require(not path.is_symlink(), 'Symlink in candidate')
        require(path.is_dir() or path.is_file(), 'Special file in candidate')
        if path.is_file():
            actual.add(safe_name(path.relative_to(root).as_posix()))
    require(actual == set(expected), 'Missing or unlisted candidate files')
    total = sum(row['bytes'] for row in expected.values())
    require(total == manifest['total_artifact_bytes'] == result['total_artifact_bytes'] <= MAX_BYTES
            and total - manifest_hash['bytes'] == manifest['payload_bytes']
            and manifest['max_total_bytes'] == MAX_BYTES, 'Candidate byte bound differs')
    for name, row in expected.items():
        require(fingerprint(root / name) == row, 'Candidate payload differs: ' + name)
    require(fingerprint(result_path) == result_hash, 'Independent result changed while reading')
    return manifest, result, result_hash, expected


def excluded_outputs(root, manifest, expected):
    inventory = read_json(root / 'complete-artifact-inventory.json')
    require(inventory['schema'] == 'gexahedron.base-conservation-complete-artifact-inventory/v1'
            and inventory['source_dag_sha256'] == manifest['source_dag_sha256']
            and len(inventory['modules']) == COUNTS['closure'], 'Incomplete output inventory')
    forced = manifest['forced_fresh_modules']
    strict, affected = manifest['strict_targets'], manifest['source_replay_modules']
    require(len(forced) == len(set(forced)) == 21 and len(strict) == len(set(strict)) == 11
            and len(affected) == len(set(affected)) == 14
            and set(forced) == set(strict) | set(affected), 'Wrong fresh-module union')
    excluded = {}
    for module in sorted(forced):
        row = inventory['modules'][module]
        require(row['kind'] == 'direct-ci-compiler' and set(row['artifacts']) == set(PARTS),
                'Missing complete forced output set: ' + module)
        for part in PARTS:
            value = row['artifacts'][part]
            name = safe_name(value['member'])
            require(name == 'modules/' + module + '/artifact' + part and name not in excluded
                    and expected[name] == {'sha256': value['sha256'], 'bytes': value['bytes']},
                    'Excluded member does not match exact compiled output: ' + module + part)
            excluded[name] = {'module': module, 'part': part, **expected[name]}
    require(len(excluded) == 126, 'Must exclude exactly 126 compiled output parts')
    return excluded


def verify_provider_zip(path, provider_sha, expected):
    identity = fingerprint(path)
    require(identity['sha256'] == provider_sha, 'ZIP differs from externally pinned provider digest')
    seen, files, total = set(), set(), 0
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        require(0 < len(infos) <= MAX_MEMBERS, 'Invalid provider ZIP member bound')
        for info in infos:
            require(info.orig_filename == info.filename, 'Truncated/NUL ZIP filename')
            name = safe_name(info.filename[:-1] if info.is_dir() else info.filename)
            require(name not in seen, 'Duplicate provider ZIP member')
            seen.add(name)
            mode = stat.S_IFMT(info.external_attr >> 16)
            require(mode in ({0, stat.S_IFDIR} if info.is_dir() else {0, stat.S_IFREG})
                    and not info.flag_bits & 1
                    and info.compress_type in {zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED},
                    'Special, encrypted or unsupported ZIP member')
            if info.is_dir():
                require(info.file_size == 0, 'Nonempty ZIP directory')
                continue
            require(name in expected and info.file_size == expected[name]['bytes'], 'ZIP/extraction inventory differs')
            total += info.file_size
            require(total <= MAX_BYTES, 'Provider ZIP exceeds uncompressed bound')
            with archive.open(info) as source:
                require(digest_stream(source) == expected[name], 'ZIP/extraction bytes differ: ' + name)
            files.add(name)
    require(files == set(expected) and fingerprint(path) == identity, 'Provider ZIP changed or omits payload')
    return identity


def make_archive(path, root, retained):
    with path.open('xb') as raw:
        with tarfile.open(fileobj=raw, mode='w:xz', format=tarfile.PAX_FORMAT, preset=6) as archive:
            for name in sorted(retained):
                info = tarfile.TarInfo(name)
                info.size = retained[name]['bytes']
                info.mtime = info.uid = info.gid = 0
                info.uname = info.gname = ''
                info.mode = 0o644
                info.type = tarfile.REGTYPE
                with (root / name).open('rb') as source:
                    archive.addfile(info, source)


def verify_archive(path, retained):
    seen = []
    with tarfile.open(path, 'r:xz') as archive:
        for info in archive:
            name = safe_name(info.name)
            require(name in retained and info.isfile() and not info.linkname
                    and info.size == retained[name]['bytes'] and info.mtime == info.uid == info.gid == 0
                    and info.mode == 0o644 and info.uname == info.gname == '', 'Invalid normalized archive member')
            with archive.extractfile(info) as stream:
                require(digest_stream(stream) == retained[name], 'Archive payload hash differs: ' + name)
            seen.append(name)
    require(seen == sorted(retained), 'Archive members missing, duplicated, excluded, or unsorted')


def write_json(path, value):
    with path.open('x') as stream:
        stream.write(json.dumps(value, indent=2, sort_keys=True) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('candidate-directory', 'candidate-verifier-result', 'artifact-zip', 'output-directory'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--provider-zip-sha256', required=True)
    args = parser.parse_args()
    helper_identity = fingerprint(Path(__file__))
    require(re.fullmatch(r'[0-9a-f]{64}', args.provider_zip_sha256), 'Expected externally pinned SHA-256')
    require(not args.output_directory.exists() and not args.output_directory.is_symlink(), 'Use a fresh output directory')
    root, output = args.candidate_directory.resolve(), args.output_directory.resolve()
    require(output.is_relative_to(SCRATCH.resolve()) and not output.is_relative_to(root)
            and not any((p / '.git').exists() or (p / '.git').is_symlink() for p in (output, *output.parents)),
            'Archive output must be separate scratch outside every Git worktree')
    manifest, result, result_hash, expected = candidate_inventory(root, args.candidate_verifier_result)
    excluded = excluded_outputs(root, manifest, expected)
    retained = {name: row for name, row in expected.items() if name not in excluded}
    zip_identity = verify_provider_zip(args.artifact_zip, args.provider_zip_sha256, expected)
    output.mkdir(parents=True)
    partial = output / 'conservation-raw-evidence.tar.xz.partial'
    make_archive(partial, root, retained)
    verify_archive(partial, retained)
    for name, row in expected.items():
        require(fingerprint(root / name) == row, 'Candidate source changed during archival: ' + name)
    require(fingerprint(args.artifact_zip) == zip_identity
            and fingerprint(args.candidate_verifier_result) == result_hash
            and fingerprint(Path(__file__)) == helper_identity, 'Provider/result/helper source changed during archival')
    archive = output / 'conservation-raw-evidence.tar.xz'
    partial.rename(archive)
    inventory = {'schema': 'gexahedron.conservation-raw-evidence-archive/v1', 'accepted': False,
                 'status': 'archive-bytes-verified', 'provider_zip': zip_identity,
                 'archive_helper': helper_identity,
                 'candidate_manifest': expected['manifest.json'], 'candidate_verifier_result': result_hash,
                 'run_id': result['run_id'], 'run_attempt': result['run_attempt'],
                 'workflow_commit': result['workflow_commit'], 'source_dag_sha256': result['source_dag_sha256'],
                 'archive': {'file': archive.name, **fingerprint(archive)},
                 'retained_member_count': len(retained), 'retained_payload_bytes': sum(x['bytes'] for x in retained.values()),
                 'retained_files': retained, 'excluded_part_count': len(excluded),
                 'excluded_payload_bytes': sum(x['bytes'] for x in excluded.values()),
                 'excluded_compiled_output_parts': excluded,
                 'normalization': {'format': 'PAX tar.xz', 'xz_preset': 6, 'order': 'sorted member names',
                                   'mtime': 0, 'uid': 0, 'gid': 0, 'uname': '', 'gname': '', 'mode': '0644'},
                 'scope': 'Every candidate file is retained except exactly six compiled output parts per forced module. '
                          'All original complete inventories, raw receipts/logs, DAGs, sources, configurations, helpers, '
                          'workflow and audit bytes are retained. The excluded output hashes remain in the original '
                          'inventories and are listed here. This archive does not retain those output bytes or establish '
                          'their permanent availability. Persistence of this scratch archive requires a later save/publish '
                          'step; no proof acceptance or repository status change is granted.'}
    index = output / 'archive-inventory.json'
    write_json(index, inventory)
    print(json.dumps({'status': 'archive-bytes-verified', 'accepted': False,
                      'archive': str(archive), 'archive_sha256': inventory['archive']['sha256'],
                      'inventory': str(index), 'inventory_sha256': fingerprint(index)['sha256'],
                      'retained_members': len(retained), 'excluded_parts': len(excluded)}, indent=2, sort_keys=True))


if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        print(json.dumps({'status': 'archive-refused', 'accepted': False, 'error': str(error)}, sort_keys=True))
        raise SystemExit(1)
