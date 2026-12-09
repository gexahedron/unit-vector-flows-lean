#!/usr/bin/env python3
"""Select raw proof evidence from an authenticated standard Lean CI artifact.

Run on a temporary transport runner when the original ZIP is too large for the
local workspace. This uses the original artifact, never restores its cache and
never invokes Lean. It reads/hashes every original ZIP and checkpoint byte, but
retains only checkpoint metadata, the latest run's receipts/logs/owned outputs,
primary API responses, and the exact source files. It grants no proof status.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import sqlite3
import tarfile
import tempfile
import zipfile


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def copy_stream(source, target=None):
    h, size = hashlib.sha256(), 0
    for block in iter(lambda: source.read(1024 * 1024), b''):
        h.update(block)
        size += len(block)
        if target is not None:
            target.write(block)
    return h.hexdigest(), size


def canonical(name):
    p = PurePosixPath(name)
    return not p.is_absolute() and '..' not in p.parts and p.as_posix() == name and '\\' not in name


class HashReader:
    def __init__(self, source):
        self.source, self.hash, self.bytes = source, hashlib.sha256(), 0

    def read(self, size=-1):
        value = self.source.read(size)
        self.hash.update(value)
        self.bytes += len(value)
        return value


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--zip', type=Path, required=True)
    p.add_argument('--artifact-api', type=Path, required=True)
    p.add_argument('--run-api', type=Path, required=True)
    p.add_argument('--jobs-api', type=Path, required=True)
    p.add_argument('--integration-api', type=Path, required=True)
    p.add_argument('--job-log', type=Path, required=True)
    p.add_argument('--repo', type=Path, required=True)
    p.add_argument('--independent-reviewer', type=Path, default=Path('/tmp/jain-6c82-evidence-review.py'))
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--budget-mib', type=int, default=384)
    a = p.parse_args()
    spec = importlib.util.spec_from_file_location('independent_6c82', a.independent_reviewer)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    artifact = read(a.artifact_api)
    require(artifact.get('workflow_run', {}).get('id') == 48190535899,
            'Artifact does not belong to the designated original run')
    require(artifact.get('name') == 'lean-checkpoint-1' and not artifact.get('expired', True),
            'Wrong or expired original artifact')
    expected_zip = artifact.get('digest', '')
    require(expected_zip.startswith('sha256:') and sha(a.zip) == expected_zip[7:],
            'Original ZIP bytes do not match the primary provider artifact digest')
    require(a.zip.stat().st_size == artifact['size_in_bytes'], 'Provider ZIP size mismatch')
    require(not a.output.exists(), 'Refusing to overwrite an existing transport packet')
    a.output.mkdir(parents=True)
    budget, kept, total, count = a.budget_mib * 1024**2, 0, 0, 0
    run_prefix = None
    with tempfile.TemporaryDirectory(prefix='jain-6c82-transport-') as tmp:
        db = sqlite3.connect(str(Path(tmp) / 'inventory.sqlite'))
        db.execute('CREATE TABLE expected(name TEXT PRIMARY KEY, digest TEXT)')
        db.execute('CREATE TABLE observed(name TEXT PRIMARY KEY, digest TEXT, bytes INTEGER)')
        with zipfile.ZipFile(a.zip) as z:
            names = z.namelist()
            require(len(names) == 2 and set(names) == {'checkpoint.tar.gz', 'checkpoint.sha256'},
                    'Standard artifact must contain exactly checkpoint.tar.gz and checkpoint.sha256')
            require(z.getinfo('checkpoint.sha256').file_size < 1024, 'Oversize checksum member')
            checksum_bytes = z.read('checkpoint.sha256')
            checksum = checksum_bytes.decode().split()
            require(len(checksum) == 2 and checksum[1] == 'checkpoint.tar.gz', 'Malformed original checksum')
            (a.output / 'checkpoint.sha256').write_bytes(checksum_bytes)
            with z.open('checkpoint.tar.gz') as original:
                hashing = HashReader(original)
                with tarfile.open(fileobj=hashing, mode='r|gz') as tar:
                    for member in tar:
                        require(member.isfile() and canonical(member.name), 'Unsafe checkpoint member: ' + member.name)
                        total += member.size
                        require(total <= 64 * 1024**3, 'Original checkpoint exceeds common 64 GiB limit')
                        if count == 0:
                            require(member.name == 'checkpoint.json' and member.size < 64 * 1024**2,
                                    'Original checkpoint must begin with its bounded metadata')
                            marker = a.output / 'checkpoint.json'
                            with tar.extractfile(member) as source, marker.open('xb') as dest:
                                copy_stream(source, dest)
                            kept += member.size
                            for name, digest in m.stream_map(marker, 'files_sha256'):
                                require(canonical(name) and (name.startswith('cache/') or name.startswith('runs/')),
                                        'Nonstandard checkpoint inventory path: ' + name)
                                db.execute('INSERT INTO expected VALUES(?,?)', (name, digest))
                            count += 1
                            continue
                        target = None
                        if member.name.startswith('runs/'):
                            parts = PurePosixPath(member.name).parts
                            require(len(parts) >= 3 and parts[1].isdigit(), 'Malformed run member')
                            prefix = '/'.join(parts[:2])
                            require(run_prefix is None or prefix == run_prefix, 'Checkpoint contains multiple latest runs')
                            run_prefix = prefix
                            rel = PurePosixPath(*parts[2:])
                            if rel.parts[0] == 'strict':
                                allowed = {'strict/' + module.replace('.', '/') + suffix
                                           for module in m.OWNED for suffix in m.PARTS}
                                require(rel.as_posix() in allowed, 'Unexpected strict owned output: ' + rel.as_posix())
                            else:
                                require(rel.parts[0] == 'logs' or (len(rel.parts) == 1 and rel.suffix == '.json'),
                                        'Unexpected common run evidence member: ' + rel.as_posix())
                            target = a.output / 'run' / str(rel)
                            kept += member.size
                            require(kept <= budget, 'Selected raw proof packet exceeds explicit budget')
                            target.parent.mkdir(parents=True, exist_ok=True)
                        else:
                            require(member.name.startswith('cache/'), 'Unknown original checkpoint member')
                        with tar.extractfile(member) as source:
                            if target is not None:
                                with target.open('xb') as dest:
                                    value, actual_size = copy_stream(source, dest)
                            else:
                                value, actual_size = copy_stream(source)
                        require(actual_size == member.size, 'Short checkpoint member')
                        require(db.execute('SELECT digest FROM expected WHERE name=?', (member.name,)).fetchone() == (value,),
                                'Original checkpoint member does not match raw metadata: ' + member.name)
                        db.execute('INSERT INTO observed VALUES(?,?,?)', (member.name, value, actual_size))
                        count += 1
                # Include gzip padding/trailer and any remaining underlying bytes.
                while hashing.read(1024 * 1024):
                    pass
                require(hashing.hash.hexdigest() == checksum[0], 'Original checkpoint compressed-byte checksum mismatch')
        require(db.execute('SELECT count(*) FROM expected').fetchone()[0] == count - 1,
                'Missing or duplicated original checkpoint inventory members')
        require(db.execute('SELECT count(*) FROM expected LEFT JOIN observed USING(name) WHERE observed.name IS NULL').fetchone()[0] == 0,
                'Original inventory contains absent payload members')
        db.close()
    require(run_prefix is not None, 'Original checkpoint lacks latest run evidence')
    primary = a.output / 'primary'
    primary.mkdir()
    for name, path in [('artifact.json', a.artifact_api), ('run.json', a.run_api), ('jobs.json', a.jobs_api),
                       ('integration.json', a.integration_api), ('job.log', a.job_log)]:
        raw = path.read_bytes()
        kept += len(raw)
        require(kept <= budget, 'Packet budget exceeded by required primary evidence')
        (primary / name).write_bytes(raw)
    source_paths = [m.source_name(x) for x in m.OWNED]
    source_paths += [*m.CONFIGS, m.MANIFEST, 'tools/lean/ci.py', 'tools/lean/lean_gate.py',
                     '.github/workflows/lean-ci.yml', m.EVIDENCE + 'original-action.json',
                     m.EVIDENCE + 'source-provenance.json', m.EVIDENCE + 'source-review.md']
    for name in source_paths:
        dest = a.output / 'source' / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        raw = (a.repo / name).read_bytes()
        kept += len(raw)
        require(kept <= budget, 'Packet budget exceeded by exact source closure')
        dest.write_bytes(raw)
    reviewers = a.output / 'reviewers'
    reviewers.mkdir()
    for name, path in [('transport.py', Path(__file__)), ('base.py', a.independent_reviewer)]:
        raw = path.read_bytes()
        kept += len(raw)
        require(kept <= budget, 'Packet budget exceeded by reviewer sources')
        (reviewers / name).write_bytes(raw)
    inventory = {p.relative_to(a.output).as_posix(): {'sha256': sha(p), 'bytes': p.stat().st_size}
                 for p in sorted(a.output.rglob('*')) if p.is_file()}
    transport = {'schema': 'jain-autonomous-weights-selective-transport-6c82/v1',
                 'acceptance': 'transport-integrity-only-no-proof-or-blueprint-acceptance',
                 'original_run_id': 48190535899, 'original_job_id': 147916863844, 'original_attempt': 1,
                 'original_artifact_id': artifact['id'], 'original_zip_sha256': expected_zip[7:],
                 'original_checkpoint_sha256': checksum[0], 'original_checkpoint_members_verified': count,
                 'original_uncompressed_member_bytes': total, 'original_run_prefix': run_prefix,
                 'retained_file_bytes': kept, 'files': inventory,
                 'cache_payload_retained': False, 'all_original_cache_payload_bytes_hashed_and_discarded': True,
                 'transport_source_sha256': sha(Path(__file__)), 'reviewer_source_sha256': sha(a.independent_reviewer)}
    (a.output / 'transport.json').write_text(json.dumps(transport, indent=2, sort_keys=True) + '\n')
    archive = a.output.with_suffix('.tar.gz')
    require(not archive.exists(), 'Refusing to overwrite packet archive')
    with tarfile.open(archive, 'w:gz', compresslevel=6) as tar:
        for path in sorted(a.output.rglob('*')):
            if path.is_file():
                tar.add(path, arcname=path.relative_to(a.output).as_posix(), recursive=False)
    receipt_path = a.output.with_suffix('.transport-receipt.json')
    require(not receipt_path.exists(), 'Refusing to overwrite a local transport receipt')
    receipt_path.write_text(json.dumps({
        'schema': 'jain-6c82-local-transport-execution/v1',
        'transport_status': 'raw-original-bytes-verified',
        'original_artifact_id': artifact['id'], 'original_zip_sha256': expected_zip[7:],
        'transport_json_sha256': sha(a.output / 'transport.json'),
        'reviewed_transport_source_sha256': sha(Path(__file__)),
        'packet_archive_sha256': sha(archive),
        'scope': 'Actual local execution receipt; remote execution additionally requires primary transport-run and pinned-workflow authentication.'
    }, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'archive': str(archive), 'sha256': sha(archive), 'bytes': archive.stat().st_size,
                      'retained_raw_bytes': kept, 'receipt': str(receipt_path), 'acceptance': 'transport-only'}))


if __name__ == '__main__':
    main()
