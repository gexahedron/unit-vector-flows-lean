#!/usr/bin/env python3
"""Read-only measurement of the actual authenticated packet, without extraction."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import time
import tarfile
import zipfile

ROOT = Path('/tmp/jain-6c82-recovery-phase/measurement-642')
PACKET = Path('/tmp/jain-6c82-artifacts/compact-642-provider.zip')
ZIP_SHA = '54f569988f549bc5b6eb2c0ebc75a81b75bb5806f94103251315cecdf36a6fa9'
EXPECTED_NAMES = {'cache-coverage.json', 'cache-producer-artifacts.json', 'cache-producer-artifact.json', 'cache-producer-jobs.json', 'cache-producer-run.json', 'checkpoint.sha256', 'checkpoint.tar.gz', 'common-fetch.log', 'common-pack.log', 'native-hydration.json', 'native-hydration.log', 'provenance.json', 'raw-packet.json', 'source-qualification.json', 'source-qualification.log'}
MIB = 1024**2

def require(ok, message):
    if not ok:
        raise ValueError(message)

def write(name, data):
    (ROOT/name).write_text(json.dumps(data, indent=2, sort_keys=True)+'\n')

def digest_stream(source, expected, capture=False):
    digest, total, blocks = hashlib.sha256(), 0, []
    while chunk := source.read(MIB):
        total += len(chunk)
        require(total <= expected, 'Member exceeds its declared size')
        digest.update(chunk)
        if capture:
            blocks.append(chunk)
    require(total == expected, 'Member is truncated')
    return digest.hexdigest(), b''.join(blocks) if capture else None

def pairs(items):
    result = {}
    for name, value in items:
        require(name not in result, 'Duplicate checkpoint JSON key')
        result[name] = value
    return result

def main():
    ROOT.mkdir(exist_ok=True)
    started = time.monotonic()
    with PACKET.open('rb') as stream:
        zip_sha = hashlib.file_digest(stream, 'sha256').hexdigest()
    require(PACKET.stat().st_size == 83185535 and zip_sha == ZIP_SHA, 'Actual provider ZIP changed')
    outer = []
    with zipfile.ZipFile(PACKET) as archive:
        require(len(archive.infolist()) == 15 and set(archive.namelist()) == EXPECTED_NAMES, 'Exact original outer members differ')
        require(archive.getinfo('raw-packet.json').file_size <= 1024*1024, 'Oversized raw packet marker')
        raw_packet = json.loads(archive.read('raw-packet.json'), object_pairs_hook=pairs)
        require(raw_packet['proof_commit'] == '64249185c6924e54ab153103e1688ec4a5a0ea0d', 'Wrong actual proof')
        for member in archive.infolist():
            require(not member.is_dir(), 'Unexpected outer directory')
            with archive.open(member) as stream:
                digest, _ = digest_stream(stream, member.file_size)
            outer.append({'name':member.filename, 'bytes':member.file_size,
                          'stored_bytes':member.compress_size, 'sha256':digest})
        require(len(outer) == 15, 'Outer member count changed')
        gz = next(row for row in outer if row['name'] == 'checkpoint.tar.gz')
        require(gz['bytes'] == raw_packet['archive_bytes'] and gz['sha256'] == raw_packet['archive_sha256'], 'Actual checkpoint gzip differs from authenticated outer raw-packet marker')
        require(archive.read('checkpoint.sha256') == (gz['sha256'] + '  checkpoint.tar.gz\n').encode(), 'Original checksum differs')
        write('outer-inventory.json', outer)
        rows, seen, total, marker = [], set(), 0, None
        with archive.open('checkpoint.tar.gz') as compressed:
            with tarfile.open(fileobj=compressed, mode='r|gz') as checkpoint:
                for member in checkpoint:
                    name = member.name
                    path = PurePosixPath(name)
                    require(member.isreg() and not member.sparse and name not in seen
                            and not path.is_absolute() and path.as_posix() == name
                            and all(part not in {'', '.', '..'} for part in path.parts),
                            'Unexpected member type/path or duplicate')
                    seen.add(name)
                    total += member.size
                    require(len(rows) < 256 and 0 <= member.size and total <= 32*1024**3,
                            'Measurement-only operational bound exceeded')
                    capture = name == 'checkpoint.json'
                    require(not capture or member.size <= 32*MIB, 'Oversized checkpoint marker')
                    with checkpoint.extractfile(member) as stream:
                        digest, raw = digest_stream(stream, member.size, capture)
                    row = {'name':name, 'bytes':member.size, 'sha256':digest}
                    rows.append(row)
                    if capture:
                        marker = json.loads(raw, object_pairs_hook=pairs)
                    write('inner-inventory.in-progress.json', rows)
                    print(json.dumps({'hashed_members':len(rows), 'member_bytes':member.size,
                                      'member':name, 'total_uncompressed_bytes':total}), flush=True)
        require(marker is not None and len(rows) == 63 and len(marker['files_sha256']) == 62, 'Checkpoint marker or exact63/62 inventory differs')
        inventory = {row['name']:row['sha256'] for row in rows if row['name'] != 'checkpoint.json'}
        require(marker['files_sha256'] == inventory, 'Full actual member hashes differ from original marker')
        write('inner-inventory.json', rows)
        write('checkpoint-metadata.json', marker)
        categories = {}
        for row in rows:
            if row['name'] == 'checkpoint.json':
                key = 'checkpoint-marker'
            elif '/logs/' in row['name']:
                key = 'raw-logs'
            elif '/strict/' in row['name']:
                key = 'fresh-owned-companions'
            else:
                key = 'raw-receipts'
            group = categories.setdefault(key, {'members':0, 'bytes':0})
            group['members'] += 1
            group['bytes'] += row['bytes']
        report = {'schema':'jain-6c82-actual-checkpoint-size-measurement/v1', 'accepted':False,
                  'purpose':'Read-only byte measurement, not proof acceptance or an amended protocol',
                  'zip':{'bytes':PACKET.stat().st_size,'sha256':zip_sha},
                  'outer_members':len(outer), 'outer_decoded_bytes':sum(row['bytes'] for row in outer),
                  'checkpoint_gzip':gz, 'inner_members_including_marker':len(rows),
                  'original_manifest_file_count':len(marker['files_sha256']),
                  'all_original_manifest_file_hashes_matched':True,
                  'inner_uncompressed_payload_bytes':total, 'categories':categories,
                  'largest_members':sorted(rows,key=lambda row:row['bytes'],reverse=True)[:10],
                  'frozen_512MiB_payload_limit':512*MIB,
                  'fits_frozen_512MiB_payload_limit':total<=512*MIB,
                  'proposed_2GiB_payload_limit':2*1024**3,
                  'fits_proposed_2GiB_payload_limit':total<=2*1024**3,
                  'full_public_type_count':None,
                  'type_review_status':'Not parsed or accepted by measurement',
                  'memory_information':Path('/proc/meminfo').read_text(),
                  'measurement_script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  'source_commit':marker.get('source_commit'), 'producer':marker.get('producer'),
                  'elapsed_seconds':time.monotonic()-started, 'compiled_files_extracted':0,
                  'source_files_modified':0}
        write('measurement-report.json', report)
        print(json.dumps({'complete':True,'inner_members':len(rows),'manifest_files':len(inventory),
                          'total_uncompressed_bytes':total,'all_hashes_match':True,
                          'fits_frozen_512MiB':total<=512*MIB,'accepted':False}),flush=True)

if __name__ == '__main__':
    main()
