"""Independent byte/storage check; never grants mathematical acceptance."""
from pathlib import Path, PurePosixPath
import hashlib
import io
import json
import subprocess
import tarfile

REPO = Path('/home/agent/jain-268b/repo')
PACKET = REPO / 'docs/validation/continuation-limit-uniqueness-268b/restart-progress-1796855189958507123'
OUT = Path('/home/agent/jain-268b/review/restart/progress-packet-review.json')
PARTS = {'.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig'}
sha = lambda data: hashlib.sha256(data).hexdigest()


def safe(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and '..' not in p.parts and str(p) == name
    return p


manifest_bytes = (PACKET / 'manifest.json').read_bytes()
manifest = json.loads(manifest_bytes)
assert sha(manifest_bytes) == '5fb2c4612c37706f9a46088b7e3a8a7db23bf06b77b63468f6b9507a9ae6ae93'
assert manifest['acceptance'] == 'none'
assert manifest['status'] == 'new-post-restart-qualified-dependency-and-diagnostic-progress-only'
index_bytes = (PACKET / manifest['archive']['index']['path']).read_bytes()
assert sha(index_bytes) == manifest['archive']['index']['sha256']
index = json.loads(index_bytes)['files']
payload = io.BytesIO()
part_paths = []
for part in manifest['archive']['parts']:
    safe(part['path'])
    assert part['path'] not in part_paths
    part_paths.append(part['path'])
    path = PACKET / part['path']
    assert path.is_file() and not path.is_symlink()
    data = path.read_bytes()
    assert len(data) == part['bytes'] and sha(data) == part['sha256']
    payload.write(data)
assert set(part_paths) == {str(p.relative_to(PACKET)) for p in (PACKET / 'payload.parts').iterdir()}
assert payload.tell() == manifest['archive']['bytes']
assert sha(payload.getbuffer()) == manifest['archive']['sha256']
payload.seek(0)
seen = set()
small_json = {}
uncompressed = 0
with tarfile.open(fileobj=payload, mode='r|gz') as archive:
    for member in archive:
        safe(member.name)
        assert member.isfile() and member.name not in seen and member.name in index
        seen.add(member.name)
        h = hashlib.sha256()
        size = 0
        selected = member.name.endswith('.json') and member.size < 100_000
        saved = bytearray() if selected else None
        with archive.extractfile(member) as stream:
            while block := stream.read(1024 * 1024):
                h.update(block)
                size += len(block)
                if saved is not None:
                    saved.extend(block)
        assert h.hexdigest() == index[member.name]['sha256']
        assert size == index[member.name]['bytes'] == member.size
        uncompressed += size
        if saved is not None:
            small_json[member.name] = json.loads(saved)
assert seen == set(index) and len(seen) == manifest['archive']['files'] == 163

records = []
for item in manifest['records']:
    prefix = 'progress/' + item['run'] + '/'
    method = small_json[prefix + 'method.json']
    completion = small_json[prefix + 'completion.json']
    plan = small_json[prefix + 'plan.json']
    receipts = small_json[prefix + 'run/strict-results.json']['records']
    assert len(receipts) == 1
    row = receipts[0]
    assert row['module'] == method['module'] == item['module']
    assert row['status'] == item['status'] == 'passed' and row['exit_code'] == 0
    assert row['inputs_stable'] is True and completion['inherited_project_stable'] is True
    assert completion['exit_code'] == 0 and completion['acceptance'] == 'none'
    assert method['acceptance'] == 'none-progress-only'
    assert item['source_matches_head'] == method['source_matches_head']
    assert item['source_sha256'] == row['source_sha256'] == method['source_sha256']
    assert plan['source_sha256'][item['module']] == item['source_sha256']
    assert index[prefix + 'driver.py']['sha256'] == method['driver_sha256']
    assert index[prefix + 'run/strict-results.json']['sha256'] == completion['strict_results_sha256']
    assert index[prefix + 'run/logs/' + row['module'] + '.log']['sha256'] == row['log_sha256']
    stem = 'strict/' + item['module'].replace('.', '/')
    assert set(row['outputs_sha256']) == {stem + suffix for suffix in PARTS}
    for relative, digest in row['outputs_sha256'].items():
        assert index[prefix + 'run/' + relative]['sha256'] == digest
    published = subprocess.check_output(
        ['git', 'show', method['source_commit'] + ':' + item['module'].replace('.', '/') + '.lean'], cwd=REPO)
    assert (sha(published) == item['source_sha256']) == item['source_matches_head']
    source_snapshot = prefix + 'source.lean'
    if source_snapshot in index:
        assert index[source_snapshot]['sha256'] == item['source_sha256']
    else:
        assert item['source_matches_head'] is True
    for filename, field in [('ci.py', 'common_driver_sha256'), ('lean_gate.py', 'common_gate_sha256')]:
        original = subprocess.check_output(['git', 'show', method['source_commit'] + ':tools/lean/' + filename], cwd=REPO)
        assert sha(original) == method[field]
    records.append({'module': row['module'], 'run': item['run'], 'status': row['status'],
                    'source_matches_head': item['source_matches_head'],
                    'source_snapshot_in_packet': source_snapshot in index,
                    'source_commit': method['source_commit'], 'source_sha256': item['source_sha256'],
                    'six_output_facets_match_receipt': True, 'log_matches_receipt': True})

provisional = []
for name, row in small_json.items():
    if name.startswith('provisional/') and name.endswith('/result.json'):
        assert row['acceptance'] == 'none'
        prefix = name.rsplit('/', 1)[0] + '/'
        assert index[prefix + 'lean.log']['sha256'] == row['log_sha256']
        assert index[prefix + 'driver.py']['sha256'] == row['driver_sha256']
        provisional.append({'module': row['module'], 'exit_code': row['exit_code'],
                             'remaining_gates': row['remaining_gates'], 'acceptance': row['acceptance']})

assert (PACKET / 'manifest.json').read_bytes() == manifest_bytes
result = {'schema': '268b-independent-progress-storage-review-v1',
          'status': 'raw-storage-and-scope-GO', 'mathematical_acceptance': False,
          'manifest_sha256': sha(manifest_bytes), 'index_sha256': sha(index_bytes),
          'payload_sha256': manifest['archive']['sha256'],
          'payload_bytes': manifest['archive']['bytes'], 'parts_verified': len(part_paths),
          'members_verified': len(seen), 'uncompressed_bytes': uncompressed,
          'completed_common_records': records, 'provisional_records': provisional,
          'limits': manifest['limits'],
          'scope': 'Original bytes, receipt/source/log/output consistency, and honest progress labels only. Full final freshness, audit, and mathematical acceptance remain pending.'}
OUT.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k not in ('completed_common_records', 'provisional_records', 'limits')}, indent=2))
