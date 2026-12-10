"""Verify/reassemble the exact hosted readable ZIP; never execute its contents."""
import argparse
import base64
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import stat
import zipfile

parser = argparse.ArgumentParser()
parser.add_argument('--out', type=Path, help='Optional new ZIP file; verification alone writes nothing.')
args = parser.parse_args()
base = Path(__file__).resolve().parent
manifest = json.loads((base / 'archive.manifest.json').read_bytes())
assert manifest['schema'] == 'lossless-hosted-readable-zip/v1'
assert manifest['run'] == 48612366830 and manifest['attempt'] == 1
assert manifest['source_commit'] == '0e2d5a7acaa1681f7e9e7fce921d92664c780691'
assert manifest['producer_commit'] == '97b709697ba589a5f215a4b8300eec3973746168'
assert manifest['artifact_id'] == 16436879570
assert manifest['bytes'] == 1964850
assert manifest['sha256'] == '7d7a666a415e82b01ad98e5c454b8dbd0e9bfa08a6b4c826e3d34f3ce6305b31'

def safe(name):
    path = PurePosixPath(name)
    assert name and not path.is_absolute() and str(path) == name
    assert '\\' not in name and '\0' not in name and '..' not in path.parts
    return path

encoded = []
seen = set()
for i, record in enumerate(manifest['parts']):
    expected = f'archive/original-readable.zip.part-{i:03d}.b64'
    assert record['path'] == expected and expected not in seen
    seen.add(expected)
    path = base / safe(expected)
    assert path.resolve().is_relative_to(base)
    data = path.read_bytes()
    assert len(data) == record['bytes']
    assert hashlib.sha256(data).hexdigest() == record['sha256']
    assert hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest() == record['git_blob']
    assert data.endswith(b'\n') and b'\n' not in data[:-1] and b'\r' not in data
    assert len(data) <= 48001
    encoded.append(data[:-1])
assert len(encoded) == 55
encoded = b''.join(encoded)
original = base64.b64decode(encoded, validate=True)
assert base64.b64encode(original) == encoded
assert len(original) == manifest['bytes']
assert hashlib.sha256(original).hexdigest() == manifest['sha256']
expected_members = {r['path']: r for r in manifest['members']}
assert len(expected_members) == len(manifest['members']) == 25
with zipfile.ZipFile(io.BytesIO(original)) as archive:
    infos = archive.infolist()
    assert len(infos) == len(expected_members)
    assert len({i.filename for i in infos}) == len(infos)
    assert {i.filename for i in infos} == set(expected_members)
    contents = {}
    for info in infos:
        safe(info.filename)
        assert not info.is_dir() and not info.flag_bits & 1
        assert not stat.S_ISLNK(info.external_attr >> 16)
        data = archive.read(info)
        record = expected_members[info.filename]
        assert len(data) == info.file_size == record['bytes']
        assert hashlib.sha256(data).hexdigest() == record['sha256']
        data.decode('utf-8')
        contents[info.filename] = data
    index = json.loads(contents['index.json'])
    assert index['source_commit'] == manifest['source_commit']
    assert index['producer']['GITHUB_SHA'] == manifest['producer_commit']
    assert index['producer']['GITHUB_WORKFLOW_SHA'] == manifest['producer_commit']
    assert index['producer']['GITHUB_REPOSITORY'] == 'gexahedron/unit-vector-flows-lean'
    assert index['producer']['GITHUB_EVENT_NAME'] == 'push'
    assert int(index['producer']['GITHUB_RUN_ID']) == manifest['run']
    assert int(index['producer']['GITHUB_RUN_ATTEMPT']) == 1
    assert len(index['files']) == 24
    assert set(index['files']) == set(contents) - {'index.json'}
    for name, record in index['files'].items():
        data = contents[name]
        assert len(data) == record['bytes']
        assert hashlib.sha256(data).hexdigest() == record['sha256']
if args.out is not None:
    with args.out.open('xb') as stream:
        stream.write(original)
print(json.dumps({'status': 'original-readable-zip-reconstructed-and-verified',
                  'bytes': len(original), 'sha256': hashlib.sha256(original).hexdigest(),
                  'members': 25, 'indexed_files': 24,
                  'scope': 'Transport integrity and original index consistency only; no Lean execution or binary replay.'}, indent=2))
