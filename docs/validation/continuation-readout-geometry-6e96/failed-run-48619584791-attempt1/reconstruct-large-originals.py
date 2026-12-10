"""Verify/reassemble the exact mirrored text records; no compiler execution."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath

parser = argparse.ArgumentParser()
parser.add_argument('--out', type=Path, help='Optional new directory; verification alone writes nothing.')
args = parser.parse_args()
base = Path(__file__).resolve().parent
manifest = json.loads((base / 'large-originals.manifest.json').read_bytes())
assert manifest['schema'] == 'lossless-large-original-text/v1'
seen = set()
records = []
for record in manifest['records']:
    relative = PurePosixPath(record['original'])
    assert not relative.is_absolute() and str(relative) == record['original']
    assert '..' not in relative.parts and '\\' not in record['original']
    assert record['original'] not in seen
    seen.add(record['original'])
    pieces = []
    for part in record['parts']:
        name = PurePosixPath(part['path'])
        assert not name.is_absolute() and str(name) == part['path']
        assert '..' not in name.parts and '\\' not in part['path']
        source = base / name
        assert source.resolve().is_relative_to(base)
        data = source.read_bytes()
        assert len(data) == part['bytes']
        assert hashlib.sha256(data).hexdigest() == part['sha256']
        assert hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest() == part['git_blob']
        pieces.append(data)
    data = b''.join(pieces)
    assert len(data) == record['bytes']
    assert hashlib.sha256(data).hexdigest() == record['sha256']
    data.decode('utf-8')
    records.append((relative, data))
if args.out is not None:
    args.out.mkdir(parents=True, exist_ok=False)
    for relative, data in records:
        target = args.out / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open('xb') as stream:
            stream.write(data)
print(json.dumps({'status': 'mirrored-original-text-reconstructed-and-verified',
                  'records': len(records), 'bytes': sum(len(data) for _, data in records),
                  'large_original': manifest['large_original']}, indent=2))
