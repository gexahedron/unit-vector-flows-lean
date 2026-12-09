#!/usr/bin/env python3
"""Independent, read-only integrity review of the three-pass diagnostic delta."""
import hashlib
import json
from pathlib import Path, PurePosixPath
import tarfile

if not __debug__:
    raise SystemExit("Optimized Python is not supported")

BUILD = Path('/home/agent/jain-1d3d/build')
REPO = Path('/home/agent/jain-1d3d/main-repo')
ARCHIVE = BUILD / 'portable-progress-delta-1/fresh-progress-delta-1.tar.gz'
EXPECTED = 'b0b6d945dc3716c6951f010a8518a4fe05d4ea3d74d67ce7ad7dc4253622a684'

def digest(data):
    return hashlib.sha256(data).hexdigest()

assert digest(ARCHIVE.read_bytes()) == EXPECTED
with tarfile.open(ARCHIVE, 'r:gz') as tar:
    members = tar.getmembers()
    assert len({m.name for m in members}) == len(members) == 29
    for member in members:
        name = PurePosixPath(member.name)
        assert member.isfile() and not name.is_absolute() and '..' not in name.parts
    data = {m.name: tar.extractfile(m).read() for m in members}
manifest = json.loads(data['manifest.json'])
assert set(data) == {'manifest.json'} | set(manifest['files'])
for name, entry in manifest['files'].items():
    assert len(data[name]) == entry['bytes'], name
    assert digest(data[name]) == entry['sha256'], name
external_manifest = BUILD / 'portable-progress-delta-1/fresh-progress-delta-1.manifest.json'
assert external_manifest.read_bytes() == data['manifest.json']

base_archive = BUILD / 'portable-progress/fresh-progress-106.tar.gz'
assert digest(base_archive.read_bytes()) == manifest['base_archive_sha256']
with tarfile.open(base_archive, 'r:gz') as tar:
    base_bytes = tar.extractfile('manifest.json').read()
assert digest(base_bytes) == manifest['base_manifest_sha256']
base = json.loads(base_bytes)
assert set(base['passed_modules']).isdisjoint(manifest['passed_modules'])
assert len(base['passed_modules']) == 106
assert len(manifest['passed_modules']) == 3

for name, expected in manifest['configuration_sha256'].items():
    assert digest((REPO / name).read_bytes()) == expected, name
for name, expected in manifest['baseline_qualification_sha256'].items():
    assert digest((BUILD / name).read_bytes()) == expected, name
compiler = Path(manifest['original_runtime']) / 'bin/lean'
assert digest(compiler.read_bytes()) == manifest['compiler_sha256']
driver = BUILD / 'resource-recovery-after-light-checkout/qualified_build.py'
driver_sha = digest(driver.read_bytes())

suffixes = {'.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig'}
imports = {}
results = []
for module, entry in manifest['passed_modules'].items():
    source_path = module.replace('.', '/') + '.lean'
    source = data['sources/' + source_path]
    assert digest(source) == entry['source_sha256']
    assert (REPO / source_path).read_bytes() == source
    receipt = json.loads(data[entry['receipt']])
    assert receipt['module'] == module and receipt['status'] == 'passed'
    assert receipt['exit_code'] == 0 and receipt['inputs_stable'] is True
    assert receipt['source_sha256'] == digest(source)
    assert receipt['source_commit'] == entry['original_source_commit']
    assert receipt['compiler_sha256'] == manifest['compiler_sha256']
    assert receipt['driver_sha256'] == driver_sha
    assert '-DwarningAsError=true' in receipt['command']
    log_name = 'logs/' + module + '.log'
    assert digest(data[log_name]) == receipt['log_sha256']
    stem = module.replace('.', '/')
    assert set(entry['outputs']) == {stem + suffix for suffix in suffixes}
    expected_receipt_outputs = {}
    for relative, expected in entry['outputs'].items():
        assert digest(data['outputs/' + relative]) == expected
        absolute = str(Path(manifest['original_namespace']) / relative)
        assert digest(Path(absolute).read_bytes()) == expected, absolute
        expected_receipt_outputs[absolute] = expected
    assert receipt['outputs_sha256'] == expected_receipt_outputs
    for name, expected in receipt['imports_sha256'].items():
        if name in imports:
            assert imports[name] == expected
        else:
            assert digest(Path(name).read_bytes()) == expected, name
            imports[name] = expected
    results.append({'module': module, 'seconds': receipt['elapsed_seconds'],
                    'source_sha256': receipt['source_sha256']})

result = {
    'reviewer': '/root', 'decision': 'PASS for diagnostic archive integrity only',
    'archive_sha256': EXPECTED, 'archive_bytes': ARCHIVE.stat().st_size,
    'safe_unique_members': len(data), 'new_modules': results,
    'base_modules': 106, 'total_diagnostic_modules': 109,
    'delta_output_count': 18,
    'delta_output_bytes': sum(len(v) for k,v in data.items() if k.startswith('outputs/')),
    'distinct_current_import_artifacts_verified': len(imports),
    'original_compiler_and_loaded_driver_verified': True,
    'source_and_configuration_bytes_verified': True,
    'baseline_qualification_records_verified': True,
    'new_baseline_qualification_or_replay_performed': False,
    'full_fresh_owned_gate_or_audit_pass_claimed': False,
    'review_script_sha256': digest(Path(__file__).read_bytes()),
}
target = BUILD / 'review-delta-1-root.json'
target.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
