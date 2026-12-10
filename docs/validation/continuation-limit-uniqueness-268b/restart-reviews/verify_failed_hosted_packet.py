"""Independent original-provider byte review of the failed hosted run only."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import stat
import subprocess
import zipfile

repo = Path('/home/agent/jain-268b/repo')
base = Path('/home/agent/jain-268b/build-restart/hosted-48414911369-1')
out = Path('/home/agent/jain-268b/review/restart/hosted-48414911369-byte-review.json')
sha = lambda b: hashlib.sha256(b).hexdigest()
proof = '59e0bf14c8c872203a3bc781060c29c121901cfb'
controller = 'f532354d8046a26812dd660058f5e6078820f51e'
expected_zip = 'fef38fffa7bc047148dd04c70a21a921ce45b47f50aa173ead08412f135b4099'
raw = (base / 'artifact.zip').read_bytes()
assert len(raw) == 4897582 and sha(raw) == expected_zip
source_files = []
with zipfile.ZipFile(base / 'artifact.zip') as archive:
    members = archive.infolist()
    names = [m.filename for m in members]
    assert len(names) == len(set(names))
    for member in members:
        path = PurePosixPath(member.filename)
        assert not path.is_absolute() and '..' not in path.parts
        assert str(path) == member.filename and not member.is_dir()
        assert not stat.S_ISLNK(member.external_attr >> 16)
    manifest_raw = archive.read('manifest.json')
    manifest = json.loads(manifest_raw)
    assert sha(manifest_raw) == '440657ef6008dfe00a6161183d2c36b5519a2aee900dd0fd9a51ae27e8fc823b'
    assert set(names) == set(manifest['files']) | {'manifest.json'}
    assert manifest['source_commit'] == controller and manifest['proof_parent'] == proof
    assert manifest['source_tree'] == manifest['proof_parent_tree'] == 'afa74f6f8aea2fe298b794b5fe1eef0d5b7ac8fa'
    assert manifest['build_status'] == 'failed' and manifest['audit_scan_outcome'] == 'failure'
    assert manifest['producer']['GITHUB_RUN_ID'] == '48414911369'
    assert manifest['producer']['GITHUB_RUN_ATTEMPT'] == '1'
    for name, row in manifest['files'].items():
        data = archive.read(name)
        assert len(data) == row['bytes'] and sha(data) == row['sha256']
        extracted = base / 'archive' / name
        assert extracted.is_file() and not extracted.is_symlink() and extracted.read_bytes() == data
        if name.startswith('source/'):
            path = name.removeprefix('source/')
            published = subprocess.check_output(['git', 'show', proof + ':' + path], cwd=repo)
            assert published == data
            source_files.append(path)
    assert not any(name.endswith('strict-results.json') for name in names)
    audit = json.loads(archive.read('control/owned-audit-scan-268b.json'))
    assert audit.get('status') != 'passed'

result = {
    'schema': '268b-independent-failed-hosted-byte-review-v1',
    'run_id': 48414911369,
    'attempt': 1,
    'artifact_id': 16340719180,
    'provider_url': 'https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/artifacts/16340719180',
    'proof_parent': proof,
    'controller': controller,
    'zip_bytes': len(raw),
    'zip_sha256': expected_zip,
    'manifest_sha256': sha(manifest_raw),
    'indexed_members_checked': len(manifest['files']),
    'published_source_files_checked': source_files,
    'failed_status_preserved': True,
    'strict_owned_phase_reached': False,
    'owned_proof_acceptance': False,
    'scope': 'Original hosted ZIP and every member authenticated against independently observed provider metadata; exact original source binding. Dependency progress only; no strict owned proof or declaration audit acceptance.'
}
out.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'published_source_files_checked'}, indent=2))
