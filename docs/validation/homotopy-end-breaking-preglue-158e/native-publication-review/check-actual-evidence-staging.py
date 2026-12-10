#!/usr/bin/env python3
"""Reproduce H1 staging with authenticated failed-run bytes, without a ref update."""
import gzip
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tarfile

base = Path('/home/agent/homotopy-evidence-resume-158e49')
spec = importlib.util.spec_from_file_location('publisher', base / 'publish_reviewed_blueprint.py')
pub = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pub)
root = Path('/home/agent/homotopy-publisher-stage-diagnostic-158e49')
packet = Path('/home/agent/homotopy-failed-publication-48636132866-158e49/extracted/evidence')
assert pub.revision(root, 'HEAD') == pub.ACTIVATION_PARENT
patterns = gzip.decompress((base / 'native-checkout-patterns.txt.gz').read_bytes())
# The preceding redundant full checkout was killed before staging. Its exact
# owned index lock is stale; no process is using this isolated diagnostic clone.
lock = root / '.git/index.lock'
if lock.exists():
    lock.unlink()
pub.git(root, 'read-tree', pub.ACTIVATION_PARENT)
tracked = pub.git(root, 'ls-files', '-z')
pub.git(root, 'update-index', '--skip-worktree', '-z', '--stdin', data=tracked)
tracked_names = set(tracked.decode().split('\0')) - {''}
for name in pub.OUTPUTS - tracked_names:
    destination = root / name
    if destination.is_file():
        destination.unlink()
preimages = sorted(pub.OUTPUTS & tracked_names)
for name in preimages:
    destination = root / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(pub.git_bytes(root, pub.ACTIVATION_PARENT, name))
pub.git(root, 'update-index', '--no-skip-worktree', '-z', '--stdin',
        data=('\0'.join(preimages) + '\0').encode())
assert not pub.changed_paths(root)
request = pub.decode((packet / 'request.json').read_bytes())
assert (packet / 'request.json').read_bytes() == pub.git_bytes(root, pub.ACTIVATION_PARENT, pub.REQUEST)
outputs = {}
with tarfile.open(fileobj=io.BytesIO((packet / 'reviewed-output-packet.tar.gz').read_bytes()), mode='r:gz') as tar:
    for member in tar.getmembers():
        assert member.isfile() and member.name not in outputs and member.name in pub.OUTPUTS
        raw = tar.extractfile(member).read()
        assert pub.metadata(raw) == request['output_files'][member.name]
        outputs[member.name] = raw
assert set(outputs) == pub.OUTPUTS
prefix = pub.DOC + '/publication-48636132866-1/'
evidence = {prefix + path.name: path.read_bytes() for path in packet.iterdir()}
assert len(evidence) == 11
all_bytes = {**outputs, **evidence}
for name, raw in all_bytes.items():
    destination = root / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)
normal = pub.changed_paths(root)
expected = set(all_bytes)
assert normal == pub.OUTPUTS
delta = pub.publication_delta(root, prefix, expected)
assert set(delta['owned_untracked_paths']) == set(evidence)
assert set(delta['owned_paths_missing_from_ordinary_scan']) == set(evidence)
assert not delta['missing_paths'] and not delta['extra_paths']
ignore_output = pub.git(root, 'check-ignore', '-v', '--stdin',
                        data=('\n'.join(sorted(evidence)) + '\n').encode()).decode()
assert len(ignore_output.splitlines()) == 11
assert all(line.startswith('.gitignore:21:/docs/*\t') for line in ignore_output.splitlines())
extra_name = prefix + 'unexpected-diagnostic.txt'
(root / extra_name).write_text('This isolated test file must be rejected.\n')
negative = pub.publication_delta(root, prefix, expected)
assert negative['extra_paths'] == [extra_name]
(root / extra_name).unlink()
outside_name = pub.DOC + '/unrelated-ignored-staging-sentinel.txt'
(root / outside_name).write_text('This isolated ignored file must never be staged.\n')
for name, raw in evidence.items():
    pub.checked_file(root, name, pub.metadata(raw))
pub.git(root, 'add', '--', *sorted(pub.OUTPUTS))
pub.git(root, 'add', '--force', '--', *sorted(evidence))
staged = set(pub.git(root, 'diff', '--cached', '--name-only', '-z').decode().split('\0')) - {''}
assert staged == expected and outside_name not in staged
for name, raw in all_bytes.items():
    assert pub.git(root, 'show', ':' + name) == raw
tree = pub.git(root, 'write-tree').decode().strip()
for name, raw in all_bytes.items():
    assert pub.metadata(pub.git_bytes(root, tree, name)) == pub.metadata(raw)
assert pub.revision(root, 'HEAD') == pub.ACTIVATION_PARENT
(root / outside_name).unlink()
report = {
    'schema': 'homotopy-end-preglue-actual-evidence-staging-diagnostic-158e49/v1',
    'result': 'pass', 'head': pub.ACTIVATION_PARENT,
    'publisher_sha256': pub.sha((base / 'publish_reviewed_blueprint.py').read_bytes()),
    'git_version': pub.git(root, '--version').decode().strip(),
    'hydration_patterns_sha256': pub.sha(patterns),
    'diagnostic_checkout_scope': 'Exact H1 index with unrelated paths skipped and only twelve existing native-output preimages materialized; the twenty-five actual failed-run files are then copied. Physical .gitignore remains absent and its actual indexed rule remains active.',
    'physical_gitignore_present': (root / '.gitignore').exists(),
    'index_gitignore': pub.git(root, 'ls-files', '-v', '--', '.gitignore').decode().strip(),
    'failed_artifact_id': 16452310154,
    'failed_artifact_zip_sha256': '78c3def1a2619e0182518cbbff5313ce07ad74866f454c94a5326312fad85fab',
    'actual_native_output_files_verified': 14,
    'actual_failed_evidence_files_verified': 11,
    'original_guard_missing_paths': sorted(expected - normal),
    'original_guard_extra_paths': sorted(normal - expected),
    'fixed_delta': delta, 'ordinary_index_aware_ignore_matches': ignore_output.splitlines(),
    'unexpected_owned_ignored_file_rejected': True,
    'outside_ignored_file_not_staged': True,
    'staged_paths': sorted(staged), 'staged_file_bytes_verified': 25,
    'local_unreferenced_tree': tree, 'tree_file_metadata_verified': 25,
    'boundary': 'Authentic failed-run packet bytes and exact H1 Git ignore/index rules were used in a separate local sparse index. No provider identity was simulated. No blueprint or Lean build, commit, ref update or push ran. Only local index/blob/tree objects were created for this staging diagnostic.',
}
(base / 'actual-evidence-staging-diagnostic.json').write_bytes(pub.dump(report))
print(json.dumps({'result': 'pass', 'original_missing': len(expected - normal),
                  'fixed_union': len(delta['actual_paths']), 'staged_bytes_verified': 25,
                  'head_unchanged': pub.revision(root, 'HEAD'), 'tree': tree}))
