"""Seed unchanged generated outputs from authenticated prior published bytes."""
from pathlib import Path
import hashlib
import json
import re

OUTPUTS = ('blueprint/index.html', 'blueprint/dependency_graph.svg',
           'blueprint/archived.html', 'blueprint/bundled.html')

def _need(ok, message):
    if not ok:
        raise ValueError(message)

def _sha(data):
    return hashlib.sha256(data).hexdigest()

def _blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest()

def seed_unchanged_output(old_root, destination, name, prior_git_blob,
                          target_git_blob, prior_commit):
    """Write verified published bytes when Git says the output is unchanged.

    Return False for a changed output, allowing the existing copy/payload path
    to install its new authenticated bytes. An unchanged output never falls
    back to the prior regenerated file if its published evidence is missing.
    The caller supplies the prior/target blob identities from the already
    reconstructed and verified Git trees, and the prior immutable commit.
    """
    _need(name in OUTPUTS, 'Not a generated publication output: ' + name)
    for value in (prior_git_blob, target_git_blob, prior_commit):
        _need(isinstance(value, str) and re.fullmatch('[0-9a-f]{40}', value) is not None,
              'Missing or invalid pinned Git identity')
    if prior_git_blob != target_git_blob:
        return False
    meta = Path(old_root) / 'snapshot-provenance'
    receipt = json.loads((meta / 'baseline-verification.json').read_bytes())
    _need(receipt.get('baseCommit') == prior_commit and receipt.get('exitCode') == 0,
          'Prior published seed has no matching successful baseline receipt')
    expected_manifest = receipt.get('publishedManifestSha256')
    _need(isinstance(expected_manifest, str) and re.fullmatch('[0-9a-f]{64}', expected_manifest) is not None,
          'Prior published manifest hash is missing or invalid')
    manifest_bytes = (meta / 'published/manifest.json').read_bytes()
    _need(_sha(manifest_bytes) == expected_manifest, 'Prior published manifest hash mismatch')
    manifest = json.loads(manifest_bytes)
    _need(manifest.get('baseCommit') == prior_commit, 'Prior published manifest commit mismatch')
    row = manifest.get('files', {}).get(name)
    _need(isinstance(row, dict), 'Prior published output record is missing: ' + name)
    _need(row.get('gitBlobSha') == prior_git_blob == target_git_blob,
          'Prior published output does not match the unchanged target Git blob: ' + name)
    expected_sha = row.get('sha256')
    _need(isinstance(expected_sha, str) and re.fullmatch('[0-9a-f]{64}', expected_sha) is not None,
          'Prior published output SHA256 is missing or invalid: ' + name)
    published_path = meta / 'published' / name
    _need(not published_path.is_symlink() and published_path.resolve().is_relative_to(meta.resolve()),
          'Unsafe prior published output path: ' + name)
    data = published_path.read_bytes()
    _need(type(row.get('bytes')) is int and row['bytes'] == len(data),
          'Prior published output size mismatch: ' + name)
    _need(_sha(data) == expected_sha, 'Prior published output SHA256 mismatch: ' + name)
    _need(_blob(data) == prior_git_blob, 'Prior published output Git blob mismatch: ' + name)
    # Write only after every receipt, manifest, target and byte check succeeds.
    Path(destination).write_bytes(data)
    return True
