#!/usr/bin/env python3
"""Reconstruct one reviewed tree in an isolated checkout; no remote writes."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import runpy
import subprocess
import sys
import tempfile
from unittest.mock import patch

sys.dont_write_bytecode = True
REPOSITORY = 'gexahedron/unit-vector-flows-lean'
BASE_MAIN = '7c2057cc997d5d980b880611486d237a7bc1e25b'
PROOF = '3ef4622c4de235583424cc1261a04d03568de9b0'
STAGING_COMMIT = '8824c302a9af3001adaf4e43bec40d13bf6bcc43'
STAGING_TREE = 'a50ef6e4fef83273b64d6ed2a2130fd7d75e8eff'
FINAL_TREE = '7d2beb74c2735c2a333f5f65b9ef1855c471f2b7'
FINAL_COMMIT = 'c00d279cb757eb3dbe72cbc5dcb9e54783a2893f'
BRANCH = 'codex/trine-regional-continuity-20261206-ecb52'
HELPER = '3e4754cbdc796cad54650523c4ddea15cf7d8990'
RUN = 47685872804
ARTIFACT = 16003870849
ZIP_BYTES = 16167126
ZIP_SHA = 'd3a47a542ef2fbb5f3cdf3e751e19397b201c0ea718b28b7fa270e3ff93a79c7'
SOURCE_MANIFEST_SHA = '2ffcd9a5adf81c0a78a355fc86670479bd5e61bad457b2ed8dd4aca409ca8146'
PATCH_SHA = '297befdc1dc4afc5c79cd3d37a06f5efa5aad16662c6fcd637343d36f976d86e'
SYNC_SHA = '5783c987e3e7406cdd213468fd2cb09655bc74b592b9f2f70bd5f34f77c07692'
PACKAGER_SHA = '11b59ccfb112d4db3ee5335a51f20aaa8173f05ea063671a05a0025be8ef3456'
BUILDER_SHA = 'fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3'
ACCEPTED_GENERATED = '2026-12-06T19:05:14.114084+00:00'
EVIDENCE = 'blueprint/evidence/native-trine-regional-continuity'
DURABLE = EVIDENCE + '/durable'
ABSOLUTE_REPORT = Path('/workspace/scratch/ecb52ac89d85/reviews/continuity-v6-final-artifact-acceptance.md')
REPORT_SHA = 'b63267e9cf38d912179c24596c7782b280ed49aaff42fd10222ca071f15ebb20'
PATCH_PATHS = {'blueprint/atomic/catalogue.json', 'blueprint/milestones.json',
               'blueprint/evidence/complete-source-audit.json'}
SYNC_PATHS = {'blueprint/coordination.md', EVIDENCE + '/reviews/continuity-v6-publication-main-sync.md'}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob_sha(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def unique(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, 'Duplicate JSON key')
        value[key] = item
    return value


def json_read(raw):
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda _: (_ for _ in ()).throw(ValueError('Nonfinite JSON')))


def git(repo, *args, data=None, env=None):
    return subprocess.check_output(['git', '-C', str(repo), *args], input=data, env=env)


def safe_file(root, relative):
    name = PurePosixPath(relative)
    require(not name.is_absolute() and '..' not in name.parts and '\\' not in relative
            and '\0' not in relative and '\n' not in relative and '\r' not in relative,
            'Unsafe path')
    path = root / relative
    require(not path.is_symlink() and path.resolve().is_relative_to(root.resolve()), 'Linked path escape')
    for parent in path.parents:
        if parent == root:
            break
        require(not parent.is_symlink(), 'Linked path component')
    return path


def pinned(path, digest):
    raw = path.read_bytes()
    require(sha(raw) == digest, 'Pinned input changed: ' + str(path))
    return raw


def build_at_accepted_timestamp(repo):
    builder = repo / 'blueprint/build.py'
    pinned(builder, BUILDER_SHA)
    source = builder.read_text()
    require(source.count('datetime.datetime.now(datetime.timezone.utc)') == 1,
            'Expected the one reviewed volatile builder timestamp')
    real_datetime = datetime.datetime
    fixed = real_datetime.fromisoformat(ACCEPTED_GENERATED)
    class FixedDatetime(real_datetime):
        @classmethod
        def now(cls, tz=None):
            require(tz is datetime.timezone.utc, 'Unexpected builder clock request')
            return fixed
    old_argv, old_cwd = sys.argv, Path.cwd()
    try:
        sys.argv = [str(builder)]
        os.chdir(repo)
        with patch.object(datetime, 'datetime', FixedDatetime):
            runpy.run_path(str(builder), run_name='__main__')
    finally:
        sys.argv = old_argv
        os.chdir(old_cwd)
    pinned(builder, BUILDER_SHA)


def reconstruct(repo, archive, inputs, temporary):
    repo, archive, inputs, temporary = (Path(p).resolve() for p in (repo, archive, inputs, temporary))
    require(git(repo, 'rev-parse', 'HEAD').decode().strip() == STAGING_COMMIT, 'Wrong staging commit')
    require(git(repo, 'rev-parse', 'HEAD^{tree}').decode().strip() == STAGING_TREE, 'Wrong staging tree')
    require(git(repo, 'status', '--porcelain', '--untracked-files=all') == b'', 'Checkout must be isolated and clean')
    require(archive.stat().st_size == ZIP_BYTES and hashlib.file_digest(archive.open('rb'), 'sha256').hexdigest() == ZIP_SHA,
            'Original accepted provider ZIP differs')
    manifest_raw = pinned(inputs / 'source-manifest.json', SOURCE_MANIFEST_SHA)
    manifest = json_read(manifest_raw)
    require(manifest['base_main'] == BASE_MAIN and manifest['parent_proof'] == PROOF
            and manifest['parents'] == [PROOF, BASE_MAIN] and manifest['expected_tree'] == FINAL_TREE
            and manifest['expected_delivery_commit'] == FINAL_COMMIT
            and manifest['target_branch'] == BRANCH and manifest['expected_old_head'] == PROOF,
            'Manifest publication identity differs')
    rows = {r['path']: r for r in manifest['files']}
    require(len(rows) == len(manifest['files']) == manifest['file_count'] == 213,
            'Wrong exact file allowlist')
    require(sum(r['bytes'] for r in rows.values()) == manifest['payload_bytes'] == 35303881,
            'Wrong payload size')
    for name, row in rows.items():
        safe_file(repo, name)
        require(row['mode'] == '100644' and row['status'] in ('A', 'M')
                and (name == 'README.md' or name.startswith(('blueprint/', 'JainFirst/Pairwise/'))),
                'Unexpected reviewed payload path or mode')
    def checked(relative):
        row = rows[relative]
        data = safe_file(repo, relative).read_bytes()
        require(len(data) == row['bytes'] and sha(data) == row['sha256'] and blob_sha(data) == row['blob'],
                'Accepted small input differs: ' + relative)
        return data
    packager = safe_file(repo, EVIDENCE + '/tools/pack_continuity_evidence_v6.py')
    require(sha(checked(str(packager.relative_to(repo)))) == PACKAGER_SHA, 'Wrong frozen packager')
    required = {
        'accepted': EVIDENCE + '/accepted-artifact-review.json',
        'provider': DURABLE + '/review/provider-metadata.json',
        'independent': EVIDENCE + '/independent-artifact-acceptance.json',
        'verifier': EVIDENCE + '/verify_candidate.py',
        'statement': EVIDENCE + '/reviews/coherent-bridges-and-producer-upstream-discharged.md',
        'report': EVIDENCE + '/reviews/final-artifact-acceptance.md',
    }
    raw_inputs = {k: checked(v) for k, v in required.items()}
    require(json_read(raw_inputs['independent'])['report_path'] == str(ABSOLUTE_REPORT)
            and sha(raw_inputs['report']) == REPORT_SHA, 'Original independent report binding differs')
    # Preserve the original attestation bytes and its exact logical report path.
    require(ABSOLUTE_REPORT.is_file() and not ABSOLUTE_REPORT.is_symlink()
            and sha(ABSOLUTE_REPORT.read_bytes()) == REPORT_SHA, 'Pinned logical report alias is absent or different')
    output = temporary / 'rebuilt-durable'
    require(not output.exists(), 'Refuse an existing reproduction output')
    command = [sys.executable, str(packager), '--helper-commit', HELPER, '--run-id', str(RUN),
               '--archive', str(archive), '--accepted', str(repo / required['accepted']),
               '--provider', str(repo / required['provider']), '--independent-review', str(repo / required['independent']),
               '--verifier', str(repo / required['verifier']), '--statement-review', str(repo / required['statement']),
               '--output', str(output)]
    subprocess.run(command, check=True, env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'})
    expected_durable = {p.removeprefix(DURABLE + '/'): r for p, r in rows.items() if p.startswith(DURABLE + '/')}
    generated = {str(p.relative_to(output)): p for p in output.rglob('*') if p.is_file()}
    require(set(generated) == set(expected_durable), 'Reproduced durable file inventory differs')
    for relative, path in generated.items():
        row, data = expected_durable[relative], path.read_bytes()
        require(not path.is_symlink() and len(data) == row['bytes'] and sha(data) == row['sha256']
                and blob_sha(data) == row['blob'], 'Durable reproduction differs: ' + relative)
        destination = safe_file(repo, DURABLE + '/' + relative)
        if destination.exists():
            require(destination.read_bytes() == data, 'Existing small durable file differs')
        else:
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
    patch_raw = pinned(inputs / 'metadata.patch', PATCH_SHA)
    require(len(patch_raw) == 53587, 'Wrong metadata patch size')
    stats = git(repo, 'apply', '--numstat', '-', data=patch_raw).decode().splitlines()
    require({s.split('\t', 2)[2] for s in stats} == PATCH_PATHS and len(stats) == 3,
            'Patch affects paths outside its exact scope')
    for path in PATCH_PATHS:
        require(safe_file(repo, path).read_bytes() == git(repo, 'show', BASE_MAIN + ':' + path),
                'Metadata patch preimage differs from pinned main')
    git(repo, 'apply', '--check', '--whitespace=nowarn', '-', data=patch_raw)
    git(repo, 'apply', '--whitespace=nowarn', '-', data=patch_raw)
    sync = json_read(pinned(inputs / 'publication-sync.json', SYNC_SHA))
    require(sync['latest_main'] == BASE_MAIN and sync['expected_tree'] == FINAL_TREE
            and len(sync['files']) == 2 and {r['path'] for r in sync['files']} == SYNC_PATHS,
            'Wrong exact latest-main synchronization')
    for item in sync['files']:
        row, data = rows[item['path']], item['content'].encode()
        require(item['mode'] == row['mode'] and len(data) == row['bytes'] == item['bytes']
                and sha(data) == row['sha256'] == item['sha256']
                and blob_sha(data) == row['blob'] == item['blob'], 'Synchronization bytes differ')
        path = safe_file(repo, item['path'])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    for path in PATCH_PATHS | SYNC_PATHS:
        checked(path)
    build_at_accepted_timestamp(repo)
    for path in rows:
        checked(path)
    changed = set(git(repo, 'diff', '--name-only', 'HEAD').decode().splitlines())
    untracked = set(git(repo, 'ls-files', '--others', '--exclude-standard').decode().splitlines())
    require(changed | untracked <= set(rows), 'Reproduction changed an unrelated path')
    git(repo, 'add', '--', *sorted(rows))
    tree = git(repo, 'write-tree').decode().strip()
    require(tree == FINAL_TREE, 'Complete reproduced Git tree differs; no delivery is allowed')
    require(git(repo, 'diff', '--name-only').strip() == b'', 'Unstaged reproduction drift')
    return {'status': 'exact-reviewed-tree-reconstructed', 'tree': tree, 'files': 213,
            'source_zip_sha256': ZIP_SHA, 'source_manifest_sha256': SOURCE_MANIFEST_SHA,
            'packager_sha256': PACKAGER_SHA, 'builder_sha256': BUILDER_SHA,
            'accepted_generated_timestamp': ACCEPTED_GENERATED, 'proof_execution': False,
            'remote_mutation': False}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--inputs', type=Path, required=True)
    parser.add_argument('--temporary', type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(reconstruct(args.repo, args.archive, args.inputs, args.temporary), indent=2))
