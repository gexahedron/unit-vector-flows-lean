#!/usr/bin/env python3
"""Apply one hash-pinned, independently reviewed integration stage locally."""
import argparse
import datetime
import hashlib
import os
from pathlib import Path, PurePosixPath
import re
import runpy
import sys
from unittest.mock import patch

sys.dont_write_bytecode = True
RECONSTRUCTION_SHA = '52ac1b7fe7a30342e1486847c1cad1443a58cfbf77ca0b94589625bcf9a8f1d0'
if hashlib.sha256(Path(__file__).with_name('reconstruct_delivery.py').read_bytes()).hexdigest() != RECONSTRUCTION_SHA:
    raise RuntimeError('Pinned first-stage source differs before import')
import reconstruct_delivery as original

TRUSTED_DESCRIPTORS = {
    'latest-main-stage.json': 'd2d63c5c2901fef084bbdc0ebcb29b7cec6b0f94dfbe5279385ea3ff7cb92db5',
    'latest-main-stage3.json': '64931615415bd3cfcd863a41139332c7a0a00e43ab7d2c46d7df4c1b45fb68d5',
}
IDENTITY_FIELDS = ('path', 'mode', 'blob', 'bytes', 'sha256')


def require(ok, message):
    original.require(ok, message)


def safe_path(root, name):
    require(isinstance(name, str) and name and name == PurePosixPath(name).as_posix()
            and name not in ('.', '..')
            and (name in ('README.md', 'leftover_plan.md') or name.startswith(('JainFirst/', 'blueprint/'))),
            'Unexpected reviewed stage path')
    require(not any(c in name for c in ('\t', '\n', '\r', '\0', '\\')), 'Unsafe stage path')
    return original.safe_file(root, name)


def identity(row):
    return {key: row[key] for key in IDENTITY_FIELDS}


def check_row(repo, row, raw):
    safe_path(repo, row['path'])
    require(row['mode'] == '100644' and type(row['bytes']) is int and row['bytes'] >= 0
            and re.fullmatch('[0-9a-f]{40}', row['blob'])
            and re.fullmatch('[0-9a-f]{64}', row['sha256']), 'Invalid reviewed file identity')
    require(len(raw) == row['bytes'] and original.sha(raw) == row['sha256']
            and original.blob_sha(raw) == row['blob'], 'Reviewed file bytes differ: ' + row['path'])


def tree_entry(repo, revision, name):
    safe_path(repo, name)
    raw = original.git(repo, 'ls-tree', '-z', revision, '--', name)
    if not raw:
        return None
    require(raw.count(b'\0') == 1 and raw.endswith(b'\0'), 'Unexpected exact tree-path result')
    header, actual = raw[:-1].split(b'\t', 1)
    mode, kind, blob = header.decode('ascii').split()
    require(actual.decode('utf-8') == name and kind == 'blob' and mode == '100644',
            'Unexpected Git object type, mode or path')
    return mode, blob


def checked_git_blob(repo, revision, row):
    require(tree_entry(repo, revision, row['path']) == (row['mode'], row['blob']),
            'Pinned Git tree identity differs: ' + row['path'])
    raw = original.git(repo, 'cat-file', 'blob', row['blob'])
    check_row(repo, row, raw)
    return raw


def checked_preimage(repo, revision, row):
    raw = checked_git_blob(repo, revision, row)
    require(safe_path(repo, row['path']).read_bytes() == raw,
            'Reviewed patch or overlay preimage differs: ' + row['path'])


def build_at_timestamp(repo, timestamp, builder_sha):
    require(builder_sha == original.BUILDER_SHA, 'Only the reviewed unchanged builder may execute')
    builder = repo / 'blueprint/build.py'
    source = original.pinned(builder, builder_sha)
    require(source.count(b'datetime.datetime.now(datetime.timezone.utc)') == 1,
            'Expected the one reviewed volatile builder timestamp')
    real_datetime = datetime.datetime
    fixed = real_datetime.fromisoformat(timestamp)
    require(fixed.tzinfo is datetime.timezone.utc and fixed.isoformat() == timestamp,
            'Expected exact canonical UTC timestamp')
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
    original.pinned(builder, builder_sha)


def apply_stage(repo, inputs, descriptor_name):
    repo, inputs = Path(repo).resolve(), Path(inputs).resolve()
    require(descriptor_name in TRUSTED_DESCRIPTORS, 'Unreviewed stage descriptor')
    descriptor_raw = original.pinned(inputs / descriptor_name, TRUSTED_DESCRIPTORS[descriptor_name])
    d = original.json_read(descriptor_raw)
    require(d['schema'] == 'jain-reviewed-latest-main-delivery/v1'
            and d['repository'] == original.REPOSITORY
            and d['target_branch'] == original.BRANCH and d['expected_old_head'] == original.PROOF,
            'Wrong reviewed delivery identity')
    require(d['parents'] == [d['base_commit'], d['latest_main']], 'Wrong ordered merge parents')
    for key in ('base_commit', 'base_tree', 'latest_main', 'latest_main_tree', 'expected_commit', 'expected_tree'):
        require(re.fullmatch('[0-9a-f]{40}', d[key]), 'Invalid immutable Git identity')
    git = lambda *args, **kwargs: original.git(repo, *args, **kwargs)
    require(git('rev-parse', 'HEAD').decode().strip() == d['base_commit']
            and git('rev-parse', 'HEAD^{tree}').decode().strip() == d['base_tree'],
            'Wrong stage starting commit or tree')
    require(git('status', '--porcelain', '--untracked-files=all') == b'',
            'Stage requires an isolated clean checkout')
    require(git('rev-parse', d['latest_main'] + '^{tree}').decode().strip() == d['latest_main_tree'],
            'Wrong latest-main input tree')
    rows = {r['path']: r for r in d['changed_files']}
    require(len(rows) == len(d['changed_files']) == d['file_count'] and rows,
            'Duplicate or empty exact stage inventory')
    for row in rows.values():
        safe_path(repo, row['path'])
        require(row['mode'] == '100644', 'Unexpected postimage mode')
    additions, overlays, reviews = d['peer_additions'], d.get('peer_overlays', []), d['new_reviews']
    patch_spec = d['metadata_patch']
    categories = [set(r['path'] for r in additions), set(r['path'] for r in overlays),
                  set(r['path'] for r in reviews), set(patch_spec['paths']), set(d['generated_paths'])]
    require(all(len(s) == n for s, n in zip(categories, (len(additions), len(overlays), len(reviews),
                                                         len(patch_spec['paths']), len(d['generated_paths']))))
            and sum(map(len, categories)) == len(set().union(*categories))
            and set().union(*categories) == set(rows), 'Stage paths are duplicated or not exactly covered')
    require(categories[-1] == {'blueprint/index.html', 'blueprint/dependency_graph.svg'},
            'Unexpected generated file scope')
    for row in additions + overlays + reviews:
        require(identity(row) == identity(rows[row['path']]), 'Postimage and transport identity differ')
    for row in additions:
        require(tree_entry(repo, d['base_commit'], row['path']) is None
                and not safe_path(repo, row['path']).exists(), 'Peer addition already exists')
        raw = checked_git_blob(repo, d['latest_main'], row)
        path = safe_path(repo, row['path'])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        path.chmod(0o644)
    for row in overlays:
        require(row['preimage']['path'] == row['path'], 'Overlay preimage path differs')
        checked_preimage(repo, d['base_commit'], row['preimage'])
        raw = checked_git_blob(repo, d['latest_main'], row)
        safe_path(repo, row['path']).write_bytes(raw)
    require(PurePosixPath(patch_spec['file']).name == patch_spec['file'], 'Unsafe patch transport name')
    patch_raw = original.pinned(inputs / patch_spec['file'], patch_spec['sha256'])
    require(len(patch_raw) == patch_spec['bytes'], 'Wrong pinned patch size')
    preimages = {r['path']: r for r in patch_spec['preimages']}
    require(len(preimages) == len(patch_spec['preimages']) and set(preimages) == categories[3],
            'Patch preimage inventory differs')
    stats = git('apply', '--numstat', '-', data=patch_raw).decode().splitlines()
    require(len(stats) == len(categories[3]) and {s.split('\t', 2)[2] for s in stats} == categories[3],
            'Patch affects paths outside its exact scope')
    for row in preimages.values():
        checked_preimage(repo, d['base_commit'], row)
    git('apply', '--check', '--whitespace=nowarn', '-', data=patch_raw)
    git('apply', '--whitespace=nowarn', '-', data=patch_raw)
    for row in reviews:
        require(row['path'].startswith(original.EVIDENCE + '/reviews/') and row['path'].endswith('.md')
                and PurePosixPath(row['transport_file']).name == row['transport_file'],
                'Unexpected review transport scope')
        require(tree_entry(repo, d['base_commit'], row['path']) is None
                and not safe_path(repo, row['path']).exists(), 'Review addition already exists')
        raw = original.pinned(inputs / row['transport_file'], row['sha256'])
        check_row(repo, row, raw)
        destination = safe_path(repo, row['path'])
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        destination.chmod(0o644)
    build_at_timestamp(repo, d['generated_timestamp'], d['builder_sha256'])
    for row in rows.values():
        check_row(repo, row, safe_path(repo, row['path']).read_bytes())
    changed = set(git('diff', '--name-only', 'HEAD').decode().splitlines())
    untracked = set(git('ls-files', '--others', '--exclude-standard').decode().splitlines())
    require(changed | untracked == set(rows), 'Stage changed-file scope differs')
    git('add', '--', *sorted(rows))
    tree = git('write-tree').decode().strip()
    require(tree == d['expected_tree'], 'Complete stage tree differs; no delivery is allowed')
    require(git('diff', '--name-only').strip() == b'', 'Unstaged stage drift')
    raw_commit = d['raw_commit'].encode('utf-8')
    commit_sha = hashlib.sha1(b'commit ' + str(len(raw_commit)).encode() + b'\0' + raw_commit).hexdigest()
    require(raw_commit.startswith(('tree ' + tree + '\nparent ' + d['base_commit']
                                  + '\nparent ' + d['latest_main'] + '\nauthor ').encode())
            and commit_sha == d['expected_commit'], 'Pinned deterministic commit bytes differ')
    commit = git('hash-object', '-t', 'commit', '-w', '--stdin', data=raw_commit).decode().strip()
    require(commit == d['expected_commit'] and git('cat-file', 'commit', commit) == raw_commit,
            'Constructed stage commit differs')
    require(git('rev-parse', commit + '^{tree}').decode().strip() == tree,
            'Constructed stage commit tree differs')
    return {'status': 'exact-reviewed-integration-stage-reconstructed', 'descriptor': descriptor_name,
            'descriptor_sha256': TRUSTED_DESCRIPTORS[descriptor_name], 'base': d['base_commit'],
            'latest_main': d['latest_main'], 'tree': tree, 'commit': commit, 'parents': d['parents'],
            'files': len(rows), 'builder_sha256': d['builder_sha256'],
            'generated_timestamp': d['generated_timestamp'], 'proof_execution': False, 'remote_mutation': False}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--inputs', type=Path, required=True)
    parser.add_argument('--descriptor', choices=tuple(TRUSTED_DESCRIPTORS), required=True)
    args = parser.parse_args()
    print(__import__('json').dumps(apply_stage(args.repo, args.inputs, args.descriptor), indent=2))
