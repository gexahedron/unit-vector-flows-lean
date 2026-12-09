#!/usr/bin/env python3
"""Read-only ba51 integration gate, using existing Git objects; never fetch/build.

Example: python3 verify-final-main.py --repo /path/to/checkout --ref MERGE_SHA \
  --premerge-tip PREMERGE_SHA
Add --check-worktree only if the checkout itself is at the supplied ref.
Git tree objects are accepted for checking a prepared snapshot before committing.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ACTION = 'ordinary-low-dimensional-compactification--limit-uniqueness'
OWNED = 'JainFirst/Unconditional/NativeLimitUniqueness/'
EVIDENCE = 'blueprint/evidence/native-limit-uniqueness-ba51/'
MANIFEST = 'ci/lean/contributions/native-limit-uniqueness-20261209-ba51.json'
PREPARED_SHA = '767e51243ebd5a6d496a31897d26462c5b86fea1ea6ddecbe7b4e78240053f7b'
INVENTORY_SHA = '6f186aa557e30e57b4ff59fdec5425ab9e3dd077fc85d8f72220c7f514d2733c'
NEEDS = ['collar-coverage--disc-native-convergence', 'collar-coverage--stage-slice-closeness', 'collar-coverage--trine-slice-closeness']

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', required=True, type=Path)
    ap.add_argument('--ref', default='HEAD')
    ap.add_argument('--premerge-tip', required=True)
    ap.add_argument('--prepared-manifest', type=Path, default=Path(__file__).with_name('final-preparation.json'))
    ap.add_argument('--check-worktree', action='store_true')
    args = ap.parse_args()
    # This Git flag makes missing local objects fail instead of starting a lazy fetch.
    command = ['git', '--no-lazy-fetch', '-C', str(args.repo)]
    def git(*words):
        return subprocess.check_output(command + list(words), stderr=subprocess.PIPE)
    def resolve(ref):
        oid = git('rev-parse', '--verify', '--end-of-options', ref).decode().strip()
        kind = git('cat-file', '-t', oid).decode().strip()
        require(kind in ('commit', 'tree'), 'Expected commit or tree ref: ' + ref)
        tree = git('rev-parse', '--verify', '--end-of-options', ref + '^{tree}').decode().strip()
        return {'supplied':ref, 'object':oid, 'type':kind, 'tree':tree}
    def tree_entries(oid):
        result = {}
        for item in git('ls-tree', '-r', '-z', oid).split(b'\0'):
            if item:
                meta, path = item.split(b'\t', 1)
                mode, kind, blob = meta.decode().split()
                name = path.decode()
                require(name not in result, 'Duplicate tree path: ' + name)
                result[name] = (mode, kind, blob)
        return result

    prepared_bytes = args.prepared_manifest.read_bytes()
    require(digest(prepared_bytes) == PREPARED_SHA, 'Prepared 115-file manifest changed')
    prepared = json.loads(prepared_bytes)
    expected = prepared['files']
    require(len(expected) == 115, 'Prepared file count is not 115')
    final = resolve(args.ref)
    premerge = resolve(args.premerge_tip)
    base = resolve(prepared['baseMain'])
    entries = tree_entries(final['tree'])
    before_entries = tree_entries(premerge['tree'])
    base_entries = tree_entries(base['tree'])
    batch = subprocess.Popen(command + ['cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    cache, contents = {}, {}
    json_paths = {'blueprint/milestones.json', 'blueprint/atomic/catalogue.json', MANIFEST,
                  EVIDENCE + 'compiled-source-sha256.json', EVIDENCE + 'original-action.json'}
    def blob(oid, keep=False):
        if oid in cache and (not keep or oid in contents):
            return cache[oid]
        batch.stdin.write((oid + '\n').encode()); batch.stdin.flush()
        header = batch.stdout.readline().decode().strip().split()
        require(len(header) == 3 and header[:2] == [oid, 'blob'], 'Blob unavailable locally (lazy fetch disabled): ' + oid)
        size = int(header[2]); left = size; hasher = hashlib.sha256(); pieces = []
        while left:
            chunk = batch.stdout.read(min(left, 1024 * 1024))
            require(bool(chunk), 'Unexpected EOF reading blob: ' + oid)
            hasher.update(chunk); left -= len(chunk)
            if keep: pieces.append(chunk)
        require(batch.stdout.read(1) == b'\n', 'Invalid cat-file record boundary')
        cache[oid] = (hasher.hexdigest(), size)
        if keep: contents[oid] = b''.join(pieces)
        return cache[oid]
    def check_file(path, expected_hash, expected_blob=None, expected_size=None):
        require(path in entries, 'Missing final file: ' + path)
        mode, kind, oid = entries[path]
        require(kind == 'blob' and mode in ('100644', '100755'), 'Not a regular Git file: ' + path)
        if expected_blob: require(oid == expected_blob, 'Prepared Git blob differs: ' + path)
        actual_hash, size = blob(oid, path in json_paths)
        require(actual_hash == expected_hash, 'Source/file SHA256 differs: ' + path)
        if expected_size is not None: require(size == expected_size, 'Prepared byte count differs: ' + path)
        if args.check_worktree:
            file = args.repo / path
            require(file.is_file() and not file.is_symlink() and file.resolve().is_relative_to(args.repo.resolve()), 'Invalid worktree file: ' + path)
            require(digest(file.read_bytes()) == expected_hash, 'Worktree bytes differ: ' + path)
    def read_json(path, mapping=entries):
        oid = mapping[path][2]; blob(oid, True)
        return json.loads(contents[oid])
    try:
        for path, spec in expected.items():
            check_file(path, spec['sha256'], spec['gitBlob'], spec['bytes'])
        check_file(EVIDENCE + 'compiled-source-sha256.json', INVENTORY_SHA)
        inventory = read_json(EVIDENCE + 'compiled-source-sha256.json')
        require(len(inventory) == 2519, 'Compiled input count is not 2519')
        for path, value in inventory.items():
            check_file(path, value)

        manifest = read_json(MANIFEST)
        require(manifest['action'] == ACTION and len(manifest['roots']) == 28 and len(manifest['audits']) == 1, 'Owned contribution scope changed')
        owned_paths = {name.replace('.', '/') + '.lean' for name in manifest['roots'] + manifest['audits']}
        require(len(owned_paths) == 29 and owned_paths <= expected.keys(), 'Owned root inventory changed')
        require(owned_paths == {p for p in entries if p.startswith(OWNED) and p.endswith('.lean')}, 'Extra or missing owned Lean source')
        milestones = read_json('blueprint/milestones.json')
        catalogue = read_json('blueprint/atomic/catalogue.json')
        original = read_json(EVIDENCE + 'original-action.json')
        old_nodes = read_json('blueprint/milestones.json', base_entries)['nodes']
        require(original == next(n for n in old_nodes if n['id'] == ACTION), 'Original-action evidence does not match the actual base')
        targets = [n for n in milestones['nodes'] if n['id'] == ACTION]
        require(len(targets) == 1, 'Missing or duplicate target node')
        target = targets[0]
        require(target['status'] == 'proved', 'Target status is not proved')
        mutable = {'status', 'files', 'evidence', 'needs'}
        require({k:v for k,v in target.items() if k not in mutable} == {k:v for k,v in original.items() if k not in mutable}, 'Original target statement/assumptions or other protected fields changed')
        require(target['needs'] == original['needs'] + NEEDS, 'Target prerequisites changed')
        require([n for n in catalogue['nodes'] if n['id'] == ACTION] == [target], 'Catalogue and milestone targets differ')

        peer_delta = sorted(p for p in base_entries.keys() | before_entries.keys() if base_entries.get(p) != before_entries.get(p))
        lost_delta = [p for p in peer_delta if entries.get(p) != before_entries.get(p)]
        require(not lost_delta, 'Premerge peer delta was overwritten: ' + ', '.join(lost_delta[:20]))
        lost_existing = [p for p,v in before_entries.items() if p not in expected and entries.get(p) != v]
        require(not lost_existing, 'Unowned premerge file was changed/removed: ' + ', '.join(lost_existing[:20]))
        counts = dict(Counter(n['status'] for n in milestones['nodes']))
        require(len(milestones['nodes']) == 791 and counts == {'proved':606, 'open':179, 'conditional':6}, 'Prepared blueprint counts changed')
        require(sum(len(n['needs']) for n in milestones['nodes']) == 2340, 'Prepared edge count changed')
        return {'status':'passed', 'checkedRef':final, 'premergeTip':premerge, 'base':base,
                'preparedManifestSha256':PREPARED_SHA, 'preparedFilesVerified':115,
                'compiledInputsVerified':2519, 'ownedSourcesUnchanged':29,
                'originalTargetStatementAndAssumptionsUnchanged':True,
                'peerDeltaPathsPreserved':peer_delta,
                'peerAddedPathsPreserved':sorted(set(before_entries) - set(base_entries)),
                'allUnownedPremergeFilesPreserved':True,
                'blueprint':{'nodes':791, 'edges':2340, 'statusCounts':counts},
                'worktreeBytesAlsoChecked':args.check_worktree,
                'scope':'Exact supplied Git snapshot; no assertion that a remote branch has not advanced.',
                'noFetchNoCompilerNoBlueprintRebuild':True}
    finally:
        batch.stdin.close()
        try: batch.wait(timeout=5)
        except subprocess.TimeoutExpired: batch.kill(); batch.wait()
        batch.stdout.close(); batch.stderr.close()

if __name__ == '__main__':
    try:
        print(json.dumps(main(), indent=2, ensure_ascii=False))
    except (ValueError, KeyError, StopIteration, OSError, subprocess.SubprocessError) as error:
        print(json.dumps({'status':'failed', 'error':str(error)}, indent=2), file=sys.stderr)
        sys.exit(1)
