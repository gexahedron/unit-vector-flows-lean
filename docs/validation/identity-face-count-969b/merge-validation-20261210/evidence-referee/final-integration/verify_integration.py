#!/usr/bin/env python3
"""Read-only integration parity review; no Lean, refs, index or remote writes."""
import collections
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = Path('/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1')
WORKTREE = Path('/private/tmp/jain-pr262-validation-20261210')
ACCEPTED = 'd986ec3fb394e3b036dbe4626cebcf8cc6808ec0'
INTEGRATED = '3b0e5f95785e2aa7c4a03d24bd41be0925bb35ce'
MAIN = '74df9e63a064544001f77276fa7ed9d31d4d10c4'
PEER = '0bf513b006e00c72e026164f905b8a97ab5434de'
DOCS = 'docs/validation/identity-face-count-969b/'
ROUND = Path('/private/tmp/jain-pr262-reviews/run48574458136-round03.zip')
BOOTSTRAP = Path('/private/tmp/jain-pr262-reviews/run48574458136-bootstrap.zip')
ROUND_SHA = '56e8d9f77ebe953970b700a667cf0b9bd1848168f78e67df7415fdc29129cf84'
BOOTSTRAP_SHA = '376a2f1315f9505634b9ea3593fad13c71e49ad755c08f987dab78996954c18a'


def sha(b):
    return hashlib.sha256(b).hexdigest()


def need(condition, message):
    if not condition:
        raise AssertionError(message)


def git(*args, cwd=REPO):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS='0')
    return subprocess.check_output(['git', '--no-optional-locks', '-c', 'core.fsmonitor=false', *args], cwd=cwd, env=env)


def tree(commit):
    rows = {}
    for row in git('ls-tree', '-r', '-z', commit).split(b'\0'):
        if not row:
            continue
        header, path = row.split(b'\t', 1)
        mode, kind, oid = header.decode().split()
        rows[path.decode()] = {'mode': mode, 'kind': kind, 'git_blob': oid}
    return rows


class Objects:
    def __init__(self):
        self.proc = subprocess.Popen(['git', '--no-optional-locks', '-c', 'core.fsmonitor=false', 'cat-file', '--batch'], cwd=REPO,
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.cache = {}

    def blob(self, oid):
        if oid not in self.cache:
            self.proc.stdin.write((oid + '\n').encode()); self.proc.stdin.flush()
            h = self.proc.stdout.readline().decode().split()
            need(len(h) == 3 and h[:2] == [oid, 'blob'], 'Missing/nonblob Git object: ' + oid)
            b = self.proc.stdout.read(int(h[2]))
            need(self.proc.stdout.read(1) == b'\n', 'Git batch framing')
            need(hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest() == oid, 'Git blob hash mismatch')
            self.cache[oid] = b
        return self.cache[oid]

    def close(self):
        self.proc.stdin.close(); self.proc.stdout.close()
        need(self.proc.wait(timeout=10) == 0, 'Git object reader failed')


def read_zip(path, digest):
    b = path.read_bytes(); need(sha(b) == digest, 'Archived provider ZIP digest differs: ' + str(path))
    z = zipfile.ZipFile(path)
    need(len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None, 'Invalid ZIP/CRC')
    return z


def main():
    need(git('rev-parse', 'HEAD', cwd=WORKTREE).decode().strip() == INTEGRATED, 'Integration HEAD changed')
    for ancestor in (ACCEPTED, MAIN, PEER):
        need(subprocess.run(['git', '--no-optional-locks', '-c', 'core.fsmonitor=false', 'merge-base', '--is-ancestor', ancestor, INTEGRATED],
                            cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.PIPE).returncode == 0, 'Missing ancestor ' + ancestor)
    rz, bz = read_zip(ROUND, ROUND_SHA), read_zip(BOOTSTRAP, BOOTSTRAP_SHA)
    control = json.loads(rz.read('control.json'))
    need(control['source_commit'] == ACCEPTED, 'Successful archived control source differs')
    baseline = json.loads(bz.read('bootstrap/baseline-import-closure.json'))
    owners = control['proof']['expected']['roots'] + control['proof']['expected']['audits']
    need(len(owners) == len(set(owners)) == 13, 'Owned inventory changed')
    manifest = control['proof']['contribution']
    configs = control['configuration_sha256']
    need(len(configs) == 6, 'Configuration inventory changed')
    spec = importlib.util.spec_from_file_location('preserved_original_source_parser', HERE.parent / 'verify_compact_success.py')
    parser = importlib.util.module_from_spec(spec); spec.loader.exec_module(parser)
    trees = {c: tree(c) for c in (ACCEPTED, INTEGRATED, MAIN, PEER)}
    objects = Objects()
    owned_rows, config_rows, closures = {}, {}, {}

    def source(commit, path):
        r = trees[commit][path]
        need(r['kind'] == 'blob' and r['mode'] in ('100644', '100755'), 'Not a regular source: ' + path)
        return objects.blob(r['git_blob'])

    try:
        for module in owners:
            path = module.replace('.', '/') + '.lean'
            a, i = source(ACCEPTED, path), source(INTEGRATED, path)
            rec = control['modules'][module]
            need(a == i == rz.read('source-snapshots/' + path), 'Owned accepted/source snapshot bytes changed: ' + path)
            need(sha(i) == rec['sha256'] and trees[INTEGRATED][path]['git_blob'] == rec['git_blob'], 'Owned archived hashes differ')
            need(parser.imports(i.decode()) == rec['imports'], 'Owned import list differs')
            owned_rows[module] = dict(trees[INTEGRATED][path], sha256=sha(i), bytes=len(i), imports=rec['imports'])
        for path, digest in configs.items():
            a, i, m = [source(c, path) for c in (ACCEPTED, INTEGRATED, MAIN)]
            need(a == i == m == rz.read('source-snapshots/' + path) and sha(i) == digest, 'Pinned configuration changed: ' + path)
            config_rows[path] = dict(trees[INTEGRATED][path], sha256=digest, bytes=len(i))
        a, i = source(ACCEPTED, manifest), source(INTEGRATED, manifest)
        need(a == i == rz.read('source-snapshots/' + manifest), 'Contribution manifest bytes changed')
        need(json.loads(i) == control['proof']['expected'] and trees[INTEGRATED][manifest]['git_blob'] == control['proof']['contribution_git_blob_sha'], 'Contribution semantics/blob changed')

        # Traverse actual accepted and integrated source graphs independently of the
        # parent's precheck. Only lexical import extraction reuses preserved code.
        for commit in (ACCEPTED, INTEGRATED):
            pending, records, fringe = list(owners), {}, set()
            while pending:
                module = pending.pop()
                if module in records:
                    continue
                path = module.replace('.', '/') + '.lean'
                b = source(commit, path); deps = parser.imports(b.decode())
                records[module] = {'git_blob': trees[commit][path]['git_blob'], 'sha256': sha(b), 'imports': deps}
                for dep in deps:
                    if dep.startswith('JainFirst.'):
                        if dep not in records:
                            pending.append(dep)
                    else:
                        fringe.add(dep)
            closures[commit] = {'sources': records, 'external_fringe': sorted(fringe)}
        need(closures[ACCEPTED] == closures[INTEGRATED], 'Integrated full actual import graph changed')
        actual = closures[INTEGRATED]
        need(set(actual['sources']) == set(baseline['sources']) and actual['external_fringe'] == baseline['external_fringe'], 'Authenticated closure inventory/fringe changed')
        nonowned = {m: r for m, r in actual['sources'].items() if m not in owners}
        need(len(actual['sources']) == 2984 and len(nonowned) == 2971 and len(actual['external_fringe']) == 1080, 'Closure cardinalities differ')
        for module, record in nonowned.items():
            need(record == baseline['sources'][module], 'Nonowned authenticated baseline record changed: ' + module)
            path = module.replace('.', '/') + '.lean'
            need(source(MAIN, path) == source(INTEGRATED, path), 'Main imported source differs: ' + module)

        # Every already-present current-main Git path must retain exact mode,
        # type and object, including evidence, sources, blueprints and paper.
        peer_changed = [p for p, r in trees[MAIN].items() if trees[INTEGRATED].get(p) != r]
        need(not peer_changed, 'Current-main peer paths changed: ' + repr(peer_changed))
        additions = sorted(set(trees[INTEGRATED]) - set(trees[MAIN]))
        owned_paths = {m.replace('.', '/') + '.lean' for m in owners}
        allowed = owned_paths | {manifest}
        need(all(p in allowed or p.startswith(DOCS) for p in additions), 'Out-of-scope additions')
        need(owned_paths | {manifest} <= set(additions), 'Contribution no longer consists of new uniquely scoped files')
        prefixes = ('blueprint/', 'paper/', '.github/', 'ci/cache-transport/', 'tools/lean/')
        protected = {}
        for prefix in prefixes:
            before = {p: r for p, r in trees[MAIN].items() if p.startswith(prefix)}
            after = {p: r for p, r in trees[INTEGRATED].items() if p.startswith(prefix)}
            need(before == after, 'Protected subtree changed: ' + prefix)
            protected[prefix] = {'files': len(before), 'exact_main_tree_records': True}
        need(trees[MAIN]['AGENTS.md'] == trees[INTEGRATED]['AGENTS.md'], 'AGENTS changed')
        # Pin package lock as a complete byte identity, retaining exact package
        # records rather than attempting an untrusted local package checkout.
        lock = json.loads(source(INTEGRATED, 'lake-manifest.json'))
        peer_delta = [p for p in sorted(set(trees[PEER]) | set(trees[INTEGRATED])) if trees[PEER].get(p) != trees[INTEGRATED].get(p)]
        report = {
            'verdict': 'ACCEPTED', 'scope': 'Exact final Git integration parity; compiler and original-contract acceptance retained from tested source',
            'tested_source': ACCEPTED, 'integration_head': INTEGRATED, 'preserved_current_main': MAIN, 'preserved_coauthor_tip': PEER,
            'all_three_are_ancestors': True, 'head_parents': git('show', '-s', '--format=%P', INTEGRATED).decode().split(),
            'actual_archived_round_sha256': ROUND_SHA, 'actual_bootstrap_sha256': BOOTSTRAP_SHA,
            'fresh_acceptance_run': {'id': 48574458136, 'attempt': 1, 'round': 3, 'roots': 13},
            'owned_sources': owned_rows, 'owned_source_bytes_equal_archived_success_and_accepted_commit': True,
            'contribution': {'path': manifest, 'git_blob': trees[INTEGRATED][manifest]['git_blob'], 'sha256': sha(i), 'bytes_equal_archived_success': True},
            'configuration': config_rows, 'all_configuration_bytes_equal_accepted_main_and_archived_success': True,
            'project_closure_count': 2984, 'nonowned_project_closure_count': 2971, 'external_fringe_count': 1080,
            'actual_accepted_and_integrated_closures_identical': True, 'nonowned_source_records': nonowned,
            'external_fringe': actual['external_fringe'], 'package_lock': lock,
            'all_current_main_tracked_paths_preserved': True, 'preserved_main_path_count': len(trees[MAIN]),
            'main_peer_changed_paths': peer_changed, 'protected_subtrees': protected,
            'main_to_integration_added_paths': additions, 'scoped_docs_count': sum(p.startswith(DOCS) for p in additions),
            'main_to_integration_lean_additions': sorted(owned_paths), 'live_helper_or_workflow_merge': False,
            'coauthor_tip_to_integration_changed_paths': peer_delta,
            'read_only': {'git_refs_or_index_or_canonical_files_written': False, 'Lean_Lake_or_build_invoked': False, 'network_or_large_artifact_download': False},
            'parser_reuse': {'path': str(HERE.parent / 'verify_compact_success.py'), 'sha256': sha((HERE.parent / 'verify_compact_success.py').read_bytes()), 'scope': 'Previously reviewed Lean import lexical extraction only'},
            'script_sha256': sha(Path(__file__).read_bytes()), 'parent_precheck_used_as_evidence': False,
            'remaining_integration_blockers': []}
    finally:
        objects.close(); rz.close(); bz.close()
    need(git('rev-parse', 'HEAD', cwd=WORKTREE).decode().strip() == INTEGRATED, 'Integration HEAD moved during review')
    out = HERE / 'final-integration-acceptance.json'
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({k: report[k] for k in ('verdict', 'integration_head', 'project_closure_count', 'nonowned_project_closure_count', 'external_fringe_count', 'preserved_main_path_count', 'scoped_docs_count', 'remaining_integration_blockers')}, sort_keys=True))
    print('report', out)


if __name__ == '__main__':
    main()
