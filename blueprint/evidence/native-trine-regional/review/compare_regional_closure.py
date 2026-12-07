#!/usr/bin/env python3
"""Read-only full source-closure comparison for an integrated regional proof tree."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import verify_regional_candidate as V

REPO = Path('/workspace/scratch/617874e288fc/unit-vector-flows-lean')
PACKAGES = Path('/workspace/scratch/9171561f449d/unit-vector-flows-lean/.lake/packages')
TOOLCHAIN = Path('/workspace/scratch/9171561f449d/lean-4.36.0-linux')

def command(root, *args):
    return subprocess.check_output(['git', '-C', str(root), *args])

def tree(root, commit):
    result = {}
    for row in command(root, 'ls-tree', '-rz', '--full-tree', commit).split(b'\0'):
        if not row:
            continue
        header, path = row.split(b'\t', 1)
        mode, kind, oid = header.split()
        if kind == b'blob':
            result[path.decode()] = oid.decode()
    return result

class GitBlobs:
    def __init__(self, repo):
        self.proc = subprocess.Popen(['git', '-C', str(repo), 'cat-file', '--batch'],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.cache = {}

    def read(self, oid):
        if oid in self.cache:
            return self.cache[oid]
        self.proc.stdin.write((oid + '\n').encode()); self.proc.stdin.flush()
        header = self.proc.stdout.readline().decode().strip().split()
        assert header[:2] == [oid, 'blob'], header
        body = self.proc.stdout.read(int(header[2])); assert self.proc.stdout.read(1) == b'\n'
        assert hashlib.sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest() == oid
        self.cache[oid] = body
        return body

    def close(self):
        self.proc.stdin.close(); assert self.proc.wait() == 0

def main(args):
    baseline = tree(REPO, V.PROOF); integrated = tree(REPO, args.integrated)
    blobs = GitBlobs(REPO)
    configurations = {}
    for path in V.CONFIGS:
        assert baseline[path] == integrated[path], 'changed compiler/package configuration: ' + path
        configurations[path] = V.sha(blobs.read(baseline[path]))
    manifest = json.loads(blobs.read(baseline['lake-manifest.json']))
    package_info = []; package_trees = {}
    for row in manifest['packages']:
        root = PACKAGES / row['name']; assert root.is_dir(), root
        package_trees[row['name']] = tree(root, row['rev'])
        package_info.append({'name': row['name'], 'revision': row['rev'], 'url': row['url'], 'source_root': str(root)})
    binary = TOOLCHAIN / 'bin/lean'
    assert hashlib.file_digest(binary.open('rb'), 'sha256').hexdigest() == V.COMPILER
    external_bodies = {}; builtin = set()
    def read_module(module, project_tree):
        relative = module.replace('.', '/') + '.lean'
        if relative in project_tree:
            return 'project', blobs.read(project_tree[relative])
        for package in package_info:
            package_tree = package_trees[package['name']]
            if relative in package_tree:
                key = (package['name'], relative)
                if key not in external_bodies:
                    body = (Path(package['source_root']) / relative).read_bytes()
                    oid = hashlib.sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest()
                    assert oid == package_tree[relative], 'external source differs from exact package pin: ' + module
                    external_bodies[key] = body
                return package['name'], external_bodies[key]
        assert (TOOLCHAIN / 'lib/lean' / relative).with_suffix('.olean').is_file(), 'unresolved module: ' + module
        builtin.add(module)
        return None, None
    targets = sorted(V.PREFIX + name for name in V.HASHES)
    def closure(project_tree):
        nodes = {}; pending = targets.copy()
        while pending:
            module = pending.pop()
            if module in nodes:
                continue
            origin, body = read_module(module, project_tree)
            if origin is None:
                continue
            imports = V.import_header(body)
            nodes[module] = {'origin': origin, 'source_sha256': V.sha(body), 'imports': imports}
            pending += imports
        return nodes
    before = closure(baseline); after = closure(integrated)
    assert before == after, 'reachable source graph changed'
    for name, value in V.HASHES.items():
        assert before[V.PREFIX + name]['source_sha256'] == value, 'owned source differs from referee snapshot'
    before_lean = {p: oid for p, oid in baseline.items() if p.endswith('.lean')}
    after_lean = {p: oid for p, oid in integrated.items() if p.endswith('.lean')}
    modified = [p for p in before_lean if p in after_lean and before_lean[p] != after_lean[p]]
    deleted = sorted(set(before_lean) - set(after_lean)); added = sorted(set(after_lean) - set(before_lean))
    assert not modified and not deleted, 'preexisting Lean sources changed outside closure'
    assert all(p.startswith('JainFirst/') for p in added), 'new source could shadow external packages'
    canonical = json.dumps(before, sort_keys=True, separators=(',', ':')).encode()
    result = {
      'schema': 'independent-regional-integration-source-closure/v1',
      'status': 'PASS source identity only; compiler acceptance remains separate',
      'proof_source_commit': V.PROOF, 'integration_commit': args.integrated,
      'integration_tree': command(REPO, 'rev-parse', args.integrated + '^{tree}').decode().strip(),
      'owned_sources': 12, 'source_closure_modules': len(before),
      'origins': dict(sorted(Counter(n['origin'] for n in before.values()).items())),
      'explicit_builtin_boundary': sorted(builtin),
      'project_and_external_closure_equal': True,
      'all_external_source_bytes_checked_against_exact_pinned_git_blobs': True,
      'root_config_sha256': configurations, 'compiler_binary_sha256': V.COMPILER,
      'full_source_graph_sha256': V.sha(canonical),
      'owned_source_sha256': {V.PREFIX + name: value for name, value in V.HASHES.items()},
      'added_unreachable_lean_sources': added,
      'modified_preexisting_lean_sources': modified, 'deleted_lean_sources': deleted,
      'packages': package_info,
      'verifier_sha256': V.sha(Path(__file__).read_bytes()),
      'parser_helper_sha256': V.sha(Path(V.__file__).read_bytes()),
      'boundary': 'Only source identity and dependency resolution are established here. No fresh proof compilation or inherited artifact acceptance is inferred. Implicit Init/core imports remain within the identical pinned compiler foundation. The hosted evidence archive must still validate its actual closure and receipts.'
    }
    blobs.close()
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({k: result[k] for k in ('integration_commit', 'integration_tree', 'source_closure_modules', 'origins',
                                           'project_and_external_closure_equal', 'full_source_graph_sha256')}, indent=2))
    print('Added upstream Lean sources outside this closure:', len(added))
    print('Report:', args.output)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('integrated')
    parser.add_argument('--output', type=Path, required=True)
    main(parser.parse_args())
