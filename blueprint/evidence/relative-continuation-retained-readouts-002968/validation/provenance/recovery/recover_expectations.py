#!/usr/bin/env python3
"""Reconstruct independent, pinned expectation inputs after executor reset.

No producer control code is imported or executed. No Lean is invoked. The prior
artifact is an authenticated failed run; it supplies previously reviewed raw
parser evidence, never acceptance of the current roots.
"""
from pathlib import Path, PurePosixPath
from functools import lru_cache
from collections import Counter
import copy
import hashlib
import json
import subprocess

BASE = Path(__file__).resolve().parent
PRIOR = BASE/'prior-run-47899200904'
REPO = Path('/jain-session-00296802fa1d/repo')
PEER_PACKAGES = Path('/workspace/scratch/725bb83b14d7/unit-vector-flows-lean/.lake/packages')
CANON = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
SOURCE = 'e32d736400572813916f868c33f96934c3c654a7'
OLD_SOURCE = 'c9b8fdb0a48e5c48e7501fd3ae01e8916fbed664'
PROJECTION = '9b4f8b8bea2e4584cd744185fe1ffd6d54afae681101aaa15a3ee44f416ad790'
INVENTORY = '1d992e0aa61e767851dd9cdeb3d726d24532e57e84f7a9925f7d8f5594c69a8b'
CONFIG_NAMES = ('lakefile.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json')
PREFIX = 'JainFirst.Pairwise.'
MOVING = PREFIX+'NativeRelativeContinuationSectionMovingReadout'
ATTACHMENT = PREFIX+'NativeRelativeContinuationSectionCompactAttachment'
EDGE = 'JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm'
LIKE_EDGE = 'JainFirst.Floer.V4.PairExistence.CompactFiberDerivative'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode()

def load(path):
    return json.loads(path.read_bytes())

def write(name, value):
    p = BASE/name
    p.write_text(json.dumps(value, sort_keys=True, indent=2)+'\n')
    return {'bytes': p.stat().st_size, 'sha256': sha(p.read_bytes()), 'canonical_sha256': sha(canonical(value))}

def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])

def git_tree(repo, commit):
    result = {}
    for row in git(repo, 'ls-tree', '-rz', '--full-tree', commit).split(b'\0'):
        if not row:
            continue
        header, path = row.split(b'\t', 1)
        mode, kind, oid = header.split()
        if kind == b'blob':
            result[path.decode()] = {'oid': oid.decode(), 'mode': mode.decode()}
    return result

def blob_batch(repo, objects):
    """Return exact Git object bytes and verify each blob object identifier."""
    object_ids = list(dict.fromkeys(objects))
    raw = subprocess.check_output(['git', '-C', str(repo), 'cat-file', '--batch'],
                                  input=('\n'.join(object_ids)+'\n').encode())
    offset, result = 0, {}
    for oid in object_ids:
        line_end = raw.index(b'\n', offset)
        head = raw[offset:line_end].split()
        require(len(head) == 3 and head[0].decode() == oid and head[1] == b'blob', 'Git blob header')
        size = int(head[2])
        body_start = line_end+1
        body = raw[body_start:body_start+size]
        require(raw[body_start+size:body_start+size+1] == b'\n', 'Git blob terminator')
        require(hashlib.sha1(b'blob '+str(size).encode()+b'\0'+body).hexdigest() == oid, 'Git blob identifier')
        result[oid] = body
        offset = body_start+size+1
    require(offset == len(raw), 'No unparsed Git blob data')
    return result

def main():
    auth = load(BASE/'archive-authentication.json')
    require(auth['verified_manifest_files'] == 7290, 'Prior full archive authentication')
    spec = load(BASE/'spec.json')
    require(spec['source_commit'] == SOURCE, 'Current immutable source pin')
    old_nodes = load(PRIOR/'current-closure.json')
    old_exact = load(PRIOR/'exact-import-closure.json')
    inventory_raw = (PRIOR/'original-checkpoint/inventory.json').read_bytes()
    require(sha(inventory_raw) == INVENTORY, 'Original inventory pin')
    inventory = json.loads(inventory_raw)
    require(set(old_nodes) == set(old_exact['modules']), 'Prior parser/scheduler coverage')
    nodes = copy.deepcopy(old_nodes)
    exact = copy.deepcopy(old_exact)
    targets = set(spec['targets'])
    project = {m for m, n in nodes.items() if n['root'] == CANON}
    prerequisites = project-targets
    external = set(nodes)-project
    require(len(project) == 2231 and len(prerequisites) == 2226 and len(external) == 8290, 'Exact closure counts')
    require(EDGE in prerequisites and EDGE not in nodes[MOVING]['imports'], 'Existing new-edge target')

    root_tree = git_tree(REPO, SOURCE)
    root_paths = {m: str(PurePosixPath(nodes[m]['source']).relative_to(CANON)) for m in project}
    required_root_paths = set(root_paths.values()) | set(spec['configuration_files']) | {spec['contribution_manifest']['path']}
    root_blobs = blob_batch(REPO, [root_tree[p]['oid'] for p in sorted(required_root_paths)])
    root_source = {m: root_blobs[root_tree[p]['oid']] for m, p in root_paths.items()}
    for name, expected in spec['configuration_files'].items():
        require(sha(root_blobs[root_tree[name]['oid']]) == expected, 'Pinned root configuration: '+name)
    require(sha(root_blobs[root_tree[spec['contribution_manifest']['path']]['oid']]) == spec['contribution_manifest']['sha256'], 'Pinned contribution manifest')
    for m in project:
        current_hash = sha(root_source[m])
        if m not in targets:
            require(current_hash == old_exact['modules'][m]['source_sha256'], 'Inherited project source immutable: '+m)
        else:
            require(current_hash == spec['files'][root_paths[m]], 'Owned current source pin: '+m)
            old = (PRIOR/'proof-source'/root_paths[m]).read_bytes()
            require(sha(old) == old_exact['modules'][m]['source_sha256'], 'Prior owned raw source hash: '+m)
            if m == MOVING:
                require(old.count(b'Set.mem_setOf_eq') == 1, 'Unique deprecation change')
                old_import = b'import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative\n'
                new_import = old_import+b'import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm\n'
                require(old.count(old_import) == 1, 'Unique old import')
                predicted = old.replace(b'Set.mem_setOf_eq', b'Set.mem_ofPred_eq').replace(old_import, new_import)
                require(predicted == root_source[m], 'Exact Moving source delta')
            elif m == ATTACHMENT:
                require(old.count(b'coordinateWeakDerivative b z') == 2, 'Exactly two Attachment qualifications')
                predicted = old.replace(b'coordinateWeakDerivative b z', b'SpatialStripTube.coordinateWeakDerivative b z')
                require(predicted == root_source[m], 'Exact Attachment source delta')
            else:
                require(root_source[m] == old, 'Other owned source unchanged: '+m)
            dest = BASE/'current-proof-source'/root_paths[m]
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(root_source[m])
        exact['modules'][m]['source_sha256'] = current_hash

    nodes[MOVING]['imports'].append(EDGE)
    flags = [r[1:] for r in exact['modules'][MOVING]['imports'] if r[0] == LIKE_EDGE]
    require(flags == [[False, False, True]], 'Actual parser import-all flags')
    exact['modules'][MOVING]['imports'].append([EDGE, *flags[0]])

    before = load(PRIOR/'ci-bootstrap/source-config-before.json')
    after = load(PRIOR/'ci-bootstrap/source-config-after.json')
    require(before == after, 'Prior bootstrap source/config snapshot stable')
    lock = json.loads(root_blobs[root_tree['lake-manifest.json']['oid']])
    lock_entries = {p['name']: p for p in lock['packages']}
    external_roots = sorted({nodes[m]['root'] for m in external})
    require(len(external_roots) == 9, 'Exactly nine used external packages')
    package_config = {CANON: {}}
    package_evidence = {}
    package_source_counts = Counter()
    for canonical_root in external_roots:
        pkg = PurePosixPath(canonical_root).name
        entry = lock_entries[pkg]
        local = PEER_PACKAGES/pkg
        require(git(local, 'rev-parse', 'HEAD').decode().strip() == entry['rev'], 'Pinned peer package HEAD: '+pkg)
        tree = git_tree(local, entry['rev'])
        mods = sorted(m for m in external if nodes[m]['root'] == canonical_root)
        paths = {m: str(PurePosixPath(nodes[m]['source']).relative_to(canonical_root)) for m in mods}
        configs = [n for n in CONFIG_NAMES if n in tree]
        wanted = set(paths.values()) | set(configs)
        blobs = blob_batch(local, [tree[p]['oid'] for p in sorted(wanted)])
        package_config[canonical_root] = {}
        config_provenance = {}
        for name in CONFIG_NAMES:
            canonical_path = canonical_root+'/'+name
            if name not in tree:
                require(canonical_path not in before, 'Config absence matches snapshot: '+canonical_path)
                config_provenance[name] = {'present': False}
                continue
            require(tree[name]['mode'] == '100644', 'Regular package configuration')
            data = blobs[tree[name]['oid']]
            digest = sha(data)
            require(before.get(canonical_path) == digest, 'Snapshot equals immutable package config: '+canonical_path)
            package_config[canonical_root][canonical_path] = digest
            config_provenance[name] = {'present': True, 'git_blob': tree[name]['oid'], 'sha256': digest, 'bytes': len(data)}
            dest = BASE/'package-config-bytes'/pkg/name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        for m, path in paths.items():
            digest = sha(blobs[tree[path]['oid']])
            require(digest == old_exact['modules'][m]['source_sha256'], 'Actual immutable external source: '+m)
            require(before.get(nodes[m]['source']) == digest, 'External bootstrap source snapshot: '+m)
            package_source_counts[pkg] += 1
        package_evidence[canonical_root] = {
            'package': pkg, 'revision': entry['rev'], 'remote': entry['url'],
            'local_read_only_path': str(local), 'source_modules': len(mods),
            'configuration': config_provenance,
        }

    projection = {}
    for m in sorted(prerequisites):
        raw = (PRIOR/'receipts'/(m+'.json')).read_bytes()
        receipt = json.loads(raw)
        source_hash = exact['modules'][m]['source_sha256']
        meta = inventory['files']['build/receipts/'+m+'.json']
        require(len(raw) == meta['bytes'] and sha(raw) == meta['sha256'], 'Original raw receipt authentication: '+m)
        require(receipt['module'] == m, 'Receipt module identity')
        require(receipt['source_and_imports_before'][nodes[m]['source']] == source_hash, 'Receipt current source before: '+m)
        require(receipt['source_and_imports_after'][nodes[m]['source']] == source_hash, 'Receipt current source after: '+m)
        projection[m] = {'source_sha256': source_hash, 'receipt_sha256': sha(raw)}
    require(sha(canonical(projection)) == PROJECTION, 'Independent source/raw-receipt projection pin')

    policy = load(PRIOR/'transitive-source-replay-policy.json')
    seeds = set(policy['seeds'])
    require(targets <= seeds, 'Every owned root forced replay')
    require(MOVING in seeds and ATTACHMENT in seeds, 'Current changed files already source-policy seeds')
    @lru_cache(None)
    def affected(m):
        return m in nodes and (m in seeds or any(affected(d) for d in nodes[m]['imports']))
    required_replay = sorted(m for m in nodes if affected(m))
    inherited_replay = sorted(set(required_replay)-targets)
    require(len(inherited_replay) == 31 and len(required_replay) == 36, 'Replay closure counts')
    for m in inherited_replay:
        r = load(PRIOR/'receipts'/(m+'.json'))
        require('sourceReplay' in r, 'Raw inherited source certificate exists: '+m)

    # The actual parser result is retained; only the independently checked
    # explicit import-all source insertion is added. No parser is simulated.
    for m in nodes:
        require([r[0] for r in exact['modules'][m]['imports'] if r[0] in nodes] ==
                [d for d in nodes[m]['imports'] if d in nodes], 'Parser/scheduler sourced import agreement: '+m)
    outputs = {}
    values = {
        'expected-current-closure.json': nodes,
        'expected-exact-import-closure.json': exact,
        'current-source-hashes.json': {m: exact['modules'][m]['source_sha256'] for m in sorted(nodes)},
        'source-receipt-projection.json': projection,
        'package-configuration.json': package_config,
        'package-provenance.json': package_evidence,
        'inherited-replay-modules.json': inherited_replay,
        'all-replay-modules.json': required_replay,
    }
    for name, value in values.items():
        outputs[name] = write(name, value)
    report = {
        'schema': 'independent-frozen-expectation-recovery/v1',
        'status': 'Recovered expectation inputs only; no Lean invocation or final acceptance.',
        'source_commit': SOURCE, 'prior_source_commit': OLD_SOURCE,
        'current_helper': '5af24f0ef15dff5aa3255a6847c2ea3995538cfe',
        'prior_authenticated_artifact': auth['pins'],
        'current_spec_sha256': sha((BASE/'spec.json').read_bytes()),
        'project_modules': len(project), 'prerequisite_modules': len(prerequisites),
        'external_modules': len(external), 'external_packages': len(external_roots),
        'source_hash_method': 'SHA256 of immutable Git blob bytes at exact proof/package revisions; Git blob SHA1 checked.',
        'graph_method': 'Previously independently authenticated actual-parser graph, with only the exact byte-verified Moving import-all insertion.',
        'new_edge': {'source_module': MOVING, 'target_module': EDGE, 'target_already_prerequisite': True, 'actual_parser_flags': flags[0]},
        'source_receipt_projection_sha256': sha(canonical(projection)),
        'inherited_replay_modules': len(inherited_replay), 'all_replay_modules': len(required_replay),
        'package_source_counts': dict(package_source_counts),
        'outputs': outputs,
        'scope': 'Previous failed-run artifact supplies frozen raw inputs only. Current producer summaries are not used to derive expectations or certificates.',
    }
    write('expectation-recovery-report.json', report)
    print(json.dumps({k: report[k] for k in ['project_modules','prerequisite_modules','external_modules','external_packages','source_receipt_projection_sha256','inherited_replay_modules','all_replay_modules']}))

if __name__ == '__main__':
    main()
