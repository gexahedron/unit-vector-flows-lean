"""Read-only compatibility of incoming main with the accepted proof closure."""
import argparse
import hashlib
import json
import pathlib
import subprocess

B = pathlib.Path('/tmp/jain-19401eb4c944')
R = pathlib.Path('/workspace/scratch/19401eb4c944/repo')
O = B / 'independent-review'


def git(*args):
    return subprocess.check_output(['git', *args], cwd=R)


def resolve(ref):
    return git('rev-parse', ref).decode().strip()


def tree(ref):
    out = {}
    for raw in git('ls-tree', '-rz', ref).split(b'\0'):
        if raw:
            meta, name = raw.split(b'\t', 1)
            mode, kind, oid = meta.decode().split()
            if kind == 'blob':
                out[name.decode()] = oid
    return out


def json_at(ref, path):
    return json.loads(git('show', ref + ':' + path))


def digest(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--proof', required=True)
p.add_argument('--previous-main', required=True)
p.add_argument('--incoming-main', required=True)
p.add_argument('--integrated-ref')
p.add_argument('--output', default='incoming-main-compatibility.json')
a = p.parse_args()
proof, previous, incoming = map(resolve, (a.proof, a.previous_main, a.incoming_main))
owned = json.loads((O / 'owned-root-review.json').read_text())
assert owned['status'] == 'passed-all-owned-roots' and owned['source_commit'] == proof
graph = json.loads((B / 'exact-final-source-closure.json').read_text())
project = {m: row for m, row in graph['nodes'].items() if row['root'] == str(R)}
assert len(project) == 2893
proof_tree, previous_tree, incoming_tree = tree(proof), tree(previous), tree(incoming)
changes = []
for line in git('diff', '--name-status', '--no-renames', previous, incoming).decode().splitlines():
    status, path = line.split('\t', 1)
    changes.append({'status': status, 'path': path})
lean_changes = [row for row in changes if row['path'].endswith('.lean')]
assert len(lean_changes) == 9 and all(row['status'] == 'A' for row in lean_changes)
new_modules = [row['path'][:-5].replace('/', '.') for row in lean_changes]
assert not set(new_modules) & set(graph['nodes'])
configs = ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'tools/lean/ci.py')
assert not {row['path'] for row in changes} & set(configs)
unchanged_inherited = {}
owned_sources = {}
for module, node in project.items():
    path = str(pathlib.Path(node['source']).relative_to(R))
    if module in owned['roots']:
        raw = git('show', proof + ':' + path)
        assert hashlib.sha256(raw).hexdigest() == owned['roots'][module]['source_sha256']
        assert not any(row['path'] == path for row in changes)
        owned_sources[module] = {'path': path, 'git_blob_at_proof': proof_tree[path],
                                 'source_sha256': owned['roots'][module]['source_sha256'],
                                 'incoming_main_does_not_change_this_path': True}
    else:
        assert proof_tree[path] == previous_tree[path] == incoming_tree[path], path
        unchanged_inherited[path] = proof_tree[path]
assert len(unchanged_inherited) == 2880 and len(owned_sources) == 13
for path in configs:
    assert proof_tree[path] == previous_tree[path] == incoming_tree[path], path

original_path = R / 'blueprint/evidence/actual-continuation-endpoint-caps-19401/original-action.json'
original = json.loads(original_path.read_text())
contracts = {}
for item in original['actions']:
    contracts[item['id']] = {k: item[k] for k in ('statement', 'needs')}
assert len(contracts) == 2
contract_observations = {}
refs = [('previous_main', previous), ('incoming_main', incoming), ('proof_publication', proof)]
if a.integrated_ref:
    refs.append(('integrated', resolve(a.integrated_ref)))
for label, ref in refs:
    catalogue = json_at(ref, 'blueprint/atomic/catalogue.json')['nodes']
    nodes = catalogue if isinstance(catalogue, dict) else {row['id']: row for row in catalogue}
    got = {action: {k: nodes[action][k] for k in ('statement', 'needs')} for action in contracts}
    assert got == contracts, ('original node statement/needs changed', label)
    contract_observations[label] = {'commit': ref, 'contracts': got}

integration = None
if a.integrated_ref:
    integrated = resolve(a.integrated_ref)
    integrated_tree = tree(integrated)
    for path in unchanged_inherited:
        assert integrated_tree[path] == proof_tree[path], ('integrated inherited source changed', path)
    for row in owned_sources.values():
        assert integrated_tree[row['path']] == row['git_blob_at_proof'], ('integrated owned source changed', row['path'])
    for path in configs:
        assert integrated_tree[path] == proof_tree[path]
    for spec in owned['manifests'].values():
        assert integrated_tree[spec['path']] == proof_tree[spec['path']]
    integration = {'commit': integrated, 'tree': resolve(integrated + '^{tree}'),
                   'all_project_source_blobs_and_configuration_and_manifests_identical_to_proof': True}

result = {
    'scope': 'Independent incoming-main source/import-closure and original-node contract compatibility. Additions outside the compiled closure do not alter its source/input bytes. An integrated tree is claimed only when explicitly supplied and compared.',
    'status': 'passed', 'proofSourceCommit': proof, 'proofSourceTree': resolve(proof + '^{tree}'),
    'previousMainCommit': previous, 'incomingMainCommit': incoming,
    'incomingMainTree': resolve(incoming + '^{tree}'),
    'addedLeanModulesOutsideCompiledClosure': new_modules,
    'existingLeanOrConfigurationOrDriverChanges': [],
    'unchangedInheritedProjectSourceCount': len(unchanged_inherited),
    'unchangedInheritedProjectSourceBlobs': unchanged_inherited,
    'ownedSources': owned_sources,
    'configurationAndDriverBlobs': {p: proof_tree[p] for p in configs},
    'originalActionSnapshotSha256': digest(original_path),
    'originalStatementsAndNeedsUnchanged': True,
    'contractObservations': contract_observations,
    'finalGraphSha256': digest(B / 'exact-final-source-closure.json'),
    'ownedReviewSha256': digest(O / 'owned-root-review.json'),
    'reviewerScriptSha256': digest(__file__),
    'integratedTreeComparison': integration,
}
(O / a.output).write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
print(json.dumps({k: v for k, v in result.items() if k not in ['unchangedInheritedProjectSourceBlobs', 'ownedSources', 'contractObservations']}, indent=2))
