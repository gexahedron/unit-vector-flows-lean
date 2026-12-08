#!/usr/bin/env python3
"""Finish the interrupted aaf baseline census without another builder run."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import stat

HERE = Path(__file__).parent
OLD = Path('/tmp/trine_blueprint_ed7334d_6e3577')
NEW = Path('/tmp/trine_blueprint_aaf01c4_6e3577')
META = NEW / 'snapshot-provenance'
TARGET = 'aaf01c43ca63b21e95af8a01821eac88ffa60331'
BASE = 'ed7334d047a4842a17edac0e66e03afd1fc0381c'
OUTPUTS = ('blueprint/index.html', 'blueprint/dependency_graph.svg',
           'blueprint/archived.html', 'blueprint/bundled.html')
SHA = lambda b: hashlib.sha256(b).hexdigest()
BLOB = lambda b: hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
load = lambda p: json.loads(p.read_bytes())

receipt = load(META / 'baseline-verification.json')
assert receipt['baseCommit'] == TARGET and receipt['previousBaselineCommit'] == BASE
assert receipt['exitCode'] == 0 and receipt['command'] == 'python3 blueprint/build.py'
assert SHA((META / 'baseline-build.log').read_bytes()) == receipt['buildLogSha256']
assert set(receipt['claimedActionStatuses'].values()) == {'open'}
for name, key in [('materialization.json', 'materializationManifestSha256'),
                  ('changed-source-manifest.json', 'changedSourceManifestSha256'),
                  ('published/manifest.json', 'publishedManifestSha256')]:
    assert SHA((META / name).read_bytes()) == receipt[key], name

tree = load(HERE / 'target-full-tree.json')
assert not tree['truncated'] and tree['sha'] == '4682ac003f9f52647aa1c1690f95f0c6da18bfa9'
spec = importlib.util.spec_from_file_location('tree_verifier',
    '/tmp/trine_blueprint_ed7334d_materialization_6e3577/prepare_delta.py')
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)
tree_count = verifier.full_tree(tree['tree'], tree['sha'])
assert tree_count == 525 and len(tree['tree']) == 13512
tree_files = {r['path']: r for r in tree['tree'] if r['type'] == 'blob'}

mat = load(META / 'materialization.json')
expected_files = set(mat['files']) | set(OUTPUTS)
actual = set()
for p in NEW.rglob('*'):
    assert not p.is_symlink(), str(p)
    if p.is_dir():
        continue
    assert stat.S_ISREG(p.stat().st_mode), str(p)
    name = p.relative_to(NEW).as_posix()
    if not name.startswith('snapshot-provenance/'):
        actual.add(name)
assert actual == expected_files, (sorted(actual - expected_files), sorted(expected_files - actual))
for name, row in mat['files'].items():
    data = (NEW / name).read_bytes()
    assert len(data) == row['bytes'] and SHA(data) == row['sha256'], name
    assert BLOB(data) == row['gitBlobSha'] == tree_files[name]['sha'], name
assert len(mat['files']) == 9696 and mat['totalInputBytes'] == 215448125

payload = load(HERE / 'authenticated-payload-manifest.json')
preflight = load(HERE / 'payload-preflight.json')
assert SHA((HERE / 'authenticated-payload-manifest.json').read_bytes()) == preflight['payloadManifestSha256']
assert SHA((HERE / 'authenticated-payload.json').read_bytes()) == preflight['payloadSha256']
assert len(payload) == 230
for name, row in payload.items():
    source = META / 'published' / name if name in OUTPUTS else NEW / name
    data = source.read_bytes()
    assert len(data) == row['bytes'] and SHA(data) == row['sha256'], name
    assert BLOB(data) == row['gitBlobSha'] == tree_files[name]['sha'], name

old_pub = load(OLD / 'snapshot-provenance/published/manifest.json')
new_pub = load(META / 'published/manifest.json')
output_sources = {}
for name in OUTPUTS:
    published = (META / 'published' / name).read_bytes()
    assert SHA(published) == new_pub['files'][name]['sha256']
    assert BLOB(published) == new_pub['files'][name]['gitBlobSha'] == tree_files[name]['sha']
    unchanged = old_pub['files'][name]['gitBlobSha'] == tree_files[name]['sha']
    if unchanged:
        assert (OLD / 'snapshot-provenance/published' / name).read_bytes() == published
        assert name not in payload
        source_kind = 'unchanged authenticated prior published bytes'
    else:
        assert name in payload
        source_kind = 'authenticated target delta overrides prior generated output'
    generated = (NEW / name).read_bytes()
    if name.endswith('/index.html'):
        pattern = rb'"generated": "[^"]+"'
        a, an = re.subn(pattern, b'"generated": "<timestamp>"', generated)
        b, bn = re.subn(pattern, b'"generated": "<timestamp>"', published)
        assert an == bn == 1 and a == b
    else:
        assert generated == published
    output_sources[name] = dict(source=source_kind, publishedSha256=SHA(published),
        gitBlobSha=BLOB(published), generatedSha256=SHA(generated),
        onlyGeneratedTimestampDiffers=generated != published)

old_nodes = {n['id']: n for n in load(OLD / 'blueprint/milestones.json')['nodes']}
nodes = {n['id']: n for n in load(NEW / 'blueprint/milestones.json')['nodes']}
catalogue = {n['id']: n for n in load(NEW / 'blueprint/atomic/catalogue.json')['nodes']}
old_catalogue = {n['id']: n for n in load(OLD / 'blueprint/atomic/catalogue.json')['nodes']}
assert nodes.keys() == old_nodes.keys()
assert catalogue.keys() == old_catalogue.keys() and nodes.keys() <= catalogue.keys()
assert all(catalogue[i] == old_catalogue[i] for i in catalogue.keys() - nodes.keys())
assert all(nodes[i] == catalogue[i] and nodes[i]['needs'] == old_nodes[i]['needs'] for i in nodes)
registry = load(Path('/tmp/trine_publication_mechanics_6e3577/actions.json'))['actions']
fields = ['id', 'title', 'statement', 'assumptions', 'needs']
for action, row in registry.items():
    assert nodes[action]['status'] == 'open'
    assert all(nodes[action].get(k) == row['originalContract'].get(k) for k in fields)
contract_changes = {i: {k: dict(before=old_nodes[i].get(k), after=nodes[i].get(k))
    for k in fields if old_nodes[i].get(k) != nodes[i].get(k)}
    for i in nodes if any(old_nodes[i].get(k) != nodes[i].get(k) for k in fields)}
assert contract_changes == preflight['peerContractChangesAlreadyOnPinnedMain']
status_changes = {i: dict(before=old_nodes[i]['status'], after=nodes[i]['status'])
    for i in nodes if old_nodes[i]['status'] != nodes[i]['status']}
assert status_changes == preflight['peerStatusChangesAlreadyOnPinnedMain'] == receipt['statusDeltaAlreadyOnPinnedMain']
for name in ('blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
             'blueprint/evidence/complete-source-audit.json'):
    assert (NEW / name).read_bytes() == (META / 'published' / name).read_bytes(), name
audit = load(NEW / 'blueprint/evidence/complete-source-audit.json')
assert len(audit['sourceSha256']) == 2555
for name, digest in audit['sourceSha256'].items():
    assert SHA((NEW / name).read_bytes()) == digest, name
for name, digest in receipt['frozenLayoutAndArchiveBytePreservation'].items():
    assert SHA((NEW / name).read_bytes()) == digest
    assert (NEW / name).read_bytes() == (OLD / name).read_bytes()

guards = load(HERE / 'older-baseline-guards-before.json')
guards[str(OLD)] = load(META / 'protected-artifacts-before.json')['files']
protected_counts = {}
for directory, files in guards.items():
    root = Path(directory)
    assert not any(p.is_symlink() for p in root.rglob('*'))
    assert {p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file()} == set(files)
    for name, digest in files.items():
        assert SHA((root / name).read_bytes()) == digest, str(root / name)
    protected_counts[directory] = len(files)

controls = {
    '/tmp/trine_binary_materializer_6e3577/refresh_baseline.py': 'e082cc6212edf0d8b1b0f4acaa4fa9daea8d8733fb358a56624ee43c6ab83fe9',
    '/tmp/trine_published_seed_materializer_6e3577/refresh_baseline.py': '3caee1095c22cac2a5d179f89964a19bfa9af2b85ed9296481442cdb6cb3538d',
    '/tmp/trine_published_seed_materializer_6e3577/published_outputs.py': 'cc5fb676e1066ce0bd185215237f934b8a0b1bf3e888011b006b86a881e2f41b',
    '/tmp/trine_published_seed_materializer_6e3577/payload_bytes.py': '07d9e3bf8e41a9cc82f20a1862882544a3c185286a6a77daf9c067de99957bd8',
    '/tmp/trine_publication_mechanics_6e3577/promote_one.py': '39adbd12de0693c4da47278081982d1ab866cbe8c899fe95b58a60f062f6a479',
    '/tmp/trine_publication_mechanics_6e3577/actions.json': 'c73d82eae9a0065f518c8c04ffa752a6e54c6bbf2af8356696ca48145a66091e',
    '/workspace/scratch/6e35771f3037/reviews/selection_review/publication-required-sources.json': 'a008fbdb350df84efd7a9af3ae4568f22355b42356e1e4a76c8841ad5adb8343',
}
for name, digest in controls.items():
    assert SHA(Path(name).read_bytes()) == digest, name

result = dict(schema='trine-completed-baseline-preservation/v1', decision='PASS',
    baseCommit=BASE, targetCommit=TARGET, baselineSnapshot=str(NEW),
    baselineReceiptSha256=SHA((META / 'baseline-verification.json').read_bytes()),
    existingNormalBuilderRunVerified=True, additionalBuilderRuns=0,
    exactNonProvenanceFileCount=len(actual), materializedInputFiles=len(mat['files']),
    materializedInputBytes=mat['totalInputBytes'], verifiedTargetTreeObjects=tree_count,
    targetEntries=len(tree['tree']), unexpectedFiles=[], symlinksOrSpecialFiles=[],
    authenticatedDeltaFiles=len(payload), exactDecodedDeltaBytes=sum(r['bytes'] for r in payload.values()),
    allTargetPayloadBytesAndGitBlobsVerified=True, generatedOutputSources=output_sources,
    exactPinnedMilestonesCatalogueAndSourceAuditPreserved=True,
    all791NodeIdentitiesAndDependencyEdgesPreserved=True,
    originalTrineContractsUnchanged=True, claimedActionStatuses=receipt['claimedActionStatuses'],
    peerStatusChangesAlreadyOnPinnedMain=status_changes,
    peerContractChangesAlreadyOnPinnedMain=contract_changes,
    allPriorSnapshotsUnchanged=protected_counts, originalControlsAndInventoryUnchanged=controls,
    sourceAuditFingerprintCount=len(audit['sourceSha256']),
    noAcceptanceOrStatusEditing=True, noGitHubWrites=True,
    scope='Fixed aaf baseline readiness only; no later-main assertion, compiler acceptance or publication.',
    treeAuthenticationSha256=SHA((HERE / 'tree-authentication.json').read_bytes()),
    payloadPreflightSha256=SHA((HERE / 'payload-preflight.json').read_bytes()))
out = META / 'completed-baseline-preservation.json'
assert not out.exists(), 'Do not overwrite a completed verification receipt'
out.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
print(json.dumps({k: v for k, v in result.items() if k not in (
    'generatedOutputSources', 'originalControlsAndInventoryUnchanged', 'peerContractChangesAlreadyOnPinnedMain')}, indent=2))
print('Preservation receipt SHA256', SHA(out.read_bytes()))
