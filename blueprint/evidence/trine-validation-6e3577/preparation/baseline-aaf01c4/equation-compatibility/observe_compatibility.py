#!/usr/bin/env python3
"""Inspect fixed local source evidence; never build, fetch or change a baseline."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).parent
PREP = HERE.parent
BASE = Path('/tmp/trine_blueprint_aaf01c4_6e3577')
SOURCE = Path('/tmp/trine-equation-publication-6e3577/source-snapshot')
WORK = Path('/workspace/scratch/6e35771f3037')
ACTION = 'ordinary-low-dimensional-compactification--trine-equation-passage'
PIN = 'e0c3591d69ed3b004d06b60526d035153b4f7655'
MAIN = 'aaf01c43ca63b21e95af8a01821eac88ffa60331'
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
read = lambda p: json.loads(p.read_bytes())

closure_path = Path('/tmp/trine-static-cache-closure-6e3577/equation-closure.json')
pin_map_path = closure_path.with_name('equation-pinned-git-sources.json')
registry_path = Path('/tmp/trine_publication_mechanics_6e3577/actions.json')
inventory_path = WORK/'reviews/selection_review/publication-required-sources.json'
guard_expected = {
    closure_path: '36135839c8dd584a14174de42248f5244d291add24e43082e1a4d7f59c56b965',
    registry_path: 'c73d82eae9a0065f518c8c04ffa752a6e54c6bbf2af8356696ca48145a66091e',
    inventory_path: 'a008fbdb350df84efd7a9af3ae4568f22355b42356e1e4a76c8841ad5adb8343',
}
for p, h in guard_expected.items():
    assert sha(p.read_bytes()) == h, str(p)
guarded = {p: sha(p.read_bytes()) for p in [
    closure_path, pin_map_path, registry_path, inventory_path,
    PREP/'target-full-tree.json', PREP/'tree-authentication.json',
    BASE/'snapshot-provenance/baseline-verification.json',
    BASE/'blueprint/milestones.json',
]}

closure = read(closure_path)
pin_map = read(pin_map_path)
tree = read(PREP/'target-full-tree.json')
tree_auth = read(PREP/'tree-authentication.json')
receipt = read(BASE/'snapshot-provenance/baseline-verification.json')
spec = read(registry_path)['actions'][ACTION]
assert closure['profile']['sourceCommit'] == pin_map['pin'] == spec['sourceCommit'] == PIN
assert pin_map['truncated'] is False and tree['truncated'] is False
assert receipt['baseCommit'] == tree_auth['targetCommit'] == MAIN
assert receipt['exitCode'] == 0
assert tree['sha'] == tree_auth['targetRootTreeSha'] == '4682ac003f9f52647aa1c1690f95f0c6da18bfa9'
assert len(tree['tree']) == tree_auth['targetEntries'] == 13512
target = {r['path']: r for r in tree['tree'] if r['type'] == 'blob'}
assert len(target) == sum(r['type'] == 'blob' for r in tree['tree'])

owned = set(closure['profile']['ownedModules'])
modules = closure['modules']
assert len(owned) == 4 and len(modules) == 1323
assert set(closure['imports']) == set(modules)
reached, pending = set(), list(closure['profile']['roots'])
while pending:
    module = pending.pop()
    if module in reached:
        continue
    assert module in modules, module
    reached.add(module)
    pending.extend(m for m in closure['imports'][module] if m.startswith('JainFirst'))
assert reached == set(modules)
external = sorted({m for imports in closure['imports'].values() for m in imports if not m.startswith('JainFirst')})
assert external == closure['profile']['directExternalBoundary'] and len(external) == 920

inherited, owned_rows = {}, {}
for module, row in modules.items():
    path = row['path']
    assert path == module.replace('.', '/') + '.lean'
    assert pin_map['files'][path]['gitBlobSha'] == row['gitBlobSha']
    if module in owned:
        assert path not in target and not (BASE/path).exists(), path
        data = (SOURCE/path).read_bytes()
        assert sha(data) == row['sha256'] == spec['filesSha256'][path], path
        assert blob(data) == row['gitBlobSha'], path
        owned_rows[path] = {'sha256': sha(data), 'gitBlobSha': blob(data), 'absentFromPinnedMain': True}
    else:
        data = (BASE/path).read_bytes()
        assert sha(data) == row['sha256'] and blob(data) == row['gitBlobSha'] == target[path]['sha'], path
        inherited[path] = row['sha256']
assert len(inherited) == 1319 == closure['profile']['inheritedProjectModules']
for path, h in spec['filesSha256'].items():
    assert path not in target and sha((SOURCE/path).read_bytes()) == h, path

config = {}
for path, row in closure['profile']['configurations'].items():
    data = (BASE/path).read_bytes()
    assert sha(data) == row['sha256'] and blob(data) == row['gitBlobSha'] == target[path]['sha'], path
    config[path] = dict(row, sameAsProofPin=True)

controls = {}
for path, copy_path, h in [
    ('tools/lean/ci.py', WORK/'reviews/publication_warm_6e3577/observed-main-ci.py', '8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be'),
    ('.github/workflows/lean-ci.yml', WORK/'reviews/publication_warm_6e3577/observed-main-lean-ci.yml', '1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45'),
]:
    data = copy_path.read_bytes()
    assert sha(data) == h and blob(data) == target[path]['sha'], path
    controls[path] = {'sha256': h, 'gitBlobSha': blob(data), 'verifiedLocalCopy': str(copy_path)}

node = next(n for n in read(BASE/'blueprint/milestones.json')['nodes'] if n['id'] == ACTION)
fields = ('id', 'title', 'statement', 'assumptions', 'needs')
assert all(node[k] == spec['originalContract'][k] for k in fields)
assert node['status'] == 'open'
consumer_path = 'JainFirst/Unconditional/NativeTrineEquationPassage/Consumer.lean'
check_path = 'JainFirst/Unconditional/NativeTrineEquationPassage/Check.lean'
assert (SOURCE/consumer_path).read_text().splitlines()[49].startswith('theorem retained_principalEquationPassage ')
assert (SOURCE/check_path).read_text().splitlines()[28].startswith('theorem original_action_expanded ')

outputs = {name: HERE/name for name in ('inherited-source-sha256.json', 'compatibility-observation.json')}
assert not any(p.exists() for p in outputs.values())
map_bytes = (json.dumps(inherited, indent=2, sort_keys=True) + '\n').encode()
report = {
    'schema': 'trine-fixed-main-equation-compatibility/v1',
    'state': 'READ_ONLY_OBSERVATION_NOT_ACCEPTANCE',
    'action': ACTION, 'sourceCommit': PIN, 'baselineCommit': MAIN,
    'baselineSnapshot': str(BASE),
    'basis': 'Static recursive project source closure with exact current-main source and Git-blob equality; supplemented by required fresh publication CI.',
    'actualRecursiveCompilerImportClosureClaimed': False,
    'sourceClosure': {'path': str(closure_path), 'sha256': sha(closure_path.read_bytes()),
        'totalProjectModules': 1323, 'inheritedProjectModules': 1319, 'ownedProjectModules': 4,
        'allProjectModulesReachableFromRoots': True, 'externalDirectBoundaryModules': 920,
        'externalPackageFilesRecursivelyInspected': False,
        'externalPackageIdentityBasis': 'The exact locked package manifest and compiler configuration are unchanged.'},
    'targetTree': {'root': tree['sha'], 'entries': len(tree['tree']),
        'treeAuthenticationSha256': sha((PREP/'tree-authentication.json').read_bytes()),
        'method': tree_auth['method']},
    'baselineReceiptSha256': sha((BASE/'snapshot-provenance/baseline-verification.json').read_bytes()),
    'inheritedSourceMap': {'path': 'inherited-source-sha256.json', 'sha256': sha(map_bytes), 'entries': len(inherited)},
    'allInheritedSourceSha256AndGitBlobsEqual': True,
    'ownedSourceOverlay': owned_rows,
    'allSixRegisteredPublicationFilesMatchFrozenRegistry': True,
    'allSixRegisteredPublicationFilesAbsentFromPinnedMain': True,
    'configuration': config, 'currentMainCI': controls,
    'oldValidationWrapperCopied': False,
    'publicationMustOmitOldValidationWrapper': True,
    'originalContractFieldsUnchanged': list(fields), 'actionStatus': node['status'],
    'originalContract': {k: node[k] for k in fields},
    'sourceChecks': [
        {'path': consumer_path, 'line': 50, 'declaration': 'JainFirst.Unconditional.NativeTrineEquationPassage.retained_principalEquationPassage',
         'materialHypotheses': 'Supplied family F and parameter aL; one positive threshold precedes fixed full chords, source sequence, arbitrary translations, finite exceptional set, WindowEnergySmall, and the supplied locally uniform limit. The conclusion concerns the literal same datum, translated sequence and limit; no new extraction or weight change.'},
        {'path': check_path, 'line': 29, 'declaration': 'JainFirst.Unconditional.NativeTrineEquationPassage.Check.original_action_expanded',
         'expandedConclusion': 'Original Floer equation, both boundary conditions, punctured closed-strip smoothness, and locally uniform convergence of every chart derivative for the same supplied limit.'},
    ],
    'originalCitationInventory': {'path': str(inventory_path), 'sha256': guard_expected[inventory_path], 'entries': 2313,
        'interpretation': 'Historical blueprint-citation inventory; not a recursive compiler-import closure.'},
    'publicationCIRequired': True,
    'remainingGates': ['Authenticated completed producer and full evidence review', 'Independent original-contract and artifact acceptance', 'Current-main freshness check before publication', 'Required fresh publication CI'],
    'leanExecuted': False, 'testsExecuted': False, 'baselineBuilderInvoked': False,
    'gitHubWrites': False, 'existingReceiptsModified': False,
}
for p, h in guarded.items():
    assert sha(p.read_bytes()) == h, str(p)
outputs['inherited-source-sha256.json'].write_bytes(map_bytes)
outputs['compatibility-observation.json'].write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({name: {'bytes': p.stat().st_size, 'sha256': sha(p.read_bytes())} for name, p in outputs.items()}, indent=2))
