#!/usr/bin/env python3
"""Read-only source/import review for the applied checkpoint 19 candidate."""
import copy
import datetime
import hashlib
import importlib.util
import inspect
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile

sys.dont_write_bytecode = True
ROOT = Path('/home/agent/jain-830f')
REPO = ROOT / 'repo'
OUT = ROOT / 'review'
DOC = REPO / 'docs/validation/continuation-equation-continuity-20261209-830f'
HEAD = '36b150cad95f67da2dd14a0b91942531d300764c'
TREE = 'e8d9d6fad7d7f93fdf621eefffb1c1b78af8ad46'
MODULE = 'JainFirst.Unconditional.ContinuationEquationContinuity.EquationNativeContinuity'
MODULE_PATH = MODULE.replace('.', '/') + '.lean'
AFTER = '000fdf02beb95a7769c9e3e9fa4812d7c118a9210348949ad0070a151079647e'
CONTRACT = 'JainFirst/Unconditional/ContinuationEquationContinuity/CONTRACT.md'
CONTRACT_BEFORE = 'f55fce1a5109678929db4072ad8b34dac34b55bbac5fbea68ab08936cad956a4'
CONTRACT_AFTER = '9639972a75c6cb5876d4f45843e513b79a714c28454934faff0a3ef91e5ba021'
ENV = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_OPTIONAL_LOCKS='0')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def git(*args):
    return subprocess.check_output(['git', '--no-optional-locks', *args], cwd=REPO, env=ENV)


def record(path):
    data = path.read_bytes()
    return {'path': str(path), 'sha256': sha(data), 'size_bytes': len(data)}


def module_load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


assert git('rev-parse', 'HEAD').decode().strip() == HEAD
assert git('rev-parse', 'HEAD^{tree}').decode().strip() == TREE
index_path = Path(git('rev-parse', '--git-path', 'index').decode().strip())
if not index_path.is_absolute():
    index_path = REPO / index_path
index_before = sha(index_path.read_bytes())
entries = {}
for row in git('ls-tree', '-r', '-z', HEAD).split(b'\0'):
    if row:
        meta, path = row.split(b'\t', 1)
        entries[path.decode()] = meta.decode().split()[2]

previous_path = DOC / 'checkpoint18-independent-source-import-delta-830f.json'
previous_data = previous_path.read_bytes()
assert blob(previous_data) == entries[str(previous_path.relative_to(REPO))]
assert sha(previous_data) == '640b14317b9b3d83fa20826ee1ea5b00afe045b4ea7098ead5fa16674aee4fb1'
previous = json.loads(previous_data)
archive = DOC / 'checkpoint13-rebuilt-source-graph.tar.gz'
assert blob(archive.read_bytes()) == entries[str(archive.relative_to(REPO))]
with tarfile.open(archive, 'r:gz') as tar:
    members = tar.getmembers()
    assert len(members) == 4 and all(x.isfile() and '/' not in x.name for x in members)
    source13 = tar.extractfile('checkpoint13-source-inventory-rebuilt-830f.json').read()
    graph13 = tar.extractfile('checkpoint13-import-graph-rebuilt-830f.json').read()
    raw13 = tar.extractfile('checkpoint13-raw-import-header-inventory-rebuilt-830f.json').read()
assert sha(source13) == '88a51eaecd0b792632c837030e9003bf80cc34e2e8ca2c3e83fddaaec893bede'
assert sha(graph13) == '348919696e9b8459f3f6d127bb5272f6a889bb789b501de69b776ea4bb027fc3'
baseline = json.loads(source13)
baseline_graph = json.loads(graph13)
chain = []
delta_files = [
    'checkpoint14-source-graph-supplement-830f.json',
    'checkpoint15-full-source-import-delta-830f.json',
    'checkpoint16-independent-source-import-delta-830f.json',
    'checkpoint17-independent-source-import-delta-830f.json',
    'checkpoint18-independent-source-import-delta-830f.json',
]
for filename in delta_files:
    path = DOC / filename
    data = path.read_bytes()
    assert blob(data) == entries[str(path.relative_to(REPO))]
    delta = json.loads(data)
    for module, change in delta['source_delta'].items():
        assert baseline[module] == change['before_sha256']
        baseline[module] = change['after_sha256']
    for module, change in delta['import_graph_delta'].items():
        assert baseline_graph[module] == change['before']
        baseline_graph[module] = change['after']
    assert sha(canonical(baseline)) == delta['current_source_inventory_sha256']
    assert sha(canonical(baseline_graph)) == delta['current_import_graph_sha256']
    chain.append({**record(path), 'parent_git_blob': entries[str(path.relative_to(REPO))],
                  'result_source_fingerprint': sha(canonical(baseline)),
                  'result_graph_fingerprint': sha(canonical(baseline_graph))})
baseline_inventory_path = OUT / 'checkpoint18-source-inventory-830f.json'
baseline_graph_path = OUT / 'checkpoint18-import-graph-830f.json'
assert canonical(baseline) == baseline_inventory_path.read_bytes()
assert canonical(baseline_graph) == baseline_graph_path.read_bytes()
assert sha(canonical(baseline)) == 'ed46cc793f3ebcb368255f0042a8cc2a4fae6b0ddb244510dba3b0332a76c418'

parser_path = REPO / previous['parser']['path']
assert sha(parser_path.read_bytes()) == previous['parser']['sha256']
assert blob(parser_path.read_bytes()) == entries[str(parser_path.relative_to(REPO))]
parser = module_load('checkpoint19_project_parser_830f', parser_path)
assert sha(inspect.getsource(parser.project_imports).encode()) == previous['parser']['project_imports_source_sha256']
assert sha(inspect.getsource(parser.project_closure).encode()) == previous['parser']['project_closure_source_sha256']
contribution = REPO / 'ci/lean/contributions/continuation-equation-continuity-20261209-830f.json'
roots, current = parser.project_closure(REPO, contribution)
assert len(roots) == 57 and len(current) == 3144 and set(current) == set(baseline)
source_delta = {m: {'before_sha256': baseline[m], 'after_sha256': current[m]}
                for m in current if current[m] != baseline[m]}
assert set(source_delta) == {MODULE}
assert current[MODULE] == AFTER
old_native = git('show', HEAD + ':' + MODULE_PATH)
assert sha(old_native) == baseline[MODULE]
raw_current, raw_parent, options_current, options_parent = {}, {}, {}, {}
for module in sorted(current):
    path = module.replace('.', '/') + '.lean'
    data = (REPO / path).read_bytes()
    old = old_native if module == MODULE else data
    assert sha(data) == current[module]
    assert sha(old) == baseline[module] and blob(old) == entries[path]
    raw_current[module] = parser.project_imports(data.decode())
    raw_parent[module] = parser.project_imports(old.decode())
    if module in roots:
        options_current[module] = re.findall(r'^\s*(set_option\s+.+)$', data.decode(), re.M)
        options_parent[module] = re.findall(r'^\s*(set_option\s+.+)$', old.decode(), re.M)
current_graph = {m: sorted(set(v)) for m, v in raw_current.items()}
assert raw_current == raw_parent
assert current_graph == baseline_graph
assert canonical(raw_parent) == (OUT / 'checkpoint18-raw-import-header-inventory-830f.json').read_bytes()
assert options_current == options_parent
assert sha(canonical(options_current)) == 'd7d17e552bd9ed386526b3ae7e37d32e711a65754d135fdc7f30943a22e3f240'
visited, visiting = set(), set()


def visit(module):
    assert module in current_graph
    if module in visited:
        return
    assert module not in visiting
    visiting.add(module)
    for imported in current_graph[module]:
        visit(imported)
    visiting.remove(module)
    visited.add(module)


for module in roots:
    visit(module)
assert visited == set(current)

protected = {}
for path, prior in previous['protected_bindings'].items():
    data = (REPO / path).read_bytes()
    old = git('show', HEAD + ':' + path) if path == CONTRACT else data
    assert blob(old) == entries[path]
    assert sha(old) == prior['sha256']
    row = {'parent_git_blob': entries[path], 'sha256': sha(data), 'size_bytes': len(data),
           'unchanged_from_parent': data == old}
    if path == CONTRACT:
        assert sha(old) == CONTRACT_BEFORE and sha(data) == CONTRACT_AFTER and old != data
        row.update({'before_sha256': sha(old), 'current_git_blob': blob(data),
                    'intentional_reviewed_documentation_revision': True})
    else:
        assert row['unchanged_from_parent']
    protected[path] = row
assert len(protected) == 17
verifier = module_load('checkpoint19_scope_parser_830f', REPO / 'tools/lean/continuation_equation_continuity_verify_830f.py')
audit_path = 'JainFirst/Unconditional/ContinuationEquationContinuity/Audit.lean'
expected = verifier.parse_scopes((REPO / audit_path).read_text(), roots)
assert len(expected) == 56 and sum(map(len, expected.values())) == 365
action_path = 'JainFirst/Unconditional/ContinuationEquationContinuity/original-action.json'
action = json.loads((REPO / action_path).read_bytes())
assert action['status'] == 'open'


def matching_actions(value):
    result = []
    if isinstance(value, dict):
        if value.get('id') == action['id']:
            result.append(value)
        for item in value.values():
            result.extend(matching_actions(item))
    elif isinstance(value, list):
        for item in value:
            result.extend(matching_actions(item))
    return result


assert matching_actions(json.loads((REPO / 'blueprint/milestones.json').read_bytes())) == [action]
changes = git('diff', '--name-only', HEAD, '--', '*.lean').decode().splitlines()
assert changes == [MODULE_PATH]
assert not git('ls-files', '--others', '--exclude-standard', '--', '*.lean').strip()
assert sha(index_path.read_bytes()) == index_before
for module, digest in current.items():
    assert sha((REPO / (module.replace('.', '/') + '.lean')).read_bytes()) == digest
for path, row in protected.items():
    assert sha((REPO / path).read_bytes()) == row['sha256']

inventories = {}
for name, value in [('source-inventory', current), ('import-graph', current_graph),
                    ('raw-import-header-inventory', raw_current)]:
    path = OUT / f'checkpoint19-{name}-830f.json'
    path.write_bytes(canonical(value))
    inventories[path.name] = record(path)
review_inputs = {p.name: record(p) for p in sorted(OUT.glob('checkpoint19*.json'))
                if 'inventory' not in p.name and 'import-graph' not in p.name
                and 'independent-source-import-delta' not in p.name}
historical = json.loads((OUT / 'support-reference-inventory-48294769916.json').read_bytes())['intentional_contract_document_revisions'][CONTRACT]
history = [historical, {
    'before_commit': HEAD, 'before_sha256': CONTRACT_BEFORE, 'after_checkpoint_candidate': 19,
    'after_sha256': CONTRACT_AFTER,
    'qualification': 'Checkpoint 19 deliberately retains the already proved background and original-offset continuity as leading conjuncts of HasLocalGaugeNativeC1 and documents that retention. This is an intentional semantic strengthening, not an unchanged-statement claim.',
    'independent_review_sha256': 'ec88b4628ba74e959a2530b737fb98f752fa0ec5e900c165bd1cdbe1d5a4f205',
    'root_review_sha256': '384dfb6069b1ab36fd225ff45de79b3426347246baf6239397f1f64c933b047b',
}]
report = {
    'schema': 'independent-checkpoint-source-import-delta-830f/v4', 'reviewer': 'cache_scout',
    'date_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'baseline_commit': HEAD, 'baseline_tree': TREE,
    'baseline_source_inventory': record(baseline_inventory_path),
    'baseline_import_graph': record(baseline_graph_path),
    'complete_baseline_reconstruction': {
        'archive': {**record(archive), 'parent_git_blob': entries[str(archive.relative_to(REPO))]},
        'checkpoint13_source_member_sha256': sha(source13), 'checkpoint13_graph_member_sha256': sha(graph13),
        'checkpoint13_raw_member_sha256': sha(raw13), 'verified_committed_delta_chain': chain,
        'canonical_reconstruction_equals_local_baseline': True,
        'ordered_header_reconstruction': 'Reparsed from all exact parent source bytes, independently bound to parent Git blobs, and compared to the checkpoint 18 canonical raw-header fingerprint.'},
    'parser': copy.deepcopy(previous['parser']),
    'counts': {'project_nodes': 3144, 'owned_total': 57, 'implementation': 56, 'audit': 1,
               'nonowned': 3087, 'changed_source_nodes': 1, 'unchanged_source_nodes': 3143,
               'distinct_graph_edges': sum(map(len, current_graph.values())),
               'raw_import_occurrences': sum(map(len, raw_current.values()))},
    'source_delta': source_delta, 'import_graph_delta': {},
    'current_source_inventory_sha256': sha(canonical(current)),
    'current_import_graph_sha256': sha(canonical(current_graph)),
    'current_raw_import_inventory_sha256': sha(canonical(raw_current)),
    'immutable_parent_changed_source_bindings': [{'module': MODULE, 'path': MODULE_PATH,
        'parent_bytes_from': 'git show immutable checkpoint 18 head',
        'parent_git_blob': entries[MODULE_PATH], 'parent_sha256': sha(old_native),
        'current_git_blob': blob((REPO / MODULE_PATH).read_bytes()), 'current_sha256': AFTER,
        'imports_exactly_unchanged': True}],
    'full_local_inventories': inventories,
    'source_options': {'scope': 'all 57 implementation/audit modules',
        'canonical_mapping_sha256': sha(canonical(options_current)),
        'changed_module_options': {MODULE: options_current[MODULE]}},
    'protected_bindings': protected,
    'contract_binding': {'original_action_sha256': protected[action_path]['sha256'],
        'original_action_matches_parent_blueprint': True, 'action_status': 'open',
        'before_contract_sha256': CONTRACT_BEFORE, 'current_contract_sha256': CONTRACT_AFTER,
        'intentional_contract_document_revision': True, 'document_revision_history': history,
        'reviewed_semantic_scope': 'HasLocalGaugeNativeC1 is intentionally strengthened to retain background and original-offset continuity already provided to its constructor; no new explicit inputs or declarations are added. Mathematical review is separately hash-bound.'},
    'audit_static_scope': copy.deepcopy(previous['audit_static_scope']),
    'review_inputs': review_inputs,
    'checks': {'all_3144_source_files_rehashed': True, 'all_3144_parent_source_bytes_match_parent_git_tree': True,
        'all_3143_other_source_hashes_equal_parent': True, 'all_56_other_owned_sources_unchanged': True,
        'only_exact_reviewed_native_predicate_source_change': True, 'node_set_unchanged': True,
        'raw_and_normalized_import_graphs_unchanged': True, 'acyclic': True,
        'all_57_owned_options_unchanged': True,
        'all_16_other_protected_policy_config_audit_manifest_action_and_gate_bindings_unchanged': True,
        'only_reviewed_contract_document_revision_in_protected_bindings': True,
        'index_unchanged_during_review': True, 'no_untracked_lean_sources': True,
        'sources_and_protected_files_stable_after': True},
    'operations': 'Read-only Git metadata and source bytes; reused existing source-header parser; wrote only review reports/inventories. No Lean, build, fetch, index update, remote mutation, or proof-source edit.',
    'reconstruction': 'Reconstruct checkpoint18 from committed checkpoint13 inventory archive plus each committed 14-18 delta, then apply this sole EquationNativeContinuity source hash replacement. Ordered-header and normalized import graphs are unchanged. CONTRACT documentation is tracked separately with both intentional historical revisions.',
    'required_next_step': 'Publish the candidate and run the unchanged hosted incremental, fresh 57-root, exhaustive actual-origin and full-public-type gates. Checkpoint18 run48294769916 remains bound to its earlier predicate and f55fce1a contract.',
    'acceptance': 'Source/import/options binding only. This intentional predicate strengthening remains uncompiled; no fresh, axiom-audit, mathematical, or original-action acceptance is inferred.',
    'review_builder': record(Path(__file__)),
}
path = OUT / 'checkpoint19-independent-source-import-delta-830f.json'
path.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'report': record(path), 'inventories': inventories, 'source_delta': source_delta,
                  'contract_before': CONTRACT_BEFORE, 'contract_after': CONTRACT_AFTER,
                  'counts': report['counts'], 'checks': report['checks']}, sort_keys=True))
