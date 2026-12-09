"""Check source-bound fresh receipts and every owned-origin axiom audit row.

Verify the provider ZIP hash and GitHub producer before invoking this script.
This verifies compiler/audit evidence; it does not replace mathematical review
of the original blueprint contract or authorize a merge.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ap = argparse.ArgumentParser()
ap.add_argument('artifact', type=Path)
ap.add_argument('--proof-sha', required=True)
ap.add_argument('--proof-tree', required=True)
ap.add_argument('--controller-sha', required=True)
ap.add_argument('--run', required=True)
ap.add_argument('--attempt', default='1')
args = ap.parse_args()
base = args.artifact
states = [p for p in [base, base / '.lean-ci'] if (p / 'verification-provenance/source.json').is_file()]
assert len(states) == 1, 'Expected exactly one source-bound artifact state root'
state = states[0]
provenance = state / 'verification-provenance'
sources = provenance / 'bound-sources'


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path):
    return json.loads(path.read_text())


def module_source(module):
    return sources.joinpath(*module.split('.')).with_suffix('.lean')


binding = read(provenance / 'source.json')
assert binding['schema'] == 'jain-bfe9-primary-contribution-verification-v1'
assert binding['proof_commit'] == args.proof_sha
assert binding['proof_tree'] == args.proof_tree
assert binding['controller_commit'] == args.controller_sha
assert binding['producer_run_id'] == args.run
assert binding['producer_attempt'] == args.attempt
assert binding['inputs_unchanged'] is True
assert binding['source_sha256_before'] == binding['source_sha256_after']
assert binding['action'] == 'continuation-maps--breaking-smooth-recovery'
for path in sources.rglob('*'):
    if path.is_file():
        assert sha(path) == binding['source_sha256_before'][path.relative_to(sources).as_posix()]
spec = read(sources / binding['contribution_path'])
assert spec['roots'] == binding['implementation_roots']
assert spec['audits'] == binding['audit_roots']
assert spec['action'] == binding['action']
assert spec['roots'] and spec['audits']
owners, audits = set(spec['roots']), set(spec['audits'])
expected_roots = owners | audits
assert owners == {
    'JainFirst.Unconditional.ContinuationSmoothRecovery.' + suffix
    for suffix in ('Weak', 'Interior', 'Boundary', 'Ends', 'Interfaces', 'Compact', 'Moving', 'Paper', 'Consumer')
} and audits == {'JainFirst.Unconditional.ContinuationSmoothRecovery.Audit'}, 'Unexpected primary contribution scope'
assert len(expected_roots) == len(spec['roots']) + len(spec['audits'])
assert sorted(expected_roots) == binding['owned_roots']

plan = read(state / 'plan.json')
assert plan['source_commit'] == args.proof_sha
assert set(plan['roots']) == expected_roots
assert plan['audits'] == spec['audits']
assert plan['action'] == spec['action']
assert plan['whole_project'] is False
assert set(plan['source_sha256']) == expected_roots
for module, value in plan['source_sha256'].items():
    assert sha(module_source(module)) == value

matching = []
for path in (state / 'runs').glob('*/strict-results.json'):
    result = read(path)
    summary = read(path.parent / 'summary.json')
    if summary['plan']['source_commit'] == args.proof_sha and {r['module'] for r in result['records']} == expected_roots:
        matching.append((path, result, summary))
assert len(matching) == 1, f'Expected one complete fresh contribution, got {len(matching)}'
result_path, result, summary = matching[0]
run = result_path.parent
latest = read(state / 'latest.json')
assert Path(latest['run']).name == run.name
assert latest['status'] == 'strict-roots-passed-review-required'
assert summary['status'] == 'strict-roots-passed-review-required'
assert summary['exit_code'] == 0
assert summary['plan'] == plan
inherited = read(run / 'strict-inherited.json')
assert inherited['inputs_stable'] is True
assert set(inherited['owned_roots']) == expected_roots
assert inherited['borrowed']
for path, borrowed in inherited['borrowed'].items():
    for owner in expected_roots:
        marker = '/' + Path(*owner.split('.')).as_posix() + '.'
        assert marker not in path, ('owned output in borrowed namespace', path)
        assert marker not in borrowed['source'], ('owned output borrowed from cache', borrowed['source'])
compiler = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
assert summary['identity']['compiler_sha256'] == compiler
packages = read(provenance / 'toolchain-and-packages.json')
assert packages['compiler_sha256'] == compiler
lock = read(sources / 'lake-manifest.json')
assert set(packages['packages']) == {p['name'] for p in lock['packages']}
for package in lock['packages']:
    assert packages['packages'][package['name']]['source_revision'] == package['rev']
    assert packages['packages'][package['name']]['url'] == package['url']
for path, value in summary['identity']['configuration'].items():
    assert sha(sources / path) == value
assert len(result['records']) == len(expected_roots)
assert result['audits'] == spec['audits']
facets = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
verified_outputs = {}
for record in result['records']:
    module = record['module']
    assert record['status'] == 'passed', module
    assert record['exit_code'] == 0 and record['inputs_stable'] is True, module
    assert record['compiler_sha256'] == compiler, module
    assert '-DwarningAsError=true' in record['compiler_command'], module
    assert '-j1' in record['compiler_command'], module
    stem = Path(*module.split('.')).as_posix()
    expected_outputs = {'strict/' + stem + facet for facet in facets}
    assert set(record['outputs_sha256']) == expected_outputs, module
    command = record['compiler_command']
    expected_output = str(Path(latest['run']) / 'strict' / (stem + '.olean'))
    assert command[command.index('-o') + 1] == expected_output, module
    assert command[command.index('-i') + 1] == expected_output.removesuffix('.olean') + '.ilean', module
    assert command[-1].endswith('/' + stem + '.lean'), module
    assert sha(module_source(module)) == record['source_sha256'] == plan['source_sha256'][module], module
    assert sha(run / 'logs' / (module + '.log')) == record['log_sha256'], module
    assert record['outputs_sha256'], module
    assert record['imports_sha256'], module
    direct_imports = set(re.findall(
        r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)',
        module_source(module).read_text(), re.M)) & expected_roots
    for dependency in direct_imports:
        dependency_stem = Path(*dependency.split('.')).as_posix()
        for facet in facets:
            relative = 'strict/' + dependency_stem + facet
            absolute = str(Path(latest['run']) / relative)
            assert relative in verified_outputs, (module, 'missing earlier fresh dependency', dependency)
            assert record['imports_sha256'].get(absolute) == verified_outputs[relative], (module, 'missing fresh import facet', absolute)
    for imported, value in record['imports_sha256'].items():
        for owner in expected_roots:
            owner_stem = Path(*owner.split('.')).as_posix()
            for facet in facets:
                tail = '/' + owner_stem + facet
                if imported.endswith(tail):
                    expected_import = str(Path(latest['run']) / 'strict' / (owner_stem + facet))
                    assert imported == expected_import, (module, 'cached owned import', imported)
                    assert value == verified_outputs.get('strict/' + owner_stem + facet), (module, imported)
    for path, digest in record['outputs_sha256'].items():
        relative = Path(path)
        assert not relative.is_absolute() and '..' not in relative.parts
        assert relative.parts[0] == 'strict'
        assert sha(run / relative) == digest, path
        verified_outputs[path] = digest

assert len(audits) == 1
audit_module = next(iter(audits))
audit_source = module_source(audit_module).read_text()
required = re.findall(r'\(`(JainFirst\.[A-Za-z_][A-Za-z_0-9.]*), "([a-z]+)"\)', audit_source)
assert required and len(required) == len({name for name, _ in required})
required_count = re.findall(r'unless checkedPublic\.size == (\d+) do', audit_source)
assert len(required_count) == 1
assert len(required) == int(required_count[0]) > 0
required = dict(required)
source_origins = re.findall(r'\(`(JainFirst\.Unconditional\.ContinuationSmoothRecovery\.[A-Za-z_][A-Za-z_0-9]*), #\[', audit_source)
assert set(source_origins) == owners and len(source_origins) == len(owners)
audit = (run / 'logs' / (audit_module + '.log')).read_text()


def rows(marker):
    return [json.loads(line.split(marker, 1)[1].strip()) for line in audit.splitlines() if marker in line]


declarations = rows('CONTINUATION_SMOOTH_RECOVERY_AXIOMS ')
origins = rows('CONTINUATION_SMOOTH_RECOVERY_ORIGIN ')
summaries = rows('CONTINUATION_SMOOTH_RECOVERY_SUMMARY ')
assert len(summaries) == 1
assert {row['module'] for row in origins} == owners
assert len(origins) == len(owners)
assert {row['name'] for row in declarations if row['required_public']} == set(required)
assert len({row['name'] for row in declarations}) == len(declarations)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for row in declarations:
    assert row['module'] in owners
    assert set(row['axioms']) <= allowed, row['name']
    if row['required_public']:
        assert not row['private'] and row['kind'] == required[row['name']]
        assert isinstance(row['required_type'], str) and row['required_type']
for origin in origins:
    declarations_here = [row for row in declarations if row['module'] == origin['module']]
    assert origin['declarations'] == len(declarations_here)
    assert origin['private'] == sum(row['private'] for row in declarations_here)
    assert origin['required_public'] == sum(row['required_public'] for row in declarations_here)
summary_row = summaries[0]
assert summary_row['origins'] == len(owners)
assert summary_row['required_public'] == len(required)
assert summary_row['declarations'] == len(declarations)
assert summary_row['private'] == sum(row['private'] for row in declarations)
assert set(summary_row['distinct_axioms']) == set().union(*(set(row['axioms']) for row in declarations))
assert set(summary_row['distinct_axioms']) <= allowed
report = {
    'schema': 'jain-bfe9-independent-primary-contribution-check-v1',
    'proof_commit': args.proof_sha, 'proof_tree': args.proof_tree,
    'controller_commit': args.controller_sha, 'producer_run': args.run,
    'producer_attempt': args.attempt, 'roots': sorted(expected_roots),
    'compiler_sha256': compiler, 'fresh_records_verified': len(result['records']),
    'origins_verified': len(origins), 'required_public_heads_verified': len(required),
    'all_origin_declarations_verified': len(declarations),
    'private_declarations_verified': summary_row['private'],
    'distinct_axioms': summary_row['distinct_axioms'],
    'source_binding_sha256': sha(provenance / 'source.json'),
    'strict_results_sha256': sha(result_path), 'audit_log_sha256': sha(run / 'logs' / (audit_module + '.log')),
    'status': 'source-bound-fresh-compiler-and-exhaustive-axiom-evidence-verified',
    'mathematical_contract_review': 'required independently; not asserted by this script',
}
output = base.parent / 'independent-primary-contribution-check.json'
output.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))

