#!/usr/bin/env python3
"""Bounded synthetic parser probes; never actual compiler or theorem evidence."""
import copy
import hashlib
import importlib.util
import json
from collections import Counter
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).parent
spec = importlib.util.spec_from_file_location('d032review', HERE / 'native_interior_hosted_review_d032.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
repo = Path('/home/agent/jain-d032/repo')
args = SimpleNamespace(repo=repo)
inventory = m.js(m.frozen(repo, m.PROOF_HEAD, m.PUBLIC_INVENTORY))
data = {'source/' + path: m.frozen(repo, m.PROOF_HEAD, path) for path in m.PINS}
assert all(m.sha(raw) == m.PINS[path.removeprefix('source/')] for path, raw in data.items())
identity = m.js((repo / 'docs/validation/native-interior-charts-d032/scoped-failure-48353446060-1/manifest.json').read_bytes())['identity']
plan = {'schema': 'jain-lean-checkpoint-v1', 'action': m.ACTION, 'base': m.ORIGINAL_BASE,
        'comparison_base': m.ORIGINAL_BASE, 'source_commit': m.PROOF_HEAD, 'roots': m.ROOTS,
        'audits': [m.AUDIT], 'whole_project': False,
        'source_sha256': {name: m.PINS[m.module_path(name)] for name in m.ROOTS},
        'changed_paths': m.git(repo, 'diff', '--no-renames', '--name-only', m.ORIGINAL_BASE, m.PROOF_HEAD, '--').decode().splitlines()}
summary = {'schema': 'jain-lean-checkpoint-v1', 'identity': identity, 'plan': plan,
           'status': 'strict-roots-passed-review-required', 'exit_code': 0,
           'started_unix': 0, 'finished_unix': 100, 'elapsed_seconds': 100}
manifest = {'identity': identity, 'build_status': summary['status'],
            'strict_results_present': True, 'borrowed_inventory_present': True,
            'borrowed_dependency_files_included': False}
remote = '/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean'
run = remote + '/.lean-ci/runs/123'
borrowed_path = run + '/strict/JainFirst/SyntheticDependency.olean'
borrowed = {borrowed_path: {'source': remote + '/.lake/build/lib/lean/JainFirst/SyntheticDependency.olean', 'sha256': m.sha(b'borrowed')}}
inherited = {'owned_roots': m.ROOTS, 'borrowed': borrowed, 'inputs_stable': True,
             'acceptance': 'dependency-progress-only'}
members, records, ordered = {}, [], []
direct = {}
for name in m.ROOTS:
    direct[name] = sorted(set(m.re.findall(r'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)', data['source/' + m.module_path(name)].decode())) & set(m.ROOTS))
def visit(name):
    if name in ordered:
        return
    for imported in direct[name]:
        visit(imported)
    ordered.append(name)
for name in m.ROOTS:
    visit(name)
driver = []
for i, name in enumerate(ordered):
    source = remote + '/' + m.module_path(name)
    stem = 'strict/' + name.replace('.', '/')
    command = ['/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean', '-DwarningAsError=true', '-j1', '-M6000', '-o', run + '/' + stem + '.olean', '-i', run + '/' + stem + '.ilean', source]
    invoked = [remote + '/.lean-ci/toolchains/' + m.ABI + '/bin/lean', *command[1:]]
    output = {stem + suffix: m.sha((name + suffix).encode()) for suffix in m.COMPANIONS}
    members.update({'run/' + path: {'bytes': len(name), 'sha256': digest} for path, digest in output.items()})
    imported = {'/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean/Init.olean': m.sha(b'external'), borrowed_path: borrowed[borrowed_path]['sha256']}
    for prior in direct[name]:
        receipt = next(row for row in records if row['module'] == prior)
        imported.update({run + '/' + path: digest for path, digest in receipt['outputs_sha256'].items()})
    log = ('Synthetic child output ' + name + '\n').encode()
    data['run/logs/' + name + '.log'] = log
    driver.append('+ ' + ' '.join(invoked) + '\n' + log.decode())
    records.append({'module': name, 'status': 'passed', 'exit_code': 0, 'inputs_stable': True,
                    'source_sha256': plan['source_sha256'][name], 'compiler_sha256': m.COMPILER_SHA,
                    'command': invoked, 'compiler_command': command, 'log_sha256': m.sha(log),
                    'outputs_sha256': output, 'imports_sha256': imported,
                    'started_unix': i + 1, 'elapsed_seconds': 0.25})
strict = {'records': records, 'audits': [m.AUDIT], 'acceptance': 'compiler-results-only-independent-audit-review-required'}
data['run/logs/fresh-driver.log'] = ''.join(driver).encode()
data['run/logs/incremental.log'] = b'Build completed successfully (100 jobs).\n'
def receipt_data(plan=plan, summary=summary, strict=strict, inherited=inherited, original=data):
    value = dict(original)
    value.update({'run/' + key + '.json': m.encoded(item) for key, item in
                  [('plan', plan), ('summary', summary), ('strict-results', strict), ('strict-inherited', inherited)]})
    return value
results = []
def rejected(name, callback):
    try:
        callback()
    except (ValueError, KeyError, TypeError) as error:
        results.append({'case': name, 'result': 'rejected-as-required', 'reason': str(error)})
    else:
        raise AssertionError('Accepted malformed case: ' + name)
def receipts(value=None, inherited_value=None):
    return m.verify_receipts(args, manifest, receipt_data(strict=value or strict, inherited=inherited_value or inherited), members, m.PROOF_HEAD, m.ORIGINAL_BASE)
info, compact = receipts()
assert info['fresh_roots'] == 19 and len(compact) == 19
results.append({'case': 'complete-synthetic-nineteen-receipts-without-parent-command-in-incremental-log', 'result': 'passed'})
def bad_receipt(name, mutate):
    value = copy.deepcopy(strict)
    mutate(value)
    rejected(name, lambda: receipts(value))
bad_receipt('missing-fresh-root', lambda x: x['records'].pop())
bad_receipt('unstable-fresh-input', lambda x: x['records'][0].update(inputs_stable=False))
bad_receipt('weakened-warning-as-error', lambda x: x['records'][0]['compiler_command'].__setitem__(1, '-DwarningAsError=false'))
bad_receipt('different-output-companion', lambda x: x['records'][0]['outputs_sha256'].__setitem__(next(iter(x['records'][0]['outputs_sha256'])), '0' * 64))
bad_receipt('different-borrowed-input', lambda x: x['records'][0]['imports_sha256'].__setitem__(borrowed_path, '0' * 64))
bad_receipt('escaped-project-namespace', lambda x: x['records'][0]['imports_sha256'].__setitem__(remote + '/.lake/build/lib/lean/JainFirst/Escape.olean', '0' * 64))
def cached_owned(x):
    row = next(row for row in x['records'] if direct[row['module']])
    prior = direct[row['module']][0]
    old = run + '/strict/' + prior.replace('.', '/') + '.olean'
    row['imports_sha256'][remote + '/.lake/build/lib/lean/' + prior.replace('.', '/') + '.olean'] = row['imports_sha256'].pop(old)
bad_receipt('cached-owned-substitution', cached_owned)
unstable = copy.deepcopy(inherited); unstable['inputs_stable'] = False
rejected('unstable-inherited-inventory', lambda: receipts(inherited_value=unstable))

rows = {kind: [] for kind in ('PUBLIC', 'CONTRACT', 'AXIOMS', 'ORIGIN', 'TOTAL')}
for i, head in enumerate(inventory['required_public_heads']):
    name = head['name']
    rows['PUBLIC'].append({key: head[key] for key in ('name', 'module', 'kind')} |
                          {'level_parameters': [], 'type_fingerprint': i, 'type': 'Synthetic full type ' + name})
    rows['AXIOMS'].append({key: head[key] for key in ('name', 'module', 'kind')} |
                          {'type_fingerprint': i, 'private': False, 'exported': True,
                           'required_public': True, 'axioms': sorted(m.AXIOMS)})
    if name in inventory['expanded_contract_bodies']:
        rows['CONTRACT'].append({key: head[key] for key in ('name', 'module', 'kind')} |
                                {'body_fingerprint': i, 'body': 'Synthetic full body ' + name,
                                 'body_kind': 'instance_proof' if name in m.INSTANCE_PROOFS else 'definition'})
for owner in m.ORIGINS:
    rows['AXIOMS'].append({'name': '_private.synthetic.' + owner, 'module': owner, 'kind': 'theorem',
                          'type_fingerprint': 99, 'private': True, 'exported': False,
                          'required_public': False, 'axioms': ['propext']})
def census(declarations):
    required = [row for row in declarations if row['required_public']]
    kinds = Counter(row['kind'] for row in required)
    return {'declarations': len(declarations), 'private': sum(x['private'] for x in declarations),
            'exported': sum(x['exported'] for x in declarations), 'required_public': len(required),
            'required_theorems': kinds['theorem'], 'required_definitions': kinds['definition'],
            'required_inductives': kinds['inductive'], 'required_constructors': kinds['constructor'],
            'distinct_axioms': sorted(set().union(*(set(x['axioms']) for x in declarations)))}
rows['ORIGIN'] = [{'module': owner} | census([row for row in rows['AXIOMS'] if row['module'] == owner]) for owner in m.ORIGINS]
rows['TOTAL'] = [census(rows['AXIOMS']) | {'modules': 18, 'expanded_contract_bodies': 18,
                 'expanded_definition_bodies': 15, 'expanded_instance_proof_bodies': 3,
                 'allowed_axioms': sorted(m.AXIOMS)}]
def audit(value=rows):
    log = ''.join('NATIVE_INTERIOR_D032_' + kind + ' ' + json.dumps(row) + '\n' for kind, group in value.items() for row in group).encode()
    return m.verify_audit({'run/logs/' + m.AUDIT + '.log': log}, inventory)
checked, actual = audit()
assert checked['totals']['required_public'] == 48 and checked['totals']['declarations'] == 66
results.append({'case': 'complete-synthetic-public-contract-private-origin-audit', 'result': 'passed'})
def bad_audit(name, mutate):
    value = copy.deepcopy(rows); mutate(value)
    rejected(name, lambda: audit(value))
bad_audit('nonstandard-recursive-private-axiom', lambda x: x['AXIOMS'][-1]['axioms'].append('sorryAx'))
bad_audit('missing-instance-proof-body', lambda x: x['CONTRACT'].pop())
bad_audit('truncated-contract-printing', lambda x: x['CONTRACT'][0].update(body='truncated ⋯'))
bad_audit('false-public-type-fingerprint', lambda x: x['PUBLIC'][0].update(type_fingerprint=999))
bad_audit('duplicate-origin', lambda x: x['ORIGIN'].__setitem__(0, x['ORIGIN'][1]))
bad_audit('missing-private-generated-row', lambda x: x['AXIOMS'].pop())
bad_audit('wrong-named-instance-kernel-kind', lambda x: next(row for row in x['CONTRACT'] if row['name'] in m.INSTANCE_PROOFS).update(kind='definition'))
bad_audit('false-total-census', lambda x: x['TOTAL'][0].update(required_theorems=28))
rejected('duplicate-json-key', lambda: m.js('{"a":1,"a":2}'))
rejected('nonfinite-json-value', lambda: m.js('{"a":NaN}'))
rejected('archive-path-traversal', lambda: m.safe_path('run/../escape'))
report = {'schema': 'native-interior-d032-checker-synthetic-probes/v1',
          'status': 'source-and-synthetic-probes-only', 'actual_compiler_evidence': False,
          'mathematical_acceptance': False, 'checker_sha256': m.file_sha(HERE / 'native_interior_hosted_review_d032.py'),
          'checker_bytes': (HERE / 'native_interior_hosted_review_d032.py').stat().st_size,
          'all_28_pins_match_fixed_git_source': True, 'cases': results}
(HERE / 'checker-probes-d032.json').write_bytes(m.encoded(report))
print(json.dumps({'cases': len(results), 'positive': sum(x['result'] == 'passed' for x in results),
                  'negative': sum(x['result'] == 'rejected-as-required' for x in results),
                  'report_sha256': m.file_sha(HERE / 'checker-probes-d032.json')}))
