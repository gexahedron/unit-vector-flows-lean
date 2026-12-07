#!/usr/bin/env python3
"""Independent final check of fresh owned roots and recorded provenance.

Run only after the serialized compiler queue is finished. This repeats the
small fresh-source/output/log/direct-input checks and reads the producer's complete byte
inventory. It does not claim to repeat the large inherited-closure byte pass.
Explicit successful run tags avoid accepting an unrelated historical run.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re

from recovery_provenance import PREREQUISITES, load_recovery, check_run_method


PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
EXTERNAL = 'de2a5497c5225def49e8577e556c801da2a416b132b1e8dca693bcd79e145f3a'
MANUSCRIPT = 'paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex'
MANUSCRIPT_SHA256 = 'f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e'
PREFIX = 'JainFirst.Pairwise.NativeContinuationEndpointInvariantArea'
OWNERS = {PREFIX + suffix for suffix in ('Sides', '', 'Branes', 'Application')}
REQUIRED = OWNERS | {PREFIX + 'Audit', 'ContinuationInvariantAreaConsumer'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
CONSUMER_THEOREMS = {
    'JainFirst.Pairwise.NativeContinuationInvariantAreaReferee.exists_diagonal_cut',
    'JainFirst.Pairwise.NativeContinuationInvariantAreaReferee.selectedRelative_diagonal_invariantArea_cuts',
}


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def audit_rows(log, marker):
    return [json.loads(line.split(marker + ' ', 1)[1])
            for line in log.splitlines() if marker + ' ' in line]


def check_run(state, repo, tag, operational, authenticated):
    run = state / 'runs' / tag
    fresh_path = run / 'fresh-artifacts.json'
    fresh = read(fresh_path)
    module = fresh['module']
    source = Path(fresh.get('source', str(repo / (module.replace('.', '/') + '.lean'))))
    require(source.is_file(), f'{tag}: missing actual source')
    source_hash = sha(source)
    require(source_hash == fresh['source_sha256'], f'{tag}: source changed after successful run')
    require(Path(fresh['run']).resolve() == run.resolve(), f'{tag}: wrong fresh run binding')
    before_path = run / 'six-part-inputs-before.json'
    inputs_path = run / 'six-part-inputs.json'
    results_path = run / 'strict-results.json'
    before, inputs, results = read(before_path), read(inputs_path), read(results_path)
    require(sha(inputs_path) == fresh['six_part_inputs_sha256'], f'{tag}: input receipt digest')
    require(sha(results_path) == fresh['strict_results_sha256'], f'{tag}: strict receipt digest')
    require(before['inputs_before'] == inputs['inputs_before'] == inputs['inputs_after'],
            f'{tag}: changed source/configuration/direct import')
    require(inputs['inputs_stable'] and inputs['outcome'] == 'passed'
            and inputs['common_driver_exit_code'] == 0, f'{tag}: no stable strict success')
    require(inputs['inputs_before'].get(str(source)) == source_hash, f'{tag}: source input binding')
    require(len(results['records']) == 1, f'{tag}: unexpected strict record count')
    row = results['records'][0]
    require(row['module'] == module and row['status'] == 'passed' and row['exit_code'] == 0
            and row['inputs_stable'], f'{tag}: unsuccessful native compiler record')
    require(row['source_sha256'] == source_hash and row['compiler_sha256'] == COMPILER,
            f'{tag}: wrong compiler/source identity')
    actual_native_oleans = {str(Path(path).resolve()): digest
                            for path, digest in row['imports_sha256'].items()}
    checked_native_oleans = {str(Path(path).resolve()): digest
                            for path, digest in before['inputs_before'].items() if path.endswith('.olean')}
    require(actual_native_oleans == checked_native_oleans,
            f'{tag}: actual strict-driver native imports differ from authenticated prelaunch imports')
    command = row['compiler_command']
    require(all(flag in command for flag in ('-DwarningAsError=true', '-j1', '-M8192')),
            f'{tag}: strict flags missing')
    require(Path(command[-1]).resolve() == source.resolve(), f'{tag}: wrong compiled source')
    launched = [path for path, item in operational
                if item.get('command') == command and item.get('lean_was_launched') is True
                and item.get('exit_code') == 0 and item.get('compiler_sha256') == COMPILER]
    require(bool(launched), f'{tag}: no matching actual compiler launch and completion')
    require(sha(command[0]) == COMPILER, f'{tag}: compiler binary changed')
    invocation = read(run / 'invocation.json')
    if module == 'ContinuationInvariantAreaConsumer':
        require(Path(invocation['source']).resolve() == source.resolve()
                and invocation['source_sha256'] == source_hash, f'{tag}: consumer invocation binding')
    else:
        plan = read(run / 'plan.json')
        require(plan['roots'] == [module] and plan['source_sha256'][module] == source_hash,
                f'{tag}: source-bound plan mismatch')
    outputs = fresh['outputs_sha256']
    stem = run / 'strict' / module.replace('.', '/')
    require(set(outputs) == {str(stem) + part for part in PARTS}, f'{tag}: six exact outputs absent')
    for path, expected in outputs.items():
        require(Path(path).is_file() and not Path(path).is_symlink(), f'{tag}: output is not fresh file')
        require(sha(path) == expected, f'{tag}: output byte mismatch: {path}')
    native_outputs = {
        str(Path(path) if Path(path).is_absolute() else run / path): expected
        for path, expected in row['outputs_sha256'].items()
    }
    require(native_outputs == outputs, f'{tag}: strict/fresh six-part output receipts disagree')
    resolved_path = run / 'resolved-inputs-verification.json'
    resolved = read(resolved_path)
    require(resolved['status'] == 'passed' and not resolved['errors']
            and resolved['module'] == module, f'{tag}: native resolved-input gate failed')
    actual_inputs = inputs['inputs_before']
    require(resolved['checked_inputs'] == len(resolved['inputs']), f'{tag}: resolved-input count mismatch')
    expected_aliases = {str(Path(path).resolve()) for path in actual_inputs if Path(path).resolve() != source.resolve()}
    require({item['resolved_path'] for item in resolved['inputs'].values()} == expected_aliases,
            f'{tag}: incomplete resolved-input coverage')
    for alias, item in resolved['inputs'].items():
        require(item['sha256'] == item['expected_sha256'] == actual_inputs[alias],
                f'{tag}: provenance digest mismatch')
        require(authenticated.get(str(Path(alias).resolve())) == item['expected_sha256'],
                f'{tag}: expected digest absent from independently combined authenticated inventories')
        require(sha(alias) == item['sha256'], f'{tag}: direct input bytes changed after successful run')
    log_path = run / 'logs' / (module + '.log')
    require(sha(log_path) == row['log_sha256'], f'{tag}: strict log binding mismatch')
    log = log_path.read_text()
    require('sorryAx' not in log and 'Unexpected recursive' not in log, f'{tag}: prohibited axiom in log')
    metadata = {p.name: sha(p) for p in (fresh_path, before_path, inputs_path, results_path,
                                         run / 'invocation.json', resolved_path, log_path)}
    return {'tag': tag, 'module': module, 'source': str(source), 'source_sha256': source_hash,
            'outputs_sha256': outputs, 'metadata_sha256': metadata,
            'matching_operational_records': {str(p): sha(p) for p in launched},
            'direct_input_records': len(actual_inputs), 'strict_flags': command[1:4]}, log


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--state', type=Path, default=Path('/jain-work-776a7921609f/validation'))
    parser.add_argument('--repo', type=Path, default=Path('/jain-work-776a7921609f/repo'))
    parser.add_argument('--recovery-inventory', type=Path,
                        help='Final explicit recovered closure; historical inventories remain immutable')
    parser.add_argument('--source-review', type=Path,
                        help='Independent exact-source binding for the resumed checks')
    parser.add_argument('--method-review', type=Path,
                        help='Independent source review binding the recovered harness')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('tags', nargs='+')
    args = parser.parse_args()
    manuscript = args.repo / MANUSCRIPT
    require(sha(manuscript) == MANUSCRIPT_SHA256, 'boundedly reviewed manuscript snapshot changed')
    require(r'\label{eq:planar-collar-area}' in manuscript.read_text(), 'reviewed manuscript anchor absent')
    recovery = None
    if args.recovery_inventory:
        require(args.source_review is not None and args.method_review is not None,
                'Recovery requires exact independent source and method reviews')
        recovery = load_recovery(args.state, args.repo, args.recovery_inventory,
                                 args.source_review, args.method_review)
        closure_path = args.recovery_inventory
        closure = recovery['closure']
        graph = recovery['graph']
    else:
        closure_path = args.state / 'effective-closure-verification.json'
        closure = read(closure_path)
        require(closure['status'] == 'passed' and not closure['errors'], 'full inherited closure failed')
        require(closure['external_modules'] == 8290 and closure['cached_project_modules'] == 2895
                and closure['verified_module_count'] == 11185
                and closure['actual_lookup_files_checked'] == 78295, 'unexpected inherited closure domain')
        require(closure['authenticated_external_manifest_sha256'] == EXTERNAL
                and sha(closure['authenticated_external_manifest']) == EXTERNAL, 'external inventory identity')
        for name, key in [('dependency-verification.json', 'dependency_verification_sha256'),
                          ('environment.json', 'environment_sha256'),
                          ('dependency-closure.json', 'graph_sha256')]:
            require(sha(args.state / name) == closure[key], 'changed inherited metadata: ' + name)
        graph = read(args.state / 'dependency-closure.json')
    operational = [(p, read(p)) for p in (args.state / 'operational').glob('*.json')
                   if not p.name.startswith(('active-', 'completed-'))]
    authenticated = {} if recovery is None else dict(recovery['authenticated'])
    def offer(path, digest):
        canonical = str(Path(path).resolve())
        require(canonical not in authenticated or authenticated[canonical] == digest,
                'conflicting authenticated input digests: ' + canonical)
        authenticated[canonical] = digest
    if recovery is None:
        for inventory in (closure, read(args.state / 'dependency-verification.json')):
            for path, digest in inventory['files_sha256'].items():
                offer(path, digest)
    for tag in args.tags:
        record = read(args.state / 'runs' / tag / 'fresh-artifacts.json')
        for path, digest in record['outputs_sha256'].items():
            offer(path, digest)
        source = record.get('source', str(args.repo / (record['module'].replace('.', '/') + '.lean')))
        offer(source, record['source_sha256'])
    # Standard runtime files remain an explicitly trusted distribution. Bind
    # their expected direct bytes to the accepted predecessor's strict receipts.
    if recovery is None:
        for path in Path('/tmp/jain-19401eb4c944/build/owned-receipts').glob('*.json'):
            record = read(path)
            require(record['strict_record']['compiler_sha256'] == COMPILER
                    and record['strict_record']['status'] == 'passed', 'runtime predecessor binding')
            for alias, digest in record['six_part_input_hashes_after'].items():
                if '/lean-4.36.0-linux/lib/lean/' in alias:
                    offer(alias, digest)
    checked, logs = {}, {}
    for tag in args.tags:
        row, log = check_run(args.state, args.repo, tag, operational, authenticated)
        if recovery is not None:
            check_run_method(args.state, row, recovery)
        require(row['module'] not in checked, 'duplicate admitted module')
        checked[row['module']] = row
        logs[row['module']] = log
    require(REQUIRED.issubset(checked), 'missing required fresh implementation/audit/consumer root')
    uncached_project = {name for name in graph['nodes'] if name.startswith('JainFirst.')}
    uncached_project -= set(graph['cache_sources'])
    require(uncached_project.issubset(checked), 'missing fresh uncached project prerequisites')
    require(uncached_project == set(PREREQUISITES)
            and set(checked) == REQUIRED | set(PREREQUISITES), 'exact nine fresh-root domain changed')
    audit = logs[PREFIX + 'Audit']
    public = audit_rows(audit, 'CONTINUATION_INVARIANT_AREA_PUBLIC')
    declarations = audit_rows(audit, 'CONTINUATION_INVARIANT_AREA_AXIOMS')
    origins = audit_rows(audit, 'CONTINUATION_INVARIANT_AREA_ORIGIN')
    totals = audit_rows(audit, 'CONTINUATION_INVARIANT_AREA_TOTAL')
    require(len(public) == len({row['name'] for row in public}) == 16, 'audit public-head inventory')
    require({row['module'] for row in public} == OWNERS, 'audit public-head origins')
    require(sum(row['kind'] == 'theorem' for row in public) == 11
            and sum(row['kind'] == 'definition' for row in public) == 5, 'audit head kinds')
    require(len(declarations) == len({row['name'] for row in declarations}), 'audit duplicate declarations')
    require({row['module'] for row in origins} == OWNERS and len(origins) == 4, 'audit origin coverage')
    require(len(totals) == 1, 'audit missing final total')
    total = totals[0]
    require(total['modules'] == 4 and total['required_public'] == 16
            and total['required_theorems'] == 11 and total['required_definitions'] == 5
            and total['declarations'] == len(declarations), 'audit final counts')
    require(set(total['allowed_axioms']) == ALLOWED, 'audit changed allowed axioms')
    for row in declarations:
        require(set(row['axioms']).issubset(ALLOWED), 'audit unexpected recursive axiom')
    for row in public:
        match = [item for item in declarations if item['name'] == row['name']]
        require(len(match) == 1 and match[0]['exported'] and match[0]['required_public']
                and not match[0]['private'] and match[0]['module'] == row['module']
                and match[0]['kind'] == row['kind'], 'public/declaration audit disagreement')
    for origin in origins:
        require(origin['declarations'] == sum(row['module'] == origin['module'] for row in declarations),
                'origin/declaration audit disagreement')
    consumer = logs['ContinuationInvariantAreaConsumer']
    consumer_axioms = {}
    for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", consumer):
        axioms = {item.strip() for item in raw.split(',') if item.strip()}
        require(axioms.issubset(ALLOWED), 'consumer unexpected recursive axiom')
        consumer_axioms[name] = sorted(axioms)
    require(set(consumer_axioms) == CONSUMER_THEOREMS, 'consumer axiom transcript incomplete')
    report = {'status': 'passed', 'reviewer': 'review_recovery' if recovery else 'gap_scout', 'compiler_sha256': COMPILER,
              'checker_sha256': sha(__file__), 'scope': 'Independent fresh source/output/log/direct-input/receipt and audit checks; inherited complete byte pass reviewed, not repeated.',
              'accepted_mathematical_scope': 'Invariant-area evaluation of the same actual finite capped labelled chain and its original selected one-way/relative applications; existing family and packet-weight hypotheses retained.',
              'original_action': 'cylindrical-continuation-energy--class-identification',
              'original_action_status_retained': 'Open',
              'not_established': ['independence from exhausting cuts', 'identification with one whole-strip class',
                                  'fixed-full-end-path class comparison', 'collared Maslov/index comparison',
                                  'degree-area comparison', 'final continuation energy estimate',
                                  'compactification, regularity, gluing or counts'],
              'bounded_manuscript_review': {'path': MANUSCRIPT, 'sha256': MANUSCRIPT_SHA256,
                                            'anchor': 'eq:planar-collar-area',
                                            'scope': 'Finite-cut collar/cap area attachment; no broad manuscript acceptance.'},
              'inherited_closure_report_sha256': sha(closure_path),
              'inherited_modules': closure['verified_module_count'],
              'inherited_files': closure['actual_lookup_files_checked'],
              'fresh_uncached_prerequisites': sorted(uncached_project),
              'runs': checked, 'audit_totals': total, 'audit_origins': origins, 'public_heads': public,
              'consumer_axioms': consumer_axioms}
    if recovery is not None:
        report['recovery'] = {key: recovery[key] for key in
            ('legacy_reports_sha256', 'prelaunch_closure_sha256', 'source_review_sha256',
             'method_review_sha256', 'environment_sha256', 'inherited_strict_modules',
             'inherited_ordinary_modules', 'historical_environment_status', 'authenticated_index_sha256')}
        report['publication_support_files'] = recovery['publication_support_files']
        report['scope'] = ('Independent fresh source/output/log/direct-input/receipt and audit checks; '
                           'complete recovered module/path/expected-hash mapping and native lookup transcript checked; '
                           'producer full inherited body recheck reviewed, not repeated by this checker.')
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'fresh_roots': len(checked), 'audit': total,
                      'consumer_theorems': len(consumer_axioms), 'output': str(args.output)}, indent=2))


if __name__ == '__main__':
    main()
