#!/usr/bin/env python3
"""Check the compact evidence bytes and their internal mathematical receipts.

This performs no compilation and does not recreate omitted dependency artifacts.
The full artifact/source-DAG and referee checks are preserved as separate reports.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
from audit_evidence import validate_log

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo', type=Path, help='Optionally compare fresh sources/configuration with a checkout')
args = parser.parse_args()
base = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(name):
    return json.loads((base / name).read_text())


manifest = read('manifest.json')
records = manifest['files']
names = [r['destination'] for r in records]
assert len(names) == len(set(names))
for row in records:
    relative = Path(row['destination'])
    assert not relative.is_absolute() and '..' not in relative.parts
    path = base / relative
    assert path.is_file() and not path.is_symlink(), relative
    assert path.stat().st_size == row['bytes'] and sha(path) == row['sha256'], relative
    assert row['original_sha256'] == row['sha256'], relative

spec = read('audit/expected-sources.json')
candidate = read('acceptance-candidate.json')
summary = read('validation-summary.json')
binding = read('binding-review.json')
referee = read('referee-final-artifact-review.json')
primary = read('primary-provenance.json')
source = '54ce3384e31724ea978b53ad27bb91598b5cc5a6'
helper = 'f545339008fab2f3711b3b035c27ebec9a0ab3f3'
compiler = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
canonical = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
compiler_path = '/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
run = '47806765541'
assert spec['source_commit'] == candidate['proof_source_commit'] == summary['proof_source_commit'] == source
assert candidate['workflow_commit'] == summary['helper_commit'] == primary['helper_commit'] == helper
assert candidate['run_id'] == binding['run_id'] == referee['run_id'] == run
assert candidate['compiler_sha256'] == binding['compiler_sha256'] == compiler
assert primary['provider_run']['conclusion'] == 'success'
assert primary['provider_run']['head_sha'] == helper
assert primary['provider_artifact']['id'] == 16052889251
assert primary['provider_artifact']['digest'] == 'sha256:87646aa2497284752f54898d2f1c778f4c31fc1e4df742441a9329b854e8070c'
assert candidate['targets'] == spec['targets'] and len(spec['targets']) == 7
assert candidate['strict_dependencies'] == spec['strict_dependencies']
modules = spec['targets'] + spec['strict_dependencies']
assert len(modules) == len(set(modules)) == 21
large = {'JainFirst.Pairwise.NativeRelativeContinuation' + s for s in
         ('MovingTracks', 'CompactSelected', 'Windows', 'CompactRelative')}
source_pins = {**spec['files'], **spec['strict_dependency_sources']}
for module in modules:
    receipt_name = 'receipts/' + module + '.json'
    receipt = read(receipt_name)
    relative = module.replace('.', '/') + '.lean'
    output = canonical + '/.lake/build/lib/lean/' + module.replace('.', '/')
    diagnostic = ['-Dtrace.profiler=true', '-Dtrace.profiler.threshold=1000'] if module in spec['targets'] else []
    memory = 10000 if module in spec['targets'] or module in large else 4096
    expected_command = [compiler_path, '-j1', '-M' + str(memory)] + diagnostic + [
        '-DwarningAsError=true', '-o', output + '.olean', '-i', output + '.ilean', canonical + '/' + relative]
    assert receipt['module'] == module and receipt['command'] == expected_command
    assert receipt['cwd'] == canonical and receipt['exit_code'] == 0
    assert receipt['warningAsError'] is True and receipt['stable'] is True
    assert receipt['source_and_imports_before'] == receipt['source_and_imports_after']
    assert receipt['source_and_imports_before'][canonical + '/' + relative] == source_pins[relative]
    assert receipt['compilerDistribution']['lean_binary_sha256'] == compiler
    assert receipt['ciExecution']['GITHUB_RUN_ID'] == run
    assert receipt['ciExecution']['GITHUB_SHA'] == helper
    assert sha(base / 'logs' / (module + '.log')) == receipt['log_sha256']
    assert receipt['all_six_artifacts'] is True and len(receipt['artifacts']) == 6
    assert all(re.fullmatch('[0-9a-f]{64}', h) for h in receipt['artifacts'].values())
    if module in spec['targets']:
        assert candidate['target_receipts'][module] == sha(base / receipt_name)
    for path, digest in spec['configuration_files'].items():
        assert receipt['source_and_imports_before'][canonical + '/' + path] == digest

audit_spec, = spec['audits']
audit_module = audit_spec['audit_module']
audit_log = (base / 'logs' / (audit_module + '.log')).read_text()
audited = validate_log(audit_log, audit_spec)
archived_audit, = read('audit/summary.json')
assert {k: v for k, v in archived_audit.items() if k != 'audit_module'} == audited
assert audited['declarations'] == 79 and audited['private'] == 41
assert audited['required_public'] == audited['required_theorems'] == 33
assert len(audited['origins']) == 6
assert sha(base / 'audit/NativeRelativeContinuationCurvatureAudit.lean') == spec['files'][audit_module.replace('.', '/') + '.lean']
assert sha(base / 'audit/summary.json') == candidate['audit_summary_sha256']
assert referee['passed'] is True and referee['actual_origin_audit']['declarations'] == 79
assert referee['original_actions_promoted'] == []

probe = read('consumer/receipt.json')
probe_source = base / 'consumer/AllNeckContractCheck.lean'
probe_log = base / 'consumer/compiler.log'
assert sha(probe_source) == probe['source_sha256'] == spec['consumer_probe']['sha256']
assert probe['source_sha256'] == '2996f0d758dd70fb3839c0e7812a58e4fa69c4aa1fb59b0d78e59e0d840a1a94'
assert probe['exit_code'] == 0 and probe['passed'] is True and probe['warningAsError'] is True
assert '-DwarningAsError=true' in probe['command'] and probe['compiler_sha256'] == compiler
assert probe['before'] == probe['after'] and probe['inputs_unchanged'] is True
assert len(probe['before']) == 54 and probe['all_six_artifacts'] is True and len(probe['artifacts']) == 6
assert sha(probe_log) == probe['log_sha256']
matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", probe_log.read_text())
assert len(matches) == len({name for name, _ in matches}) == 3
observed = {name: [a.strip() for a in body.split(',') if a.strip()] for name, body in matches}
assert observed == probe['observed_axioms'] == referee['consumer']['observed_axioms']
assert set(observed) == set(spec['consumer_probe']['expected_axiom_heads'])
assert all(set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'} for axioms in observed.values())
assert referee['consumer']['receipt_sha256'] == sha(base / 'consumer/receipt.json')
assert referee['consumer']['log_sha256'] == sha(probe_log)
assert binding['candidate_complete'] is True and binding['fresh_strict_receipts_checked'] == 21
assert binding['actual_import_source_files_checked'] == 9641
assert binding['recursive_source_certificates_checked'] == 23
assert not binding['fresh_input_artifact_mismatches'] and not binding['actual_import_source_mismatches']
assert not binding['recursive_source_certificate_mismatches'] and not binding['current_worktree_source_drift']
assert summary['independent_binding_review'] == binding
assert summary['independent_referee_review']['sha256'] == sha(base / 'referee-final-artifact-review.json')

checked_checkout_files = 0
if args.repo is not None:
    for path, digest in {**source_pins, **spec['configuration_files']}.items():
        assert sha(args.repo / path) == digest, path
        checked_checkout_files += 1

extras = sorted(str(p.relative_to(base)) for p in base.rglob('*')
                if p.is_file() and str(p.relative_to(base)) not in set(names) | {'manifest.json'}
                and '__pycache__' not in p.parts)
print(json.dumps({'publication_integrity_passed': True, 'manifest_files_checked': len(records),
                  'strict_receipt_and_log_pairs_checked': len(modules),
                  'audit': {'origins': 6, 'declarations': 79, 'private': 41, 'required_public': 33},
                  'consumer_axiom_reports_checked': 3, 'checkout_files_checked': checked_checkout_files,
                  'additional_publication_files': extras,
                  'scope': 'Compact publication integrity and receipt/audit/consumer consistency. Full omitted artifact and source-DAG checks are recorded in the preserved independent reports.'}, indent=2))
