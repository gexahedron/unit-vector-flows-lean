#!/usr/bin/env python3
"""Independent, read-only streaming audit of the frozen progress archive."""
from collections import Counter
from pathlib import Path, PurePosixPath
import hashlib
import json
import tarfile
import time

BASE = Path('/home/agent/jain-1d3d/build/portable-progress')
REPO = Path('/home/agent/jain-1d3d/main-repo')
DOC = REPO / 'docs/validation/continuation-actual-index-1d3d'
ARCHIVE = BASE / 'fresh-progress-106.tar.gz'
MANIFEST = BASE / 'fresh-progress-106.manifest.json'
SUMMARY = BASE / 'fresh-progress-106.summary.json'
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
SUFFIXES = {'.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig'}

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for chunk in iter(lambda: f.read(1048576), b''):
            h.update(chunk)
    return h.hexdigest()

errors = []
checks = Counter()

def check(condition, label, detail=None):
    checks[label] += 1
    if not condition:
        errors.append({'check': label, 'detail': detail})

manifest_bytes = MANIFEST.read_bytes()
manifest = json.loads(manifest_bytes)
summary = json.loads(SUMMARY.read_bytes())
outer = sha(ARCHIVE)
check(outer == summary['sha256'] == (BASE / 'fresh-progress-106.sha256').read_text().split()[0], 'archive_sha256')
check(ARCHIVE.stat().st_size == summary['compressed_bytes'], 'archive_bytes')
expected = {'manifest.json': {'bytes': len(manifest_bytes), 'sha256': hashlib.sha256(manifest_bytes).hexdigest()}, **manifest['files']}
actual = {}
json_members = {}
texts = {}
with tarfile.open(ARCHIVE, 'r|gz') as tar:
    for member in tar:
        name = member.name
        check(member.isfile(), 'regular_members', name)
        check(name not in actual and name in expected, 'unique_expected_members', name)
        p = PurePosixPath(name)
        check(not p.is_absolute() and '..' not in p.parts, 'safe_member_paths', name)
        data = tar.extractfile(member)
        h = hashlib.sha256()
        keep = name.endswith('.json') or name.startswith('tooling/')
        saved = []
        for chunk in iter(lambda: data.read(1048576), b''):
            h.update(chunk)
            if keep:
                saved.append(chunk)
        actual[name] = {'bytes': member.size, 'sha256': h.hexdigest()}
        check(actual[name] == {k: expected[name][k] for k in ('bytes', 'sha256')}, 'member_digest_and_size', name)
        if keep:
            raw = b''.join(saved)
            if name.endswith('.json'):
                json_members[name] = json.loads(raw)
            else:
                texts[name] = raw.decode()
check(set(actual) == set(expected), 'member_set')
check(len(actual) == summary['verified_archive_members'], 'member_count')

q = json_members['metadata/qualification.json']
runtime = json_members['metadata/runtime-qualification.json']
check(actual['metadata/runtime-qualification.json']['sha256'] == q['runtime_qualification_sha256'], 'runtime_metadata_binding')
check(q['compiler_sha256'] == manifest['compiler_sha256'] == COMPILER, 'compiler_metadata_binding')
check(sha(Path(manifest['original_runtime']) / 'bin/lean') == COMPILER, 'current_compiler_binding')
known = {}
for module, row in q['modules'].items():
    stem = manifest['original_namespace'] + '/' + module.replace('.', '/')
    for suffix, item in row['outputs'].items():
        for path in (item['path'], stem + suffix):
            check(path not in known or known[path] == item['sha256'], 'qualified_path_consistency', path)
            known[path] = item['sha256']
for row in runtime['verified'].values():
    known[row['path']] = row['sha256']
passed = manifest['passed_modules']
for module, row in passed.items():
    for path, digest in row['outputs'].items():
        absolute = manifest['original_namespace'] + '/' + path
        check(absolute not in known or known[absolute] == digest, 'fresh_path_consistency', absolute)
        known[absolute] = digest

source_bindings = {}
output_members = set()
passed_receipts = {}
for module, row in passed.items():
    receipt_name = row['receipt']
    rec = json_members[receipt_name]
    passed_receipts[module] = rec
    source = module.replace('.', '/') + '.lean'
    check(rec['status'] == 'passed' and rec['exit_code'] == 0 and rec['inputs_stable'] is True, 'stable_zero_exit_receipts', module)
    check(rec['module'] == module, 'receipt_module_identity', module)
    check(rec['compiler_sha256'] == COMPILER, 'receipt_compiler_identity', module)
    cmd = rec['command']
    check(cmd[0] == manifest['original_runtime'] + '/bin/lean' and '-DwarningAsError=true' in cmd and '-j1' in cmd, 'strict_command', module)
    check(not any('skipKernel' in arg or 'sorry' in arg for arg in cmd), 'no_trust_bypass_command', module)
    check(cmd[-1] == manifest['original_repo'] + '/' + source, 'literal_source_argument', module)
    check(rec['source_sha256'] == row['source_sha256'] == actual['sources/' + source]['sha256'], 'archived_source_binding', module)
    current = sha(REPO / source)
    source_bindings[module] = {'receipt': rec['source_sha256'], 'current': current}
    check(current == rec['source_sha256'], 'current_source_binding', module)
    check(rec['source_commit'] == row['original_source_commit'], 'original_commit_binding', module)
    check(actual['logs/' + module + '.log']['sha256'] == rec['log_sha256'], 'log_binding', module)
    stem = manifest['original_namespace'] + '/' + module.replace('.', '/')
    check(set(rec['outputs_sha256']) == {stem + ext for ext in SUFFIXES}, 'six_output_set', module)
    check({p.removeprefix(manifest['original_namespace'] + '/'): h for p, h in rec['outputs_sha256'].items()} == row['outputs'], 'manifest_receipt_output_binding', module)
    for path, digest in row['outputs'].items():
        name = 'outputs/' + path
        output_members.add(name)
        check(actual[name]['sha256'] == digest and manifest['files'][name]['kind'] == 'fresh-compiler-output', 'binary_receipt_binding', name)
    for path, digest in rec['imports_sha256'].items():
        check(known.get(path) == digest, 'import_qualification_or_fresh_or_runtime_binding', [module, path])

check(output_members == {name for name in actual if name.startswith('outputs/')}, 'only_receipted_outputs')
check(len(output_members) == manifest['fresh_artifact_count'] == summary['fresh_artifacts'] == 636, 'artifact_count')
check(sum(actual[name]['bytes'] for name in output_members) == manifest['fresh_artifact_bytes'] == summary['fresh_artifact_bytes'], 'artifact_byte_count')
check(len(passed) == manifest['passed_module_count'] == summary['passed_modules'] == 106, 'pass_count')
check({name for name in actual if name.startswith('receipts/')} == {row['receipt'] for row in passed.values()}, 'passed_receipt_set')
check({name for name in actual if name.startswith('sources/')} == {'sources/' + module.replace('.', '/') + '.lean' for module in passed}, 'passed_source_set')
owned = sorted(module for module in passed if '.ContinuationActualIndexAttachment.' in module)
check(owned == sorted(manifest['owned_diagnostic_passes']) and len(owned) == summary['owned_diagnostic_passes'] == 8, 'owned_passes')
for stem in ['FiniteHAnalyticLoop', 'RetainedKAnalyticLoop', 'Audit']:
    check(not any(module.endswith('.' + stem) for module in passed), 'no_uncompiled_loop_or_audit_pass', stem)
nonpasses = {name: value for name, value in json_members.items() if name.startswith('nonpasses/receipts/')}
check(all(value.get('status') != 'passed' for value in nonpasses.values()), 'nonpasses_excluded')
check(dict(Counter(['passed'] * len(passed) + [value['status'] for value in nonpasses.values()])) == manifest['receipt_status_counts'], 'receipt_status_counts')
loop_failure = next(value for value in nonpasses.values() if value['module'].endswith('.FiniteHAnalyticLoop'))
check(loop_failure['exit_code'] == -9 and loop_failure['status'] == 'failed', 'loop_signal_preserved')
check(any(name.startswith('history/resource-signal-1796847856850238751/') for name in actual), 'loop_failure_history_preserved')
for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']:
    check(sha(REPO / name) == actual['configuration/' + name]['sha256'], 'current_configuration_binding', name)
allowed_prefixes = {'configuration','history','logs','metadata','metrics','nonpasses','observations','outputs','receipts','sources','tooling'}
check({name.split('/')[0] for name in actual if name != 'manifest.json'} == allowed_prefixes, 'metadata_and_fresh_only_member_prefixes')
check(all(name.startswith('outputs/JainFirst/') for name in output_members), 'no_external_or_runtime_binary_outputs')
check(all(manifest['files'][name]['kind'] != 'fresh-compiler-output' for name in actual if name in manifest['files'] and name not in output_members), 'no_hidden_binary_output_kind')
check('These outputs do not count as a fresh owned-root gate.' in manifest['replay_rule'] and manifest['acceptance'].startswith('none;'), 'diagnostic_only_scope')

result = {
    'schema': 'jain-independent-portable-progress-review/v1',
    'reviewer': 'paper_gap_review',
    'reviewed_unix': time.time(),
    'result': 'PASS' if not errors else 'FAIL',
    'scope': 'Archive integrity, receipt/source/import bindings, diagnostic-only scope; no new Lean compilation or action acceptance.',
    'archive': {'path': str(ARCHIVE), 'sha256': outer, 'bytes': ARCHIVE.stat().st_size},
    'sidecar_sha256': {p.name: sha(p) for p in (MANIFEST, SUMMARY, BASE / 'fresh-progress-106.sha256')},
    'verification_script_sha256': sha(__file__),
    'embedded_metadata_sha256': {name: actual[name]['sha256'] for name in ('metadata/qualification.json','metadata/runtime-qualification.json')},
    'embedded_tooling_sha256': {name: actual[name]['sha256'] for name in texts},
    'counts': {'members': len(actual), 'passed_modules': len(passed), 'fresh_artifacts': len(output_members), 'fresh_artifact_bytes': sum(actual[name]['bytes'] for name in output_members), 'owned_diagnostic_passes': len(owned), 'nonpass_receipts': len(nonpasses), 'historical_members': sum(name.startswith('history/') for name in actual)},
    'owned_diagnostic_passes': owned,
    'nonpass_summary': {value['module']: {'status': value['status'], 'exit_code': value.get('exit_code')} for value in nonpasses.values()},
    'check_counts': dict(checks),
    'errors': errors,
    'current_compiled_source_bindings': source_bindings,
    'replay_rule': manifest['replay_rule'],
    'limitations': ['No donor or external/runtime binaries are bundled; an independently qualified exact dependency/runtime environment is required.', 'Host paths in the archived tooling/receipts require deliberate relocation with digest checks, not blind replay.', 'The complete common fresh owned-root gate and final type/origin/axiom audits are still pending.'],
}
target = DOC / 'review-portable-progress-106-paper-review-hashes.json'
target.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
print(json.dumps({key: result[key] for key in ('result','counts','check_counts','errors','owned_diagnostic_passes','nonpass_summary')}, indent=2))
print('saved', target)
