#!/usr/bin/env python3
"""Read-only verification of the recovered exact inherited cohort and its ABI."""
import collections
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

BASE = Path('/tmp/jain-0d075/local-cohort-feasibility')
REPO = Path('/tmp/jain-0d075/repo')
EVIDENCE = Path('/tmp/jain-0d075/build/hosted/48411989599/artifact/expanded/evidence')
PACKAGES = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages')
TOOLCHAIN = Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain')
EXT = Path('/workspace/scratch/c70ead4e90cf/lean-build/area-certificate-metadata/provenance/external-artifacts.json')
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
REQ_SHA = '95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c'
SUFFIXES = ('.olean.private', '.olean.server', '.ir.sig', '.olean', '.ilean', '.ir')

start = time.time()
errors, missing, unstable, files = [], [], [], {}
hashed = {}

def digest(path):
    path = Path(path)
    if not path.is_file():
        return None
    a = path.stat()
    key = (a.st_dev, a.st_ino, a.st_size, a.st_mtime_ns)
    if key in hashed:
        h = hashed[key]
    else:
        sha = hashlib.sha256()
        with path.open('rb') as incoming:
            for block in iter(lambda: incoming.read(1024 * 1024), b''):
                sha.update(block)
        h = sha.hexdigest()
        b = path.stat()
        if key != (b.st_dev, b.st_ino, b.st_size, b.st_mtime_ns):
            unstable.append(str(path))
        hashed[key] = h
    files[str(path)] = {'sha256': h, 'bytes': a.st_size, 'device': a.st_dev,
                        'inode': a.st_ino, 'mtime_ns': a.st_mtime_ns}
    return h

def check(path, expected, role):
    actual = digest(path)
    if actual is None:
        missing.append({'path': str(path), 'expected': expected, 'role': role})
    elif actual != expected:
        errors.append({'path': str(path), 'expected': expected,
                       'actual': actual, 'role': role})
    return actual == expected

def load_checked(path, expected):
    if not check(path, expected, 'pinned-metadata'):
        raise RuntimeError('Pinned metadata mismatch: ' + str(path))
    return json.loads(Path(path).read_bytes())

req = load_checked(EVIDENCE / 'exact-inherited-cohort-requirements.json', REQ_SHA)
external_raw = load_checked(EXT, req['external_metadata_sha256'])
external = {'modules': {}}
for module, row in external_raw.items():
    outputs = {s: {**out, 'path': str(PACKAGES / out['path'].split('/.lake/packages/', 1)[1])}
               for s, out in row['artifacts'].items()}
    package = Path(outputs['.olean']['path'].split('/.lake/build/lib/lean/', 1)[0])
    external['modules'][module] = {'source': str(package / (module.replace('.', '/') + '.lean')),
                                   'source_sha256': row['source_sha256'], 'outputs': outputs}
physical = json.loads((BASE / 'surviving-artifacts.json').read_bytes())
assert physical['requirements_sha256'] == REQ_SHA

# This adds only exact bodies from two already recovered, provider-pinned archives.
for label, zip_name, expected in [
    ('energy-pr77', 'relative-homotopy-47873926158-evidence.zip',
     'e8a4a7f7cb8ac0063b1e3b29dfdc3fe8a58b0ac8ccde5569711cda640d72dd6e'),
    ('energy-pr97', 'relative-readout-47910094937-evidence.zip',
     '75bc49937a1f99507cd6c2958605f0e8baa41c0155f5304f8a36da6d497d52f1'),
    ('prior-compact47782169343', 'relative-homotopy-evidence-47782169343-1.zip',
     'f0c92522272253d30e746774e5e3fe8fca6d01bef6d772617b6a2322ab1729fc')]:
    archive_root = Path('/tmp/jain-0d075/build') / label
    load_archive = check(archive_root / zip_name, expected, 'original-producer-zip')
    if not load_archive:
        continue
    for row in physical['missing_parts']:
        relative = row['module'].replace('.', '/') + row['suffix']
        p = archive_root / 'expanded/target-artifacts' / relative
        if p.is_file() and check(p, row['expected'], 'restored-missing-body'):
            physical['artifacts'][relative] = {'path': str(p), **files[str(p)]}

check(TOOLCHAIN / 'bin/lean', COMPILER, 'compiler')
source_checks = {}
for module, selected in req['selected_modules'].items():
    p = REPO / (module.replace('.', '/') + '.lean')
    if check(p, selected['source_sha256'], 'current-inherited-project-source'):
        source_checks[module] = selected['source_sha256']

external_checks = {}
for i, (module, row) in enumerate(external['modules'].items()):
    check(row['source'], row['source_sha256'], 'pinned-external-source')
    parts = {}
    for suffix, output in row['outputs'].items():
        check(output['path'], output['sha256'], 'pinned-external-body')
        parts[suffix] = output['sha256']
    external_checks[module] = {'source_sha256': row['source_sha256'], 'artifacts': parts}
    if i % 1000 == 0:
        print('verified external modules', i, flush=True)

for module, row in req['external_boundaries'].items():
    observed = external_checks.get(module)
    if observed != row:
        errors.append({'role': 'exact-external-boundary-variant', 'module': module,
                       'expected': row, 'observed': observed})

def artifact_relative(original):
    if '/lib/lean/' in original:
        return original.split('/lib/lean/', 1)[1]
    raise ValueError(original)

def original_input(original):
    if '/.lake/packages/' in original and original.endswith('.lean'):
        return PACKAGES / original.split('/.lake/packages/', 1)[1]
    if '/src/lean/' in original:
        return TOOLCHAIN / 'src/lean' / original.split('/src/lean/', 1)[1]
    if '/lib/lean/' in original:
        relative = artifact_relative(original)
        if relative in physical['artifacts']:
            return Path(physical['artifacts'][relative]['path'])
        if relative.startswith(('Init/', 'Lean/', 'Std/')) or relative.split('.')[0] in ('Init', 'Lean', 'Std'):
            return TOOLCHAIN / 'lib/lean' / relative
        return None
    if '/JainFirst/' in original:
        return REPO / 'JainFirst' / original.split('/JainFirst/', 1)[1]
    if Path(original).name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
        return REPO / Path(original).name
    raise ValueError(original)

receipt_checks, input_records, missing_inputs, artifact_requirements = {}, {}, {}, {}
for i, (module, selected) in enumerate(req['selected_modules'].items()):
    receipt_path = EVIDENCE / 'inherited' / selected['origin'] / 'receipts' / (module + '.json')
    if not check(receipt_path, selected['receipt_sha256'], 'original-receipt'):
        continue
    receipt = json.loads(receipt_path.read_bytes())
    if (receipt['exit_code'] != 0 or not receipt['stable'] or not receipt['all_six_artifacts']
            or receipt['source_and_imports_before'] != receipt['source_and_imports_after']
            or receipt['compilerDistribution']['lean_binary_sha256'] != COMPILER):
        errors.append({'role': 'original-receipt-conditions', 'module': module})
    log = EVIDENCE / 'inherited' / selected['origin'] / 'logs' / (module + '.log')
    check(log, receipt['log_sha256'], 'original-compiler-log')
    output_map = {}
    for original, expected in receipt['artifacts'].items():
        relative = artifact_relative(original)
        suffix = next((s for s in SUFFIXES if relative.endswith(s)), None)
        if suffix is None or relative[:-len(suffix)] != module.replace('.', '/'):
            errors.append({'role': 'unexpected-receipt-output', 'module': module, 'path': original})
        else:
            output_map[suffix] = expected
    if output_map != req['expected_artifacts'][module]:
        errors.append({'role': 'receipt-output-requirements-mismatch', 'module': module})
    for original, expected in receipt['source_and_imports_before'].items():
        try:
            relocated = original_input(original)
        except ValueError:
            errors.append({'role': 'unknown-input-path', 'module': module, 'path': original})
            continue
        if relocated is None:
            relative = artifact_relative(original)
            missing_inputs.setdefault(relative, {'expected': expected, 'consumers': []})['consumers'].append(module)
            continue
        key = str(relocated)
        if key in input_records and input_records[key] != expected:
            errors.append({'role': 'conflicting-original-inputs', 'path': key,
                           'expected': expected, 'other': input_records[key]})
        input_records[key] = expected
        check(relocated, expected, 'original-receipt-current-input')
    receipt_checks[module] = {'sha256': selected['receipt_sha256'], 'origin': selected['origin'],
                             'warningAsError': receipt.get('warningAsError'), 'exit_code': receipt['exit_code'],
                             'stable': receipt['stable'], 'log_sha256': receipt['log_sha256']}
    if i % 500 == 0:
        print('verified original receipt closure', i, flush=True)

env = os.environ.copy()
env['GIT_NO_LAZY_FETCH'] = '1'
env['GIT_OPTIONAL_LOCKS'] = '0'
package_records = {}
for package in json.loads((REPO / 'lake-manifest.json').read_bytes())['packages']:
    p = PACKAGES / package['name']
    head_run = subprocess.run(['git', '--no-optional-locks', 'rev-parse', 'HEAD'], cwd=p,
                              env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    status_run = subprocess.run(['git', '--no-optional-locks', 'status', '--porcelain', '--untracked-files=no'],
                                cwd=p, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    item = {'path': str(p), 'locked_revision': package['rev'], 'head': head_run.stdout.strip(),
            'head_exit_code': head_run.returncode, 'status_exit_code': status_run.returncode,
            'tracked_status': status_run.stdout, 'head_error': head_run.stderr, 'status_error': status_run.stderr}
    package_records[package['name']] = item
    if item['head'] != package['rev'] or head_run.returncode or status_run.returncode or status_run.stdout:
        errors.append({'role': 'package-revision-or-dirty-source', 'package': package['name'], **item})

remaining = []
for module, parts in req['expected_artifacts'].items():
    for suffix, expected in parts.items():
        relative = module.replace('.', '/') + suffix
        row = physical['artifacts'].get(relative)
        if row is None:
            remaining.append({'relative': relative, 'module': module, 'expected': expected})
        elif not check(row['path'], expected, 'full-selected-physical-body'):
            pass

result = {'schema': 'jain-0d075-recovered-source-abi-assessment/v1', 'compiler_invoked': False,
          'namespace_created': False, 'requirements_sha256': REQ_SHA,
          'external_inventory_sha256': req['external_metadata_sha256'], 'compiler_sha256': COMPILER,
          'repo': str(REPO), 'packages': package_records, 'source_checks': source_checks,
          'external_module_checks': external_checks, 'original_receipts': receipt_checks,
          'current_original_inputs': input_records, 'missing_original_inputs': missing_inputs,
          'remaining_physical_parts': remaining, 'matched_physical_parts': physical['artifacts'],
          'errors': errors, 'missing_paths': missing, 'unstable_paths': unstable,
          'verified_file_metadata': files, 'unique_file_objects_hashed': len(hashed),
          'bytes_hashed': sum(k[2] for k in hashed), 'seconds': time.time()-start,
          'acceptance': 'Read-only dependency feasibility; no owned-root or mathematical acceptance.'}
(BASE / 'source-abi-assessment.json').write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
print(json.dumps({'source_checks': len(source_checks), 'external_modules': len(external_checks),
                  'receipts': len(receipt_checks), 'current_original_inputs': len(input_records),
                  'remaining_parts': len(remaining), 'missing_inputs': len(missing_inputs),
                  'errors': len(errors), 'missing_paths': len(missing), 'unstable': len(unstable),
                  'seconds': result['seconds'], 'bytes_hashed': result['bytes_hashed']}, indent=2))
