#!/usr/bin/env python3
"""Independent read-only reconciliation; writes only explicit review evidence files.

This does not compile Lean, mutate build artifacts, or claim a clean dependency
replay. Current snapshots are distinguished from producer-time receipt guards.
"""
import base64
from collections import Counter
import datetime
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path('/workspace/scratch/84569d99bcc6/unit-vector-flows-lean')
CACHE = Path('/workspace/scratch/9171561f449d/unit-vector-flows-lean')
PRODUCERS = CACHE.parent / 'strict-receipts'
LEAN = CACHE.parent / 'lean-4.36.0-linux/bin/lean'
OUT = ROOT / '.lake/build/lib/lean'
SHARED = CACHE / '.lake/build/lib/lean'
SUFFIXES = ['.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig']
TARGETS = ['JainFirst.Pairwise.NativeCylindricalSelectedComparison' + suffix
           for suffix in ['Geometry', 'Boundary', 'Interfaces', 'Construction', 'Retained', 'Audit']]
manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
package_roots = [CACHE / '.lake/packages' / p['name'] for p in manifest['packages']]
search_paths = [OUT, SHARED] + [p / '.lake/build/lib/lean' for p in package_roots] + [LEAN.parent.parent / 'lib/lean']
hash_cache = {}


def sha(path):
    path = Path(path)
    if not path.is_file():
        return None
    st = path.stat()
    key = (str(path.resolve()), st.st_size, st.st_mtime_ns, st.st_ctime_ns)
    if key not in hash_cache:
        h = hashlib.sha256()
        with path.open('rb') as f:
            for block in iter(lambda: f.read(1024 * 1024), b''):
                h.update(block)
        hash_cache[key] = h.hexdigest()
    return hash_cache[key]


def rel(module, suffix):
    return Path(*module.split('.')).with_suffix(suffix)


def parts(path):
    return {suffix: sha(path.with_suffix(suffix)) for suffix in SUFFIXES}


def source(module):
    relative = rel(module, '.lean')
    return next((base / relative for base in [ROOT] + package_roots + [LEAN.parent.parent / 'src/lean']
                 if (base / relative).is_file()), None)


def artifact(module):
    relative = rel(module, '.olean')
    return next((base / relative for base in search_paths if (base / relative).is_file()), None)


def import_check(module, expected):
    src = source(module)
    obj = artifact(module)
    current = {'source': str(src) if src else None, 'source_sha256': sha(src) if src else None,
               'artifact': str(obj) if obj else None,
               'resolved_artifact': str(obj.resolve()) if obj else None,
               'artifact_sha256': parts(obj) if obj else None}
    errors = []
    if current['source_sha256'] != expected.get('source_sha256'):
        errors.append('source_sha256_mismatch')
    if current['artifact_sha256'] != expected.get('artifact_sha256'):
        errors.append('artifact_sha256_mismatch')
    return {'module': module, 'expected': expected, 'current': current, 'errors': errors}


def snapshot_check(record, module):
    errors = []
    after = record.get('after', {})
    if record.get('exit_code') != 0:
        errors.append('nonzero_or_missing_exit')
    if record.get('inputs_unchanged') is not True or record.get('before') != after:
        errors.append('producer_inputs_not_stable')
    src = source(module)
    if not src or after.get('source_sha256') != sha(src):
        errors.append('producer_source_mismatch')
    if after.get('config') != configs:
        errors.append('producer_config_mismatch')
    if record.get('real_compiler_sha256') != compiler_sha:
        errors.append('producer_compiler_mismatch')
    imports = [import_check(m, e) for m, e in after.get('imports', {}).items()]
    if any(row['errors'] for row in imports):
        errors.append('producer_direct_import_mismatch')
    return errors, imports


configs = {name: sha(ROOT / name) for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']}
compiler_sha = sha(LEAN)
shared_rows = []
producer_bytes = []
for obj in sorted(OUT.rglob('*.olean')):
    module = '.'.join(obj.relative_to(OUT).with_suffix('').parts)
    if not obj.is_symlink() or not (ROOT / rel(module, '.lean')).is_file():
        continue
    expected_artifact = SHARED / rel(module, '.olean')
    receipt = PRODUCERS / (module + '.json')
    errors = []
    if obj.resolve() != expected_artifact.resolve():
        errors.append('unexpected_shared_target')
    if not receipt.is_file():
        shared_rows.append({'module': module, 'errors': errors + ['producer_receipt_missing']})
        continue
    raw = receipt.read_bytes()
    record = json.loads(raw)
    more_errors, import_rows = snapshot_check(record, module)
    errors += more_errors
    if record.get('output_artifacts') != parts(obj):
        errors.append('producer_output_mismatch')
    log = PRODUCERS / (module + '.log')
    shared_rows.append({'module': module, 'source_sha256': sha(source(module)),
                        'producer_receipt': str(receipt), 'producer_receipt_sha256': sha(receipt),
                        'producer_log_sha256': sha(log), 'output_artifacts': parts(obj),
                        'direct_imports': import_rows, 'errors': errors})
    producer_bytes.append({'module': module, 'receipt_path': str(receipt),
                           'receipt_sha256': sha(receipt), 'receipt_base64': base64.b64encode(raw).decode(),
                           'log_sha256': sha(log),
                           'log_base64': base64.b64encode(log.read_bytes()).decode() if log.is_file() else None})

local_rows = []
for receipt in sorted(OUT.rglob('*.validation.json')):
    record = json.loads(receipt.read_text())
    module = record['module']
    obj = OUT / rel(module, '.olean')
    errors = []
    if obj.is_symlink() or not obj.parent.resolve().is_relative_to(OUT.resolve()):
        errors.append('local_output_not_owned')
    src = source(module)
    if src is None or record.get('source_sha256') != sha(src):
        errors.append('local_source_mismatch')
    for name, digest in record.get('artifacts', {}).items():
        if sha(obj.parent / name) != digest:
            errors.append('local_output_mismatch:' + name)
    if 'after' in record:
        more_errors, import_rows = snapshot_check(record, module)
        errors += more_errors
        if record.get('output_artifacts') != parts(obj):
            errors.append('guarded_local_output_mismatch')
        if sha(Path(record['compiler_log'])) != record.get('compiler_log_sha256'):
            errors.append('compiler_log_mismatch')
        classification = 'guarded_local_receipt'
    else:
        import_rows = []
        classification = 'legacy_local_source_and_output_snapshot_only'
    if module in TARGETS and (classification != 'guarded_local_receipt' or record.get('strict') is not True):
        errors.append('target_lacks_fresh_strict_guards')
    local_rows.append({'module': module, 'classification': classification,
                      'receipt': str(receipt), 'receipt_sha256': sha(receipt),
                      'source_sha256': sha(src) if src else None,
                      'strict': record.get('strict'), 'current_output_artifacts': parts(obj),
                      'direct_imports': import_rows, 'errors': errors})

symlinks = []
allowed = [SHARED.resolve()] + [(p / '.lake/build/lib/lean').resolve() for p in package_roots]
for path in sorted(OUT.rglob('*')):
    if not path.is_symlink():
        continue
    resolved = path.resolve()
    errors = []
    if not path.is_file():
        errors.append('broken_or_nonfile_link')
    if not any(resolved.is_relative_to(base) for base in allowed):
        errors.append('outside_expected_shared_artifacts')
    symlinks.append({'path': str(path.relative_to(OUT)), 'resolved': str(resolved), 'errors': errors})

target_rows = [r for r in local_rows if r['module'] in TARGETS]
missing_targets = sorted(set(TARGETS) - {r['module'] for r in target_rows})
summary = {'linked_project_modules': len(shared_rows), 'producer_receipt_matches': sum(not r['errors'] for r in shared_rows),
           'local_receipt_classes': dict(Counter(r['classification'] for r in local_rows)),
           'local_receipt_mismatches': sum(bool(r['errors']) for r in local_rows),
           'artifact_symlinks': len(symlinks), 'symlink_mismatches': sum(bool(r['errors']) for r in symlinks),
           'strict_new_targets': len(target_rows), 'missing_targets': missing_targets,
           'target_mismatches': sum(bool(r['errors']) for r in target_rows)}
report = {'review': 'Independent current snapshot reconciliation against producer-time receipts; no clean dependency replay claimed.',
          'timestamp_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'reviewer_script_sha256': sha(Path(__file__)), 'validator_sha256': sha(ROOT.parent / 'validate_lean.py'),
          'compiler_sha256': compiler_sha, 'config': configs, 'summary': summary,
          'shared_project_receipts': shared_rows, 'local_receipts': local_rows,
          'artifact_symlinks': symlinks, 'strict_new_target_receipts': target_rows}
destination = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT.parent / 'selected-comparison-final-provenance'
destination.mkdir(parents=True, exist_ok=True)
raw = json.dumps(report, ensure_ascii=False, indent=2).encode() + b'\n'
(destination / 'review-provenance-final.json.gz').write_bytes(gzip.compress(raw, mtime=0))
archived = b''.join(json.dumps(row, ensure_ascii=False, sort_keys=True).encode()+b'\n' for row in producer_bytes)
(destination / 'review-producer-receipts-final.jsonl.gz').write_bytes(gzip.compress(archived, mtime=0))
summary['files'] = {p.name: sha(p) for p in sorted(destination.iterdir()) if p.is_file()}
print(json.dumps(summary, indent=2))
if any(r['errors'] for r in shared_rows + local_rows + symlinks) or missing_targets or len(target_rows) != 6:
    print(json.dumps({'errors': [{'module_or_path': r.get('module', r.get('path')), 'errors': r['errors']}
                                  for r in shared_rows + local_rows + symlinks if r['errors']]}, indent=2))
    raise SystemExit(1)
