"""Independent readable-publication integrity and scope check; not proof acceptance."""
from collections import Counter
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import subprocess

repo = Path('/home/agent/jain-268b/repo')
base = repo / 'docs/validation/continuation-limit-uniqueness-268b/restart-text-1796856737622873427'
out = Path('/home/agent/jain-268b/review/restart/text-progress-review.json')
sha = lambda b: hashlib.sha256(b).hexdigest()
manifest_bytes = (base / 'manifest.json').read_bytes()
assert sha(manifest_bytes) == '023ed9a34d5d2df5eba4d3a3d50c3b7b0facd1e88c3e9b66417bb7618078d52d'
manifest = json.loads(manifest_bytes)
assert manifest['acceptance'] == 'none' and manifest['status'] == 'readable-progress-only'
assert not manifest['binary_files_included'] and not manifest['encoded_payloads_included']
assert manifest['required_final_scope'] == {'audit_roots': 1, 'implementation_roots': 7, 'owned_total': 8}
files = manifest['files']
assert {str(p.relative_to(base)) for p in base.rglob('*') if p.is_file()} == set(files) | {'manifest.json'}
sources_checked = 0
total_bytes = len(manifest_bytes)
for name, entry in files.items():
    relative = PurePosixPath(name)
    assert str(relative) == name and not relative.is_absolute() and '..' not in relative.parts
    assert relative.suffix in {'.md', '.py', '.log', '.json', '.lean'}
    path = base / name
    assert path.is_file() and not path.is_symlink()
    raw = path.read_bytes()
    text = raw.decode('utf-8')
    assert '\0' not in text
    assert len(raw) == entry['bytes'] and sha(raw) == entry['sha256']
    assert not any(len(line) > 5000 and re.fullmatch(r'[A-Za-z0-9+/=]+', line) for line in text.splitlines())
    if path.suffix == '.json':
        json.loads(text)
    if 'source' in entry:
        assert Path(entry['source']).read_bytes() == raw
        sources_checked += 1
    else:
        assert entry.get('kind') == ('scope-explanation' if name == 'README.md' else 'readable-derived-summary')
    if name.startswith('helpers/'):
        assert path.stem == sha(raw)
    total_bytes += len(raw)
print('Readable file bytes and source copies verified.', flush=True)

readme = (base / 'README.md').read_text()
assert 'must supply its own original complete receipts and output bytes' in readme
assert 'no partial archive tree was committed' in readme
assert 'full local runtime, external and six-facet qualification inventories' in readme
assert 'not duplicated' in readme
assert 'has not been committed' in (base / 'reviews/progress-packet-review.md').read_text()
selection = json.loads((base / 'progress-records.json').read_text())
assert selection['acceptance'] == 'none-progress-only'
status_counts = Counter()
record_rows = []
latest_passed = {}
for item in selection['records']:
    prefix = 'runs/' + item['run'] + '/'
    method = json.loads((base / prefix / 'method.json').read_text())
    completion = json.loads((base / prefix / 'completion.json').read_text())
    receipt_raw = (base / prefix / 'run/strict-results.json').read_bytes()
    rows = json.loads(receipt_raw)['records']
    assert len(rows) == 1
    row = rows[0]
    assert row['module'] == method['module'] == item['module']
    assert row['status'] == item['status']
    assert row['source_sha256'] == method['source_sha256'] == item['source_sha256']
    assert method['source_commit'] == item['recorded_head']
    assert method['source_matches_head'] == item['source_matches_head']
    assert completion['strict_results_sha256'] == sha(receipt_raw)
    assert completion['acceptance'] == 'none' and row['exit_code'] == completion['exit_code']
    assert method['acceptance'].startswith('none')
    assert files['helpers/' + method['driver_sha256'] + '.py']['sha256'] == method['driver_sha256']
    log_path = prefix + 'lean.log'
    assert files[log_path]['source'].endswith('/run/logs/' + row['module'] + '.log')
    assert files[log_path]['sha256'] == row['log_sha256']
    source_path = prefix + 'source.lean'
    if source_path in files:
        assert files[source_path]['sha256'] == row['source_sha256']
    else:
        assert item['source_matches_head'] is True
    published = subprocess.check_output(['git', 'show', method['source_commit'] + ':' + row['module'].replace('.', '/') + '.lean'], cwd=repo)
    assert (sha(published) == row['source_sha256']) == method['source_matches_head']
    if item['scope'] == 'qualified-direct-diagnostic':
        assert method['common_function'] == 'none-direct-provisional-diagnostic'
        assert row['acceptance'] == 'none-provisional-owned-diagnostic'
    else:
        assert item['scope'] == 'common-one-root-progress'
        assert method['common_function'].endswith('_strict_check_seeded')
    status_counts[(item['scope'], row['status'])] += 1
    record_rows.append({'run': item['run'], 'module': row['module'], 'status': row['status'],
                        'exit_code': row['exit_code'], 'scope': item['scope'], 'source_sha256': row['source_sha256']})
    if row['status'] == 'passed':
        assert row['exit_code'] == 0
        latest_passed[row['module']] = row['source_sha256']
print('Progress record and source associations verified.', flush=True)

qualification_file = Path('/home/agent/jain-268b/build-restart/qualified-complete/qualification.json')
with qualification_file.open('rb') as stream:
    qualification_sha = hashlib.file_digest(stream, 'sha256').hexdigest()
project = json.loads((base / 'qualified-project-inventory.json').read_text())
assert project['full_qualification_sha256'] == qualification_sha
# The qualification is 29 MB. Parse its pretty-printed module rows one at a
# time, retaining only the 166 project records and never allocating the full
# 67,318-path inventory a second time in a memory-constrained executor.
expected_project = {}
module_rows = 0
with qualification_file.open() as stream:
    for line in stream:
        if line == '  "modules": {\n':
            break
    else:
        raise AssertionError('missing qualification module table')
    for line in stream:
        if line == '  },\n':
            break
        assert line.startswith('    "') and line.endswith(': {\n')
        name = json.loads(line[:line.index(':')].strip())
        block = ['{\n']
        for line in stream:
            if line in ('    },\n', '    }\n'):
                block.append('}\n')
                break
            block.append(line)
        else:
            raise AssertionError('unclosed qualification module row')
        row = json.loads(''.join(block))
        module_rows += 1
        if row['kind'] == 'source-compatible-39a2-project-dependency':
            assert name not in expected_project
            expected_project[name] = {
                'source_sha256': row['source_sha256'], 'imports': row['imports'],
                'facets': {suffix: entry['sha256'] for suffix, entry in row['outputs'].items()}}
    else:
        raise AssertionError('unclosed qualification module table')
assert module_rows == 7013
assert project['project_modules'] == expected_project and len(expected_project) == 166
remote = json.loads(Path('/home/agent/jain-268b/review/restart/remote-2cd931f3-source-review.json').read_text())
for row in remote['files']:
    if row['module'] != 'Audit':
        assert latest_passed['JainFirst.Unconditional.ContinuationLimitUniqueness.' + row['module']] == row['sha256']
audit = next(row for row in record_rows if row['module'].endswith('.Audit'))
assert audit['status'] == 'failed' and audit['exit_code'] == -9
assert (base / 'manifest.json').read_bytes() == manifest_bytes
result = {
    'schema': '268b-independent-readable-progress-review-v1',
    'status': 'readable-publication-integrity-and-scope-GO',
    'mathematical_acceptance': False,
    'manifest_sha256': sha(manifest_bytes), 'indexed_files': len(files),
    'total_files_with_manifest': len(files) + 1, 'total_bytes_with_manifest': total_bytes,
    'exact_original_text_files_checked': sources_checked,
    'derived_project_rows_checked': len(expected_project),
    'records': record_rows,
    'scope_counts': [{'scope': scope, 'status': status, 'count': count} for (scope, status), count in status_counts.items()],
    'all_seven_current_implementation_hashes_have_successful_diagnostics': True,
    'local_audit_result': 'signal9; no acceptance',
    'scope': 'Readable records only. Binary outputs and complete raw inventory bodies are deliberately absent; original hosted artifact URLs and digests remain the separate provider references. Final integrated fresh common gate and exhaustive actual Audit remain pending.'
}
out.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'records'}, indent=2))
