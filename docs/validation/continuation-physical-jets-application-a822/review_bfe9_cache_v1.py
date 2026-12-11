"""Independent read-only reproduction of the bfe9 donor qualification review."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zipfile

BASE = Path('/home/agent/jain-a822')
REPO = BASE / 'repo'
RUN = BASE / 'build/1796831794720206888'
EXTRACTED = BASE / 'cache-bfe9'
PRODUCER = EXTRACTED / 'runs/1796817890941474070'
ARCHIVE = BASE / 'cache-bfe9-proof.zip'
PACKAGES = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages')
SUFFIXES = ('.olean', '.olean.server', '.olean.private', '.ir.sig', '.ir', '.ilean')
MODULES = ['JainFirst.Unconditional.ContinuationSmoothRecovery.Ends',
           'JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces']


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


qualification = json.loads((RUN / 'qualification.json').read_text())
source = json.loads((EXTRACTED / 'verification-provenance/source.json').read_text())
toolchain = json.loads((EXTRACTED / 'verification-provenance/toolchain-and-packages.json').read_text())
assert sha(ARCHIVE) == qualification['bfe9_archive_sha256'] == '5a08fa4a5a38953bae73e58fb1b4ac928fa3fc8927b774d2d6bce2d320ed7890'
assert source['inputs_unchanged'] is True
assert source['source_sha256_before'] == source['source_sha256_after']
records = {record['module']: record for record in json.loads((PRODUCER / 'strict-results.json').read_text())['records']
           if record['module'] in MODULES}
zip_entries = ['verification-provenance/source.json', 'verification-provenance/toolchain-and-packages.json',
               'runs/1796817890941474070/summary.json', 'runs/1796817890941474070/plan.json',
               'runs/1796817890941474070/strict-results.json']
for module in MODULES:
    zip_entries.append('runs/1796817890941474070/logs/' + module + '.log')
    zip_entries.extend('runs/1796817890941474070/strict/' + module.replace('.', '/') + suffix for suffix in SUFFIXES)
zip_bindings = {}
with zipfile.ZipFile(ARCHIVE) as archive:
    for relative in zip_entries:
        expected = hashlib.sha256(archive.read(relative)).hexdigest()
        actual = sha(EXTRACTED / relative)
        assert actual == expected, relative
        zip_bindings[relative] = actual

sources = {}


def source_closure(module):
    visited = set()

    def visit(dependency):
        if dependency in visited:
            return
        visited.add(dependency)
        relative = dependency.replace('.', '/') + '.lean'
        path = REPO / relative
        sources[dependency] = sha(path)
        assert source['source_sha256_before'].get(relative) == sources[dependency], dependency
        assert qualification['all_project_sources_sha256'].get(dependency) == sources[dependency], dependency
        for child in re.findall(r'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)', path.read_text()):
            if child.startswith('JainFirst.'):
                visit(child)

    visit(module)
    return sorted(visited)


closures = {module: source_closure(module) for module in MODULES}
for module in MODULES:
    record = records[module]
    assert record['status'] == 'passed' and record['exit_code'] == 0 and record['inputs_stable'] is True
    assert record['compiler_sha256'] == qualification['compiler_sha256']
    assert record['source_sha256'] == sources[module]
    for relative, expected in record['outputs_sha256'].items():
        assert sha(PRODUCER / relative) == expected
        assert sha(RUN / relative) == expected
    assert sha(PRODUCER / 'logs' / (module + '.log')) == record['log_sha256']

compiler = Path(qualification['environment']['JAIN_REAL_LEAN'])
assert sha(compiler) == qualification['compiler_sha256'] == toolchain['compiler_sha256']
configs = {}
for config in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'tools/lean/ci.py', 'tools/lean/lean_gate.py'):
    configs[config] = sha(REPO / config)
    assert configs[config] == source['source_sha256_before'][config]
package_revisions = {}
for package in json.loads((REPO / 'lake-manifest.json').read_text())['packages']:
    revision = subprocess.check_output(['git', '-C', str(PACKAGES / package['name']), 'rev-parse', 'HEAD'], text=True).strip()
    assert revision == package['rev'] == toolchain['packages'][package['name']]['source_revision'] == qualification['package_revisions'][package['name']]
    package_revisions[package['name']] = revision

payloads = {}
payload_occurrences = 0
for module, record in records.items():
    for original, expected in record['imports_sha256'].items():
        if original.endswith(('.hash', '.trace')):
            continue
        payload_occurrences += 1
        if '/.lake/packages/' in original:
            local = PACKAGES / original.split('/.lake/packages/', 1)[1]
        elif '/strict/JainFirst/' in original:
            local = RUN / 'strict/JainFirst' / original.split('/strict/JainFirst/', 1)[1]
        elif '/.lake/build/lib/lean/' in original:
            local = RUN / 'strict' / original.split('/.lake/build/lib/lean/', 1)[1]
        elif '/lib/lean/' in original:
            local = compiler.parent.parent / 'lib/lean' / original.split('/lib/lean/', 1)[1]
        else:
            raise AssertionError(original)
        assert original.endswith(SUFFIXES), original
        assert sha(local) == expected, (original, local)
        payloads[original] = {'sha256': expected, 'local_path': str(local)}

metadata = qualification['bfe9_producer_lake_metadata']
counts = {'matching': 0, 'missing': 0, 'differing': 0}
for original, item in metadata.items():
    assert any(original in record['imports_sha256'] and record['imports_sha256'][original] == item['producer_sha256'] for record in records.values())
    local = Path(item['local_path'])
    actual = sha(local) if local.is_file() else None
    assert actual == item['local_sha256'], original
    counts['missing' if actual is None else 'matching' if actual == item['producer_sha256'] else 'differing'] += 1
    assert item['installed_in_private_Lean_namespace'] is False
    if '/strict/JainFirst/' in original:
        assert not (RUN / 'strict/JainFirst' / original.split('/strict/JainFirst/', 1)[1]).exists()
reader_sources = {path: sha(path) for path in qualification['bfe9_direct_Lean_reader_sources_sha256']}
assert reader_sources == qualification['bfe9_direct_Lean_reader_sources_sha256']

review = {
    'schema_version': 1,
    'reviewer': '/root/paper_contract',
    'verdict': 'accepted_direct_Lean_cache_payload_qualification_only',
    'reviewed_run': str(RUN),
    'compiler_or_blueprint_acceptance': False,
    'donor_archive_sha256': sha(ARCHIVE),
    'donor_producer_run_id': source['producer_run_id'],
    'donor_proof_commit': source['proof_commit'],
    'evidence_sha256': {str(path): sha(path) for path in [RUN / 'qualification.json', RUN / 'driver.py', ARCHIVE,
        EXTRACTED / 'extraction.json', REPO / 'tools/lean/ci.py', REPO / 'docs/build-cache.md', Path(__file__)]},
    'zip_to_extraction_byte_binding': zip_bindings,
    'donor_modules': {module: {
        'current_source_closure_count': len(closures[module]),
        'current_source_closure_sha256': {dependency: sources[dependency] for dependency in closures[module]},
        'producer_status': records[module]['status'],
        'producer_inputs_stable': records[module]['inputs_stable'],
        'outputs_sha256': records[module]['outputs_sha256'],
    } for module in MODULES},
    'compiler_sha256': sha(compiler),
    'config_sha256': configs,
    'package_revisions': package_revisions,
    'actual_import_payload_occurrences': payload_occurrences,
    'actual_import_payloads': payloads,
    'reader_sources_sha256': reader_sources,
    'lake_metadata_counts': counts,
    'lake_metadata': metadata,
    'entire_producer_import_inventory_identical': False,
    'common_checker_modified': False,
    'payload_freshness_boundary': 'Unchanged donor dependencies only; all requested application roots remain fresh. This review does not certify fresh compile success or mathematical acceptance.',
    'qualification_rationale': [
        'The unchanged ci.py uses module-stem.* and therefore records Lake metadata beyond the compiler import payload.',
        'Installed Lean import loader reads .olean, .olean.server, .olean.private, .ir.sig and .ir; .ilean is additionally pinned.',
        'Lake .hash stores cached output hashes; .trace feeds Lake build scheduling; this run invokes direct Lean through the unchanged strict checker.',
        'All relevant payload bytes, source closure, compiler, config and package revisions were independently checked; donor evidence and objects/logs were compared directly to entries in the digest-verified ZIP.',
        'All 14 Lake metadata records remain visible with producer and local hashes. No missing/differing metadata was copied or treated as identical.',
        'Qualification concerns cache reuse only and leaves fresh proofs, exhaustive axiom audit and independent original-contract acceptance pending.',
    ],
}
destination = BASE / 'review/bfe9-cache-qualification-review-v1.json'
destination.write_text(json.dumps(review, indent=2, sort_keys=True) + '\n')
print(json.dumps({'verdict': review['verdict'], 'review': str(destination), 'zip_bound_entries': len(zip_bindings),
    'closures': {module: len(closure) for module, closure in closures.items()}, 'payload_occurrences': payload_occurrences,
    'unique_payloads': len(payloads), 'metadata_counts': counts, 'qualification_sha256': sha(RUN / 'qualification.json'),
    'driver_sha256': sha(RUN / 'driver.py')}, indent=2))
