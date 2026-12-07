#!/usr/bin/env python3
"""Export exact audit-import provenance after all authors finish strict checks.

This consumes Lean's actual module inventory, not a regular-expression import
closure. It distinguishes dependency cache reuse from fresh project receipts.
It does not change sources, compiled artifacts, or existing receipts.
"""
import argparse
import collections
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

BASE = Path('/workspace/scratch/9171561f449d')
REPO = BASE / 'unit-vector-flows-lean'
TOOLCHAIN = BASE / 'lean-4.36.0-linux'
RECEIPTS = BASE / 'strict-receipts'
PARTS = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
SHA_CACHE = {}
OWNED = [
    'JainFirst.Floer.CompactControlledSquareHomotopy',
    'JainFirst.Floer.CompactControlledEmbeddedRetracts',
    'JainFirst.Floer.CompactControlledAudit',
    'JainFirst.Floer.ConfinedFiniteStripSewnClass',
    'JainFirst.Floer.ConfinedFiniteStripPhysicalSewnClass',
    'JainFirst.Floer.ConfinedFiniteStripAudit',
    *['JainFirst.Pairwise.NativeCylindricalBroken' + suffix for suffix in [
        'Necks', 'Classes', 'NoConcentration', 'Weights', 'Retained',
        'CharactersBackground', 'CharactersTrace', 'CharactersUpper',
        'CharactersRemaining', 'Characters', 'CharactersRetained', 'Audit']],
]


def sha(path):
    path = Path(path)
    if not path.is_file():
        return None
    st = path.stat()
    key = (str(path), st.st_size, st.st_mtime_ns, st.st_ino)
    if key in SHA_CACHE:
        return SHA_CACHE[key]
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(data)
    value = h.hexdigest()
    SHA_CACHE[key] = value
    return value


def parts(path):
    return {suffix: sha(str(path.with_suffix('')) + suffix) for suffix in PARTS}


def git(*args, cwd=REPO):
    return subprocess.check_output(['git', *args], cwd=cwd, text=True).strip()


def compact(value):
    return json.dumps(value, separators=(',', ':'), sort_keys=True)


parser = argparse.ArgumentParser()
parser.add_argument('--closure', type=Path, default=BASE / 'exact-module-closure.json')
parser.add_argument('--helper', type=Path, default=BASE / 'ClosureInventory.lean')
parser.add_argument('--out', type=Path, required=True)
args = parser.parse_args()
assert not args.out.exists(), 'Refuse to replace an earlier evidence export'
closure = json.loads(args.closure.read_text())
modules = sorted(set(closure['modules']))
module_set = set(modules)
assert all(module in modules for module in OWNED), 'An owned root is absent from the actual Lean inventory'
manifest = json.loads((REPO / 'lake-manifest.json').read_text())
pins = {package['name']: package['rev'] for package in manifest['packages']}
source_roots = [('project', REPO)] + [
    (name, REPO / '.lake/packages' / name) for name in sorted(pins)
] + [('toolchain', TOOLCHAIN / 'src/lean'), ('toolchain', TOOLCHAIN / 'src/lean/lake')]
output_roots = [('project', REPO / '.lake/build/lib/lean')] + [
    (name, REPO / '.lake/packages' / name / '.lake/build/lib/lean') for name in sorted(pins)
] + [('toolchain', TOOLCHAIN / 'lib/lean')]
current_config = {name: sha(REPO / name) for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']}
compiler_hash = sha(TOOLCHAIN / 'bin/lean')
package_states = {}
for name, revision in pins.items():
    package = REPO / '.lake/packages' / name
    package_states[name] = {
        'required_revision': revision,
        'actual_revision': git('rev-parse', 'HEAD', cwd=package),
        'tracked_changes': git('status', '--porcelain', '--untracked-files=no', cwd=package),
    }
    assert package_states[name]['actual_revision'] == revision, name + ': wrong package revision'
    assert not package_states[name]['tracked_changes'], name + ': modified pinned package source'

records = []
postflight = []
separate_output_replays = []
source_missing = []
project_missing_parts = []
receipt_counts = collections.Counter()
project_import_edges_checked = 0
project_import_dependencies_missing = set()
for module in modules:
    relative = Path(module.replace('.', '/'))
    source = next(((origin, root / relative.with_suffix('.lean')) for origin, root in source_roots
                   if (root / relative.with_suffix('.lean')).is_file()), None)
    output = next(((origin, root / relative.with_suffix('.olean')) for origin, root in output_roots
                   if (root / relative.with_suffix('.olean')).is_file()), None)
    row = {'module': module}
    if source:
        row.update(origin=source[0], source_sha256=sha(source[1]))
    else:
        row.update(origin=None, source_sha256=None)
        source_missing.append(module)
    row['parts_sha256'] = list(parts(output[1]).values()) if output else [None] * len(PARTS)
    if module.startswith('JainFirst.'):
        issues = []
        if not all(row['parts_sha256']):
            project_missing_parts.append(module)
            issues.append('missing_project_output_part')
        receipt_path = RECEIPTS / (module + '.json')
        if receipt_path.is_file():
            receipt = json.loads(receipt_path.read_text())
            row['receipt_sha256'] = sha(receipt_path)
            row['project_imports'] = sorted(imported for imported in receipt['before']['imports'] if imported.startswith('JainFirst.'))
            row['log_sha256'] = sha(RECEIPTS / (module + '.log'))
            row['setup_input_sha256'] = receipt.get('setup_input_sha256')
            if receipt['exit_code'] != 0 or not receipt['inputs_unchanged']:
                issues.append('unsuccessful_strict_receipt')
            if receipt['real_compiler_sha256'] != compiler_hash:
                issues.append('compiler_changed')
            if receipt['before']['source_sha256'] != row['source_sha256']:
                issues.append('source_changed')
            if receipt['before']['config'] != current_config:
                issues.append('configuration_changed')
            if receipt['output_artifacts'] != (parts(output[1]) if output else None):
                issues.append('output_changed')
            command = receipt['command']
            receipt_output = None
            for index, value in enumerate(command[:-1]):
                if value == '-o':
                    receipt_output = Path(command[index + 1])
            if receipt_output is not None and not receipt_output.is_absolute():
                receipt_output = REPO / receipt_output
            if output and receipt_output is not None and receipt_output != output[1]:
                separate_output_replays.append({
                    'module': module,
                    'fresh_strict_replay_output': str(receipt_output),
                    'installed_output': str(output[1]),
                    'all_six_parts_equal': receipt['output_artifacts'] == parts(output[1]),
                    'installed_outputs_preserved': True,
                })
            if not all(flag in command for flag in ['-j1', '-M4096', '-DwarningAsError=true']):
                issues.append('strict_flags_missing')
            for imported, binding in receipt['before']['imports'].items():
                if imported.startswith('JainFirst.'):
                    project_import_edges_checked += 1
                    if imported not in module_set:
                        project_import_dependencies_missing.add(imported)
                        issues.append('project_import_missing_from_inventory:' + imported)
                actual_source_hash = sha(binding['source']) if binding['source'] else None
                if actual_source_hash != binding['source_sha256']:
                    issues.append('direct_source_changed:' + imported)
                actual_parts = parts(Path(binding['artifact'])) if binding['artifact'] else None
                if actual_parts != binding['artifact_sha256']:
                    issues.append('direct_artifacts_changed:' + imported)
            row['strict_status'] = 'current_fresh_pass' if not issues else 'postflight_mismatch'
        else:
            row['strict_status'] = 'no_strict_receipt'
            issues.append('no_strict_receipt')
        receipt_counts[row['strict_status']] += 1
        if issues:
            postflight.append({'module': module, 'issues': issues})
    records.append(row)

args.out.mkdir(parents=True)
tooling_dir = args.out / 'verification-tools'
tooling_dir.mkdir()
tooling_hashes = {}
for name in ['strict_lean.py', 'export_strict_evidence.py', 'ClosureInventory.lean']:
    source = args.helper if name == 'ClosureInventory.lean' else BASE / name
    target_name = name + '.txt' if name.endswith('.lean') else name
    shutil.copy2(source, tooling_dir / target_name)
    tooling_hashes[target_name] = sha(source)
inventory_data = ('\n'.join(compact(row) for row in records) + '\n').encode()
inventory_path = args.out / 'exact-import-inventory.jsonl.gz'
inventory_path.write_bytes(gzip.compress(inventory_data, mtime=0))
shutil.copy2(args.closure, args.out / 'exact-module-closure.json')
own_dir = args.out / 'owned-strict-checks'
own_dir.mkdir()
for module in OWNED:
    for extension in ['json', 'log']:
        source = RECEIPTS / (module + '.' + extension)
        if source.is_file():
            shutil.copy2(source, own_dir / source.name)
if separate_output_replays:
    replay_dir = args.out / 'separate-output-strict-replays'
    replay_dir.mkdir()
    for row in separate_output_replays:
        for extension in ['json', 'log']:
            source = RECEIPTS / (row['module'] + '.' + extension)
            shutil.copy2(source, replay_dir / source.name)
        setup_archive = BASE / 'strict-setups' / (row['module'] + '.setup.json.gz')
        if setup_archive.is_file():
            shutil.copy2(setup_archive, replay_dir / setup_archive.name)
    for name in ['bootstrap-replay-comparison.json', 'bootstrap-setup-replay-comparison.json']:
        shutil.copy2(BASE / name, replay_dir / name)
    shutil.copytree(BASE / 'bootstrap-replay/direct-checks', replay_dir / 'earlier-direct-invocation')
origin_counts = collections.Counter(row['origin'] for row in records)
summary = {
    'scope': closure['method'],
    'private_compilation_imports': closure.get('private_compilation_imports', []),
    'evidence_boundary': 'New-root receipts/logs are retained verbatim. Ancestor receipts are represented by SHA256 and checked against current sources, configurations, direct imported parts, and outputs. Mathlib and TauCeti dependency artifacts were restored from official caches for exact pinned revisions; this export does not claim fresh source compilation of cached dependencies.',
    'checkout_head_at_postflight': git('rev-parse', 'HEAD'),
    'source_binding': 'Exact current working-tree source hashes in the import inventory; checkout HEAD is informational and source equality is checked separately rather than inferred from the commit identifier',
    'toolchain': (REPO / 'lean-toolchain').read_text().strip(),
    'real_compiler_sha256': compiler_hash,
    'toolchain_runtime_sha256': {
        name: sha(TOOLCHAIN / 'lib/lean' / name)
        for name in ['libInit_shared.so', 'libleanshared.so', 'libleanshared_1.so', 'libleanshared_2.so']},
    'config_sha256': current_config,
    'package_states': package_states,
    'verification_tool_sha256': tooling_hashes,
    'audit_roots': closure['roots'],
    'owned_roots': OWNED,
    'module_count': len(modules),
    'origin_counts': dict(origin_counts),
    'project_strict_status_counts': dict(receipt_counts),
    'project_import_edges_checked': project_import_edges_checked,
    'project_import_dependencies_missing': sorted(project_import_dependencies_missing),
    'project_import_edge_closure_pass': not project_import_dependencies_missing,
    'total_distinct_successful_project_receipts_in_session': sum(
        record['exit_code'] == 0 and record['inputs_unchanged']
        for path in RECEIPTS.glob('*.json')
        for record in [json.loads(path.read_text())]),
    'source_missing': source_missing,
    'project_missing_parts': project_missing_parts,
    'postflight_mismatches': postflight,
    'separate_output_replays': separate_output_replays,
    'parts_order': list(PARTS),
    'inventory_uncompressed_sha256': hashlib.sha256(inventory_data).hexdigest(),
    'inventory_gzip_sha256': sha(inventory_path),
    'closure_sha256': sha(args.closure),
    'postflight_pass': not source_missing and not project_missing_parts and not postflight,
}
(args.out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps({key: summary[key] for key in [
    'module_count', 'origin_counts', 'project_strict_status_counts', 'source_missing',
    'project_missing_parts', 'postflight_mismatches', 'postflight_pass']}, indent=2))
