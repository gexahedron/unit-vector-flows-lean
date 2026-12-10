"""Rehash an original project cache into a separate, diagnostic-only profile.

This program does not invoke Lean, create links, or change any existing cache.
The immutable archive inventory supplies the original receipt and file hashes.
Every candidate is checked against the exact current source and all original
inputs. Only a dependency-closed set can be listed as qualified.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

RUNTIME = Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9')
REPO = RUNTIME / 'repo'
STATE = RUNTIME / 'validation-expanded'
OLD = Path('/workspace/scratch/c70ead4e90cf/lean-build')
PRIOR = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap')
ORIGINAL = OLD / 'historical-actual-sewing'
RECOVERED = Path('/workspace/library-files/jain-0b33-historical-cache-1yex9af3/restored')
INVENTORY = OLD / 'endpoint-inventory.json'
INVENTORY_SHA = '5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216'
COMPILER = RUNTIME / 'toolchain/bin/lean'
COMPILER_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
CONFIGS = ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')
HASHES: dict = {}
EXPECTATIONS: dict[str, str] = {}


def sha(path):
    path = Path(path)
    stat = path.stat()
    key = (str(path), stat.st_dev, stat.st_ino, stat.st_size,
           stat.st_mtime_ns, stat.st_ctime_ns)
    if key not in HASHES:
        with path.open('rb') as stream:
            HASHES[key] = hashlib.file_digest(stream, 'sha256').hexdigest()
    return HASHES[key]


def require(test, *message):
    if not test:
        raise ValueError(message)


def expect(path, digest, label):
    path = Path(path)
    require(path.is_file(), label, 'missing file', str(path))
    require(sha(path) == digest, label, 'hash mismatch', str(path), digest, sha(path))
    require(str(path) not in EXPECTATIONS or EXPECTATIONS[str(path)] == digest,
            label, 'inconsistent original dependency bytes', str(path))
    EXPECTATIONS[str(path)] = digest


def imports(path):
    return re.findall(r'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)',
                      path.read_text())


def source(module):
    return REPO / (module.replace('.', '/') + '.lean')


def historical_path(archive_path):
    relative = Path(archive_path)
    require(not relative.is_absolute() and '..' not in relative.parts,
            'unsafe historical path', archive_path)
    options = [base / relative for base in (ORIGINAL, RECOVERED)]
    found = [path for path in options if path.is_file()]
    require(found, 'no original artifact available', archive_path)
    if len(found) > 1:
        require(sha(found[0]) == sha(found[1]), 'original namespaces conflict', archive_path)
    return found[0]


def relative(path):
    pieces = path.split('/unit-vector-flows-lean/', 1)
    require(len(pieces) == 2, 'unexpected original input path', path)
    result = Path(pieces[1])
    require(not result.is_absolute() and '..' not in result.parts,
            'unsafe original input', path)
    return result


def map_input(path):
    rel = relative(path)
    if rel.as_posix().startswith('.lake/build/lib/lean/JainFirst/'):
        return historical_path('unit-vector-flows-lean/' + rel.as_posix())
    if rel.as_posix().startswith('.lake/packages/'):
        return PRIOR / rel
    return REPO / rel


def check_archive_file(path, name, inventory):
    row = inventory['files'][name]
    expect(path, row['sha256'], name)
    require(path.stat().st_size == row['bytes'], 'archive file size differs', name)


def qualify(module, inventory):
    original = inventory['accepted_modules'][module]
    receipt = historical_path(original['receipt'])
    check_archive_file(receipt, original['receipt'], inventory)
    record = json.loads(receipt.read_text())
    require(record['module'] == module and record['stable'] is True
            and record['exit_code'] == 0, 'producer did not pass stably', module)
    require(record['source_and_imports_before'] == record['source_and_imports_after']
            == original['source_and_imports'], 'producer source/input binding differs', module)
    require(record['compilerDistribution']['lean_binary_sha256'] == COMPILER_SHA
            and record['compilerDistribution']['release'] == 'v4.36.0',
            'producer compiler differs', module)
    require(record['all_six_artifacts'] is True and len(record['artifacts']) == 6,
            'incomplete producer outputs', module)
    require(record['packageOptions'] == [] and record['packageConfiguration'] == {},
            'unsupported original package options', module)
    original_inputs = {relative(path).as_posix(): digest
                       for path, digest in record['source_and_imports_before'].items()}
    require(module.replace('.', '/') + '.lean' in original_inputs,
            'own source absent from original receipt', module)
    require(all(config in original_inputs for config in CONFIGS),
            'configuration absent from original receipt', module)
    for path, digest in record['source_and_imports_before'].items():
        expect(map_input(path), digest, module + ':input')
    prefix = '.lake/build/lib/lean/' + module.replace('.', '/')
    require({relative(path).as_posix() for path in record['artifacts']}
            == {prefix + suffix for suffix in SUFFIXES},
            'unexpected original artifact set', module)
    outputs = {}
    for path, digest in record['artifacts'].items():
        actual = map_input(path)
        archive_name = 'unit-vector-flows-lean/' + relative(path).as_posix()
        check_archive_file(actual, archive_name, inventory)
        expect(actual, digest, module + ':output')
        outputs[str(actual)] = digest
    log_name = 'build/logs/' + module + '.log'
    log = historical_path(log_name)
    check_archive_file(log, log_name, inventory)
    expect(log, record['log_sha256'], module + ':log')
    dependencies = [dep for dep in imports(source(module)) if dep.startswith('JainFirst.')]
    for dep in dependencies:
        require(dep in inventory['accepted_modules'],
                'dependency lacks original receipt', module, dep)
        require(dep.replace('.', '/') + '.lean' in original_inputs,
                'dependency source absent from original receipt', module, dep)
        for suffix in SUFFIXES:
            require('.lake/build/lib/lean/' + dep.replace('.', '/') + suffix in original_inputs,
                    'dependency output absent from original receipt', module, dep, suffix)
    return {'module': module, 'source_sha256': sha(source(module)),
            'receipt': str(receipt), 'receipt_sha256': sha(receipt),
            'outputs_sha256': outputs, 'dependencies': dependencies,
            'producer': record.get('ciExecution', {}),
            'historical_warning_as_error': '-DwarningAsError=true' in record['command']}


def main():
    started = time.time()
    require(sha(INVENTORY) == INVENTORY_SHA, 'original archive inventory differs')
    require(sha(COMPILER) == COMPILER_SHA, 'current official compiler differs')
    inventory = json.loads(INVENTORY.read_text())
    require(inventory['repository'] == 'gexahedron/unit-vector-flows-lean',
            'unexpected inventory repository')
    commit = subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', 'HEAD'], text=True).strip()
    config_hashes = {name: sha(REPO / name) for name in CONFIGS}
    manifest_path = REPO / 'ci/lean/contributions/continuation-physical-phase-20261209-0b33.json'
    manifest = json.loads(manifest_path.read_text())
    targets = sorted(set(manifest['roots'] + manifest['audits']))
    order, seen, direct, source_hashes = [], set(), {}, {}

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        require(source(module).is_file(), 'current source missing', module)
        source_hashes[module] = sha(source(module))
        direct[module] = [dep for dep in imports(source(module)) if dep.startswith('JainFirst.')]
        for dep in direct[module]:
            visit(dep)
        order.append(module)

    for target in targets:
        visit(target)
    packages = json.loads((REPO / 'lake-manifest.json').read_text())['packages']
    revisions = {}
    for package in packages:
        directory = PRIOR / '.lake/packages' / package['name']
        revision = subprocess.check_output(['git', '-C', str(directory), 'rev-parse', 'HEAD'],
                                           text=True).strip()
        require(revision == package['rev'], 'locked package differs', package['name'])
        revisions[package['name']] = revision
    verified, missing, rejected, dependency_blocked = {}, [], {}, {}
    candidates = [m for m in order if m in inventory['accepted_modules']]
    for number, module in enumerate(order):
        if module not in inventory['accepted_modules']:
            missing.append(module)
            continue
        blocked = [dep for dep in direct[module] if dep not in verified]
        if blocked:
            dependency_blocked[module] = blocked
            continue
        try:
            verified[module] = qualify(module, inventory)
        except (ValueError, KeyError, OSError) as exc:
            rejected[module] = repr(exc)
        if number % 250 == 0:
            print('Checked source position', number, 'of', len(order),
                  'qualified', len(verified), 'rejected', len(rejected),
                  'dependency-blocked', len(dependency_blocked), flush=True)
    require(subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', 'HEAD'], text=True).strip()
            == commit, 'repository commit moved during qualification')
    require(all(sha(source(m)) == digest for m, digest in source_hashes.items()),
            'current source changed during qualification')
    require(all(sha(REPO / name) == digest for name, digest in config_hashes.items()),
            'configuration changed during qualification')
    require(all(sha(path) == digest for path, digest in EXPECTATIONS.items()),
            'original inputs or outputs changed during qualification')
    fresh_order = [m for m in order if m not in verified]
    frontier = [m for m in fresh_order if all(dep in verified for dep in direct[m])]
    report = {'schema': 'physical-phase-expanded-original-qualification-0b33/v1',
              'source_commit': commit, 'targets': targets, 'manifest_sha256': sha(manifest_path),
              'compiler_sha256': COMPILER_SHA, 'archive_inventory_sha256': INVENTORY_SHA,
              'qualification_script_sha256': sha(Path(__file__)),
              'configuration_sha256': config_hashes, 'package_revisions': revisions,
              'current_source_sha256': source_hashes,
              'verified': list(verified.values()), 'not_in_original_archive': missing,
              'rejected': rejected, 'dependency_blocked': dependency_blocked,
              'expected_files_sha256': EXPECTATIONS, 'fresh_order': fresh_order,
              'earliest_fresh_frontier': frontier,
              'counts': {'project_source_cone': len(order), 'original_candidates': len(candidates),
                         'verified': len(verified), 'missing': len(missing),
                         'rejected': len(rejected), 'dependency_blocked': len(dependency_blocked),
                         'expected_files': len(EXPECTATIONS), 'fresh': len(fresh_order)},
              'elapsed_seconds': time.time() - started,
              'acceptance': 'read-only-dependency-qualification-only-no-Lean-run-no-links-no-proof-status-credit'}
    STATE.mkdir(parents=True, exist_ok=True)
    destination = STATE / ('qualification-' + commit[:12] + '.json')
    destination.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'report': str(destination), 'report_sha256': sha(destination),
                      'counts': report['counts'], 'elapsed_seconds': report['elapsed_seconds'],
                      'rejected': rejected, 'earliest_fresh_frontier': frontier}), flush=True)


if __name__ == '__main__':
    main()
