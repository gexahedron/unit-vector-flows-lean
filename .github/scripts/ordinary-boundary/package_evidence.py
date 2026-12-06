#!/usr/bin/env python3
"""Archive narrow CI evidence; incomplete runs are explicitly marked incomplete."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def sha(path):
    value = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''): value.update(block)
    return value.hexdigest()


def parts(path):
    return [path, Path(str(path) + '.private'), Path(str(path) + '.server'), path.with_suffix('.ir'),
            path.with_suffix('.ilean'), Path(str(path.with_suffix('.ir')) + '.sig')]


def main():
    if os.environ.get('GITHUB_ACTIONS') != 'true': raise RuntimeError('CI-only packaging')
    base = Path(os.environ['ORDINARY_CI_BASE']); repo = base / 'unit-vector-flows-lean'
    build = base / 'build'; toolchain = Path(os.environ['ORDINARY_CI_TOOLCHAIN'])
    out = base / 'ci-artifact'; out.mkdir(parents=True, exist_ok=True)
    errors = []

    def copy(source, relative):
        source = Path(source)
        if not source.is_file(): return False
        destination = out / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
        if sha(source) != sha(destination): raise RuntimeError(f'Copy changed: {relative}')
        return True

    def read(path, fallback=None):
        try: return json.loads(Path(path).read_text())
        except (OSError, ValueError): return fallback

    scripts = repo / '.github/scripts/ordinary-boundary'
    if not scripts.exists(): scripts = Path(__file__).parent
    expected = read(scripts / 'expected-sources.json', {'files': {}, 'base_commit': None})
    targets = (scripts / 'targets.txt').read_text().split()
    current = {}
    for path in expected['files']:
        if (repo / path).is_file(): current[path] = sha(repo / path)
    if current != expected['files']: errors.append('Frozen source/config hash mismatch or missing worktree')
    try:
        head = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
    except (OSError, subprocess.SubprocessError): head = None
    if head != os.environ.get('GITHUB_SHA'): errors.append('Worktree HEAD/provider head mismatch')
    script_paths = {}; script_hashes = {}
    for source in sorted(scripts.iterdir()):
        if source.is_file() and source.suffix in {'.py', '.json', '.txt'}:
            relative = 'ci/' + source.name
            copy(source, relative)
            script_paths[relative] = '.github/scripts/ordinary-boundary/' + source.name
            script_hashes[relative] = sha(source)
    workflow = repo / '.github/workflows/ordinary-boundary-validation.yml'
    if copy(workflow, 'ci/ordinary-boundary-validation.yml'):
        script_paths['ci/ordinary-boundary-validation.yml'] = '.github/workflows/ordinary-boundary-validation.yml'
        script_hashes['ci/ordinary-boundary-validation.yml'] = sha(workflow)
    for name in ['lean_build.py', 'collect_ordinary_evidence.py']:
        if (build / name).is_file() and sha(build / name) != script_hashes.get('ci/' + name):
            errors.append('Executed helper differs from tracked copy: ' + name)
    mapping = []
    try:
        spec = importlib.util.spec_from_file_location('ordinary_ci_collector', scripts / 'collect_ordinary_evidence.py')
        module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
        collector = module.Collector(base, repo, toolchain)
        mapping = [[str(root), logical] for root, logical in collector.path_mappings]
    except Exception as error: errors.append('Collector normalization unavailable: ' + str(error))
    raw_receipts = {}; raw_logs = {}; artifact_count = 0
    for target in targets:
        receipt_path = build / 'receipts' / (target + '.json')
        log_path = build / 'logs' / (target + '.log')
        if copy(receipt_path, 'raw/receipts/' + target + '.json'): raw_receipts[target] = sha(receipt_path)
        if copy(log_path, 'raw/logs/' + target + '.log'): raw_logs[target] = sha(log_path)
        olean = (build / 'lib/lean' / Path(*target.split('.'))).with_suffix('.olean')
        receipt = read(receipt_path, {})
        for artifact in parts(olean):
            relative = 'strict-artifacts/' + artifact.relative_to(build / 'lib/lean').as_posix()
            if copy(artifact, relative):
                artifact_count += 1
                if receipt.get('artifacts', {}).get(str(artifact)) != sha(artifact):
                    errors.append('Strict artifact/receipt mismatch: ' + relative)
    closure_path = build / 'current-closure.json'
    closure = read(closure_path, {})
    copy(closure_path, 'planning/current-closure.json')
    copy(build / 'new-targets.txt', 'planning/new-targets.txt')
    source_inventory = {'schema': 'ordinary-ci-project-source-inventory/v3', 'repository_head': head,
                        'closure_sha256': sha(closure_path) if closure_path.is_file() else None, 'modules': {}}
    for name, node in closure.items():
        if Path(node['root']) == repo:
            path = Path(node['source'])
            source_inventory['modules'][name] = {'path': path.relative_to(repo).as_posix(),
                                                'sha256': sha(path), 'imports': node['imports']}
    (out / 'planning').mkdir(exist_ok=True)
    (out / 'planning/repository-source-hashes.json').write_text(json.dumps(source_inventory, indent=2, sort_keys=True) + '\n')
    for source, relative in [('ci-prepare.json', 'provenance/prepare.json'),
                             ('ci-disk-preflight.json', 'provenance/disk-preflight.json'),
                             ('ci-build-exit.json', 'provenance/build-exit.json'),
                             ('ci-collector-exit.json', 'provenance/collector-exit.json'),
                             ('ci-build.log', 'logs/build.log'), ('ci-collector.log', 'logs/collector.log'),
                             ('replay-status.json', 'provenance/replay-status.json')]:
        copy(build / source, relative)
    bootstrap_dir = build / 'ci-bootstrap'
    if bootstrap_dir.is_dir():
        for source in sorted(bootstrap_dir.rglob('*')):
            if source.is_file() and source.suffix in {'.json', '.log', '.txt'}:
                copy(source, 'provenance/bootstrap/' + source.relative_to(bootstrap_dir).as_posix())
    manifest_path = repo / 'blueprint/evidence/ordinary-boundary-coefficients-v3.json'
    manifest = read(manifest_path, {})
    archive_manifest = 'repo/blueprint/evidence/ordinary-boundary-coefficients-v3.json'
    copy(manifest_path, archive_manifest)
    snapshot = manifest.get('snapshot_directory')
    if snapshot:
        relative = Path(snapshot)
        if relative.is_absolute() or '..' in relative.parts or not relative.is_relative_to('blueprint/evidence/ordinary-boundary-coefficients-v3'):
            errors.append('Unexpected collector snapshot path')
        elif (repo / relative).is_dir():
            for source in sorted((repo / relative).rglob('*')):
                if source.is_file(): copy(source, 'repo/' + source.relative_to(repo).as_posix())
    build_exit = read(build / 'ci-build-exit.json', {})
    collector_exit = read(build / 'ci-collector-exit.json', {})
    if build_exit.get('exit_code') != 0: errors.append('Required build did not complete successfully')
    if collector_exit.get('exit_code') != 0: errors.append('Strict collector did not complete successfully')
    if manifest.get('status') != 'verified': errors.append('No verified collector manifest')
    if len(raw_receipts) != 24 or len(raw_logs) != 24 or artifact_count != 144:
        errors.append('Incomplete 24-receipt/log/144-artifact inventory')
    for target in manifest.get('targets', []):
        name = target['module']
        if raw_receipts.get(name) != target['raw_receipt_sha256'] or raw_logs.get(name) != target['raw_log_sha256']:
            errors.append('Raw receipt/log differs from collector binding: ' + name)
    prepare = read(build / 'ci-prepare.json', {})
    provenance = {
        'schema': 'gexahedron.ordinary-ci-run/v3', 'status': 'incomplete' if errors else 'verified', 'errors': errors,
        'github': {key: os.environ.get(env) for key, env in [
            ('repository', 'GITHUB_REPOSITORY'), ('head_sha', 'GITHUB_SHA'), ('workflow_sha', 'ORDINARY_CI_WORKFLOW_SHA'),
            ('workflow_ref', 'ORDINARY_CI_WORKFLOW_REF'), ('run_id', 'GITHUB_RUN_ID'), ('run_attempt', 'GITHUB_RUN_ATTEMPT'),
            ('ref', 'GITHUB_REF')]},
        'source': {'base_commit': expected['base_commit'], 'repo_head': head,
                   'expected_manifest_sha256': sha(scripts / 'expected-sources.json'),
                   'expected_hashes': expected['files'], 'current_hashes': current},
        'builder_sha256': script_hashes.get('ci/lean_build.py'),
        'collector_sha256': script_hashes.get('ci/collect_ordinary_evidence.py'),
        'ci_script_paths': script_paths, 'ci_script_hashes': script_hashes,
        'normalization_path_mappings': mapping, 'toolchain': prepare.get('toolchain'),
        'strict_targets': targets, 'strict_artifact_count': artifact_count,
        'fresh_strict_receipt_count': manifest.get('fresh_strict_target_count', 0) if not errors else 0,
        'manifest_path': archive_manifest, 'snapshot_directory': 'repo/' + snapshot if snapshot else None,
        'build': {'exit_code': build_exit.get('exit_code'), 'receipt': 'provenance/build-exit.json'},
        'collector': {'exit_code': collector_exit.get('exit_code'), 'receipt': 'provenance/collector-exit.json'},
        'closure': {'path': 'planning/current-closure.json', 'sha256': source_inventory['closure_sha256'],
                    'module_count': len(closure)},
        'cache_reuse': {'strict_targets_always_fresh': True, 'peer_reuse_disabled': True,
                        'scope': 'Only inherited private project outputs/receipts/logs may be restored; the builder rechecks exact inputs and six artifacts.'},
    }
    (out / 'provenance.json').write_text(json.dumps(provenance, indent=2, sort_keys=True) + '\n')
    files = {path.relative_to(out).as_posix(): {'sha256': sha(path), 'bytes': path.stat().st_size}
             for path in sorted(out.rglob('*')) if path.is_file() and path.name not in {'inventory.json', 'SHA256SUMS'}}
    inventory = {'schema': 'gexahedron.ordinary-ci-artifact-inventory/v3', 'files': files}
    (out / 'inventory.json').write_text(json.dumps(inventory, indent=2, sort_keys=True) + '\n')
    checksums = {name: row['sha256'] for name, row in files.items()}
    checksums['inventory.json'] = sha(out / 'inventory.json')
    (out / 'SHA256SUMS').write_text(''.join(f'{digest}  {name}\n' for name, digest in sorted(checksums.items())))
    print(json.dumps({'artifact_directory': str(out), 'status': provenance['status'],
                      'files': len(files), 'strict_artifact_count': artifact_count, 'errors': errors}, indent=2))
    return 1 if errors else 0


if __name__ == '__main__': sys.exit(main())
