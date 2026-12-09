"""Export exact cached project dependencies and pinned canonical package companions."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tarfile
import time

ap = argparse.ArgumentParser()
ap.add_argument('--request', type=Path, required=True)
ap.add_argument('--out', type=Path, default=Path('.lean-ci/cache-recovery'))
args = ap.parse_args()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=True)
(out / 'logs').mkdir(exist_ok=True)
repo = Path.cwd()
request = json.loads(args.request.read_text())
proof_sha = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
assert proof_sha == request['proof_commit'] == os.environ['JAIN_PROOF_SHA']
owned_prefix = 'JainFirst.Unconditional.NativeLimitUniqueness.'
assert all(m.startswith('JainFirst.') and not m.startswith(owned_prefix) for m in request['source_sha256'])


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def source(module):
    return repo.joinpath(*module.split('.')).with_suffix('.lean')


for module, value in request['source_sha256'].items():
    assert sha(source(module)) == value, module
spec = json.loads(Path('ci/lean/contributions/native-limit-uniqueness-20261209-ba51.json').read_text())
targets = spec['roots'] + spec['audits'] + sorted(request.get('external_modules', {}))
command = ['lake', '--rehash', '--no-build', '--no-ansi', 'build'] + [f'+{m}:olean' for m in targets]
started = time.time()
with (out / 'logs/hydrate.log').open('w') as stream:
    hydrated = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT)
print(f'Cache-only hydration exit {hydrated.returncode}; missing targets remain unbuilt', flush=True)
lib = repo / '.lake/build/lib/lean'
candidates = sorted(m for m in request['source_sha256'] if lib.joinpath(*m.split('.')).with_suffix('.olean').is_file())
# Package companions may be recovered even if no requested project target is present.
# This second command must succeed. It validates each exported target's current
# source/import recipe through standard Lake, without allowing compilation.
validate = ['lake', '--rehash', '--no-build', '--no-ansi', '--wfail', 'build'] + [f'+{m}:olean' for m in candidates]
with (out / 'logs/validate.log').open('w') as stream:
    if candidates:
        subprocess.run(validate, stdout=stream, stderr=subprocess.STDOUT, check=True)
    else:
        stream.write('No project candidates: no project validation or acceptance asserted.\n')
compiler = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip()) / 'bin/lean'
compiler_sha = sha(compiler)
assert compiler_sha == 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
lock = json.loads(Path('lake-manifest.json').read_text())
package_commits = {}
for package in lock['packages']:
    path = repo / lock['packagesDir'] / package['name']
    actual = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
    assert actual == package['rev']
    subprocess.run(['git', '-C', str(path), 'diff', '--exit-code', 'HEAD', '--'], check=True)
    package_commits[package['name']] = actual
suffixes = ['.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig']
payload = {}
records = {}
stable_inputs = {}
for count, module in enumerate(candidates, 1):
    src = source(module)
    assert sha(src) == request['source_sha256'][module]
    # Query the compiler's own dependency parser, including meta imports.
    dependencies = subprocess.check_output([str(compiler), '--deps', str(src)], text=True).splitlines()
    imports = {}
    for dependency in dependencies:
        path = Path(dependency)
        assert path.is_file(), dependency
        stem = path.with_suffix('')
        for suffix in suffixes:
            artifact = Path(str(stem) + suffix)
            if artifact.is_file():
                value = sha(artifact)
                imports[str(artifact)] = value
                stable_inputs[str(artifact)] = value
    stem = lib.joinpath(*module.split('.'))
    artifacts = {}
    for suffix in suffixes:
        artifact = Path(str(stem) + suffix)
        assert artifact.is_file(), artifact
        value = sha(artifact)
        relative = 'namespace/' + str(artifact.relative_to(lib))
        artifacts[relative] = value
        payload[relative] = artifact
        stable_inputs[str(artifact)] = value
    trace = Path(str(stem) + '.trace')
    if trace.is_file():
        relative = 'traces/' + str(trace.relative_to(lib))
        payload[relative] = trace
        stable_inputs[str(trace)] = sha(trace)
    source_name = 'sources/' + str(src.relative_to(repo))
    payload[source_name] = src
    stable_inputs[str(src)] = request['source_sha256'][module]
    records[module] = {
        'source_sha256': request['source_sha256'][module],
        'source_path': source_name, 'imports_sha256': imports,
        'artifacts_sha256': artifacts,
        'qualification': 'standard Lake --rehash --no-build --wfail target validation passed',
    }
    if count % 100 == 0:
        print(f'Inventoried {count}/{len(candidates)} recovered dependencies', flush=True)
external_records, external_rejected = {}, {}
for module, expected in request.get('external_modules', {}).items():
    try:
        assert re.fullmatch(r'(?:TauCeti|Mathlib)(?:\.[A-Za-z_][A-Za-z_0-9]*)+', module)
        package = expected['package']
        assert (package == 'TauCeti' and module.startswith('TauCeti.')) or (package == 'mathlib' and module.startswith('Mathlib.'))
        source_relative = str(Path(lock['packagesDir']) / package / Path(*module.split('.')).with_suffix('.lean'))
        assert source_relative == expected['source_path']
        src = repo / source_relative
        assert sha(src) == expected['source_sha256']
        package_lib = repo / lock['packagesDir'] / package / '.lake/build/lib/lean'
        stem = package_lib.joinpath(*module.split('.'))
        external_command = ['lake', '--rehash', '--no-build', '--no-ansi', '--wfail', 'build', f'+{module}:olean']
        with (out / 'logs' / (module + '.log')).open('w') as stream:
            subprocess.run(external_command, stdout=stream, stderr=subprocess.STDOUT, check=True)
        module_payload, artifacts, inputs = {}, {}, {}
        for suffix in suffixes:
            artifact = Path(str(stem) + suffix)
            assert artifact.is_file(), artifact
            relative = str(artifact.relative_to(package_lib))
            value = sha(artifact)
            if relative in expected['expected_artifacts_sha256']:
                assert value == expected['expected_artifacts_sha256'][relative], f'Canonical companion differs: {relative}'
            packed = 'namespace/' + relative
            module_payload[packed] = artifact
            artifacts[packed] = value
            inputs[str(artifact)] = value
        assert set(expected['expected_artifacts_sha256']) <= {p.removeprefix('namespace/') for p in artifacts}
        imports = {}
        for dependency in subprocess.check_output([str(compiler), '--deps', str(src)], text=True).splitlines():
            dep = Path(dependency)
            assert dep.is_file(), dependency
            for suffix in suffixes:
                artifact = Path(str(dep.with_suffix('')) + suffix)
                if artifact.is_file():
                    value = sha(artifact)
                    imports[str(artifact)] = value
                    inputs[str(artifact)] = value
        packed_source = 'sources/' + source_relative
        module_payload[packed_source] = src
        inputs[str(src)] = expected['source_sha256']
        assert not (set(module_payload) & set(payload)), 'Duplicate payload output'
        payload.update(module_payload)
        stable_inputs.update(inputs)
        external_records[module] = {
            'package': package, 'package_commit': package_commits[package],
            'source_sha256': expected['source_sha256'], 'source_path': packed_source,
            'imports_sha256': imports, 'artifacts_sha256': artifacts,
            'pinned_artifacts_sha256': expected['expected_artifacts_sha256'],
            'validation_command': external_command, 'validation_exit_code': 0,
            'qualification': 'standard Lake no-build/wfail validation and exact canonical companion hashes',
        }
    except (AssertionError, OSError, subprocess.CalledProcessError) as error:
        external_rejected[module] = str(error)
assert records or external_records, 'No usable requested dependency or canonical companion recovered'

for path, value in stable_inputs.items():
    assert sha(path) == value, f'Input changed during export: {path}'
subprocess.run(['git', 'diff', '--exit-code', proof_sha, '--'], check=True)
packets = out / 'packets'
packets.mkdir(exist_ok=True)
limit = 100 * 1024 * 1024
groups, group, size = [], [], 0
for name, path in sorted(payload.items()):
    n = path.stat().st_size
    assert n <= limit, f'Individual output exceeds packet budget: {name}'
    if group and size + n > limit:
        groups.append(group)
        group, size = [], 0
    group.append((name, path))
    size += n
if group:
    groups.append(group)
assert len(groups) <= 16, 'More packets required; no oversized packet will be emitted'
packet_inventory = []
for i, group in enumerate(groups):
    target = packets / f'part-{i:02d}.tar.gz'
    with tarfile.open(target, 'w:gz', compresslevel=1, dereference=True) as tar:
        for name, path in group:
            tar.add(path, arcname=name, recursive=False)
    packet_inventory.append({'file': target.name, 'bytes': target.stat().st_size, 'sha256': sha(target), 'members': [name for name, _ in group]})
files = {name: sha(path) for name, path in payload.items()}
record = {
    'schema': 'jain-ba51-qualified-family-cache-export-v1',
    'acceptance': 'compatible dependency progress only; no proof acceptance',
    'repository': os.environ['GITHUB_REPOSITORY'],
    'producer_run': os.environ['GITHUB_RUN_ID'], 'producer_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
    'controller_commit': os.environ['GITHUB_SHA'], 'proof_commit': proof_sha,
    'proof_tree': subprocess.check_output(['git', 'rev-parse', 'HEAD^{tree}'], text=True).strip(),
    'compiler_sha256': compiler_sha, 'package_commits': package_commits,
    'pinned_inputs_sha256': {p: sha(p) for p in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']},
    'helper_sha256': sha(Path(__file__)), 'request_sha256': sha(args.request),
    'requested_count': len(request['source_sha256']), 'recovered_count': len(records),
    'hydrate_command': command, 'hydrate_exit_code': hydrated.returncode,
    'validate_command': validate if candidates else [], 'validate_exit_code': 0 if candidates else None,
    'inputs_stable': True, 'records': records, 'external_records': external_records,
    'external_rejected': external_rejected, 'packets': packet_inventory,
    'files_sha256': files, 'elapsed_seconds': time.time() - started,
}
(out / 'index.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
shutil.copy2(args.request, out / 'request.json')
shutil.copy2(Path(__file__), out / 'exporter.py')
for path in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']:
    shutil.copy2(path, out / path)
print(json.dumps({'recovered_modules': len(records), 'canonical_companions': len(external_records), 'external_rejected': external_rejected, 'packets': len(packet_inventory), 'packet_bytes': sum(p['bytes'] for p in packet_inventory), 'acceptance': 'none'}), flush=True)
