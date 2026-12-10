"""Partial original-dependency diagnostics excluding one failed frontier and its descendants.

This task-owned driver never changes a peer namespace or the repository gates.
It is a diagnostic runner, not full contribution or blueprint acceptance.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

STATE = Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/validation-expanded')
SOURCE = STATE / 'source'
REPO = Path('/home/agent/jain-0b33')
BASE = STATE
PRIOR = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap')
HIST = BASE / 'historical-actual-sewing'
PROJECT = HIST / 'unit-vector-flows-lean/.lake/build/lib/lean'
OUTPUT = STATE / 'build/lib/lean'
COMPILER = Path('/home/agent/jain-0b33-toolchain/bin/lean')
EXPECTED = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
HASHES = {}
EXPECTATIONS = {}
QUALIFIED_OBJECTS = {}
PREPARE_ONLY = False
FRONTIER_SOURCE_COMMIT = 'c0d11667c07b310c17fec24e0b65c2e0e3784730'
BLOCKED_FRONTIER = {
    'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.Main':
        '41a12ccaf97a4b4fc7c6cd97e2b45eb134e89f1ff399e71551542bf3c84c01e5',
}
OWNED_PREFIX = 'JainFirst.Unconditional.ContinuationPhysicalPhase.'


def sha(path):
    path = Path(path)
    stat = path.stat()
    key = (str(path), stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
    if key not in HASHES:
        with path.open('rb') as stream:
            HASHES[key] = hashlib.file_digest(stream, 'sha256').hexdigest()
    return HASHES[key]


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + '\n')


def source(module):
    relative = Path(module.replace('.', '/') + '.lean')
    return SOURCE / relative if (SOURCE / relative).exists() else REPO / relative


def imports(path):
    return re.findall(r'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)', path.read_text())


def relative(path):
    pieces = path.split('/unit-vector-flows-lean/', 1)
    assert len(pieces) == 2, ('unexpected historical path', path)
    result = Path(pieces[1])
    assert not result.is_absolute() and '..' not in result.parts
    return result


def mapped(path):
    p = relative(path)
    if p.as_posix().startswith('.lake/build/lib/lean/JainFirst/'):
        return QUALIFIED_OBJECTS[p.as_posix()]
    if p.as_posix().startswith('.lake/packages/'):
        return PRIOR / p
    return REPO / p


def expect(path, expected, label):
    path = Path(path)
    assert path.is_file(), (label, 'missing file', str(path))
    assert sha(path) == expected, (label, 'hash mismatch', str(path), expected, sha(path))
    if str(path) in EXPECTATIONS:
        assert EXPECTATIONS[str(path)] == expected, (label, 'conflicting hashes', str(path))
    EXPECTATIONS[str(path)] = expected


def qualify(module, known):
    receipt = Path(known[module]['receipt'])
    expect(receipt, known[module]['receipt_sha256'], module + ':receipt')
    r = json.loads(receipt.read_text())
    assert r['module'] == module and r['stable'] is True and r['exit_code'] == 0
    assert r['source_and_imports_before'] == r['source_and_imports_after']
    assert r['compilerDistribution']['lean_binary_sha256'] == EXPECTED
    assert r['compilerDistribution']['release'] == 'v4.36.0'
    assert r['all_six_artifacts'] is True and len(r['artifacts']) == 6
    assert r['packageOptions'] == [] and r['packageConfiguration'] == {}
    relative_inputs = {str(relative(p)): h for p, h in r['source_and_imports_before'].items()}
    assert module.replace('.', '/') + '.lean' in relative_inputs
    assert sha(source(module)) == known[module]['source_sha256']
    for config in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
        assert config in relative_inputs
    for path, digest in r['source_and_imports_before'].items():
        expect(mapped(path), digest, module + ':input')
    required = {'.lake/build/lib/lean/' + module.replace('.', '/') + s for s in SUFFIXES}
    assert {relative(p).as_posix() for p in r['artifacts']} == required
    for path, digest in r['artifacts'].items():
        expect(mapped(path), digest, module + ':output')
    expect(Path(known[module]['log']), r['log_sha256'], module + ':log')
    for dep in imports(source(module)):
        if dep.startswith('JainFirst.'):
            assert dep in known, (module, 'missing historical dependency origin', dep)
            assert dep.replace('.', '/') + '.lean' in relative_inputs
            for suffix in SUFFIXES:
                assert '.lake/build/lib/lean/' + dep.replace('.', '/') + suffix in relative_inputs
    return {'module': module, 'receipt_sha256': sha(receipt),
            'source_sha256': sha(source(module)), 'producer': r.get('ciExecution', {})}


def fresh_reuse(module):
    for path in reversed(sorted((STATE / 'diagnostics').glob('*/' + module + '.json'))):
        record = json.loads(path.read_text())
        if not (record.get('exit_code') == 0 and record.get('inputs_stable') is True
                and record.get('compiler_sha256') == EXPECTED
                and record.get('source_sha256') == sha(source(module))
                and len(record.get('outputs', {})) == 6):
            continue
        try:
            if not all(Path(p).is_file() and sha(p) == h
                       for p, h in {**record['inputs_before'], **record['outputs']}.items()):
                continue
            if sha(path.with_suffix('.log')) != record['log_sha256']:
                continue
        except OSError:
            continue
        return {'module': module, 'receipt': str(path), 'receipt_sha256': sha(path),
                'source_sha256': record['source_sha256'], 'outputs_sha256': record['outputs'],
                'acceptance': 'exact-previous-local-diagnostic-dependency-only'}
    return None


def main(roots):
    assert roots and len(set(roots)) == len(roots)
    assert all(m.startswith('JainFirst.Unconditional.ContinuationPhysicalPhase.') for m in roots)
    assert sha(COMPILER) == EXPECTED
    original = BASE / 'historical-actual-input-qualification.json'
    metadata = json.loads(original.read_text())
    assert metadata['compiler_sha256'] == EXPECTED
    assert sha(Path(metadata['original_inventory'])) == metadata['original_inventory_sha256']
    known = {r['module']: r for r in metadata['verified']}
    for row in known.values():
        for logical, actual in row['objects'].items():
            assert logical not in QUALIFIED_OBJECTS
            QUALIFIED_OBJECTS[logical] = Path(actual)
    assert len(QUALIFIED_OBJECTS) == 6 * len(known)
    assert all(m not in known for m in roots), 'Requested roots must be new owned sources'
    order, seen = [], set()

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        assert source(module).is_file(), ('missing project source', module)
        for dep in imports(source(module)):
            if dep.startswith('JainFirst.'):
                visit(dep)
        order.append(module)

    for module in roots:
        visit(module)
    inherited = [m for m in order if m in known]
    full_fresh = [m for m in order if m not in known]
    assert subprocess.check_output(
        ['git', '-C', str(REPO), 'rev-parse', 'HEAD'], text=True).strip() == FRONTIER_SOURCE_COMMIT
    for module, digest in BLOCKED_FRONTIER.items():
        assert module in full_fresh and sha(source(module)) == digest
    excluded = set()
    for module in order:
        if module in BLOCKED_FRONTIER or any(dep in excluded for dep in imports(source(module))):
            excluded.add(module)
    fresh = [m for m in full_fresh if m not in excluded and not m.startswith(OWNED_PREFIX)]
    assert all(not m.startswith(OWNED_PREFIX) for m in fresh)
    assert all(not any(dep in excluded for dep in imports(source(m))) for m in fresh)
    assert len(fresh) <= 400, ('full owned action exceeds bounded 400-module fresh diagnostic', len(fresh))
    run = STATE / 'diagnostics' / str(time.time_ns())
    run.mkdir(parents=True)
    qualified = [qualify(m, known) for m in inherited]
    write(run / 'qualification.json', {
        'compiler_sha256': EXPECTED, 'roots': roots, 'qualified': qualified,
        'original_qualification_sha256': sha(original), 'expected_files_sha256': EXPECTATIONS,
        'fresh_order': fresh,
        'full_fresh_order': full_fresh,
        'frontier_source_commit': FRONTIER_SOURCE_COMMIT,
        'blocked_frontier': BLOCKED_FRONTIER,
        'excluded_descendants': sorted(excluded),
        'owned_sources_not_attempted': [m for m in full_fresh if m.startswith(OWNED_PREFIX)],
        'acceptance': 'partial-independent-original-dependencies-only; owned-roots-not-attempted; original-hosted-fresh-and-audit-still-required'})
    print('Qualified', len(inherited), 'project modules;', len(EXPECTATIONS),
          'actual original input/output files; fresh modules:', fresh, flush=True)
    for module in order:
        rel = Path(module.replace('.', '/') + '.lean')
        target = SOURCE / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.exists():
            if module in known:
                target.symlink_to(REPO / rel)
            else:
                target.write_bytes((REPO / rel).read_bytes())
        if module in known:
            for suffix in SUFFIXES:
                source_object = QUALIFIED_OBJECTS['.lake/build/lib/lean/' + module.replace('.', '/') + suffix]
                target_object = OUTPUT / Path(module.replace('.', '/') + suffix)
                target_object.parent.mkdir(parents=True, exist_ok=True)
                if target_object.exists() or target_object.is_symlink():
                    assert target_object.is_symlink() and target_object.resolve() == source_object.resolve()
                else:
                    target_object.symlink_to(source_object)
    packages = PRIOR / '.lake/packages'
    link = SOURCE / '.lake/packages'
    link.parent.mkdir(parents=True, exist_ok=True)
    if not link.exists():
        link.symlink_to(packages, target_is_directory=True)
    assert link.is_symlink() and link.resolve() == packages.resolve()
    package_manifest = json.loads((REPO / 'lake-manifest.json').read_text())
    external_roots, external_sources, revisions = [], [], {}
    for package in package_manifest['packages']:
        name = package['name']
        directory = packages / name
        revision = subprocess.check_output(['git', '-C', str(directory), 'rev-parse', 'HEAD'], text=True).strip()
        assert revision == package['rev'], ('package revision differs', name, revision, package['rev'])
        revisions[name] = revision
        build = directory / '.lake/build/lib/lean'
        assert not (build / 'JainFirst').exists()
        if build.is_dir():
            external_roots.append(str(build))
        external_sources.append(str(directory))
    gate = REPO / 'tools/lean/lean_gate.py'
    env = os.environ.copy()
    controlled = {'LEAN_PATH': os.pathsep.join([str(OUTPUT), *external_roots]),
                  'LEAN_SRC_PATH': os.pathsep.join([str(SOURCE), str(REPO), *external_sources,
                                                  str(COMPILER.parent.parent / 'src/lean')]),
                  'JAIN_REAL_LEAN': str(COMPILER), 'JAIN_LEAN_SLOTS': '/home/agent/jain-0b33-validation/worker-slots',
                  'JAIN_LEAN_JOBS': '1', 'JAIN_LEAN_MEMORY_MIB': '4096'}
    env.update(controlled)
    write(run / 'environment.json', {**controlled, 'package_revisions': revisions,
                                    'driver_sha256': sha(Path(__file__)), 'gate_sha256': sha(gate)})
    if PREPARE_ONLY:
        print('Prepared exact isolated expanded-cache view; no Lean invocation.', flush=True)
        return 0
    for module in fresh:
        if module not in roots:
            reused = fresh_reuse(module)
            if reused:
                write(run / 'reused' / (module + '.json'), reused)
                print('Reused exact own previous fresh dependency', module, flush=True)
                continue
        src = source(module)
        target = OUTPUT / Path(module.replace('.', '/'))
        target.parent.mkdir(parents=True, exist_ok=True)
        for suffix in SUFFIXES:
            out = target.with_suffix(suffix)
            assert not out.is_symlink(), ('refusing to overwrite inherited output', str(out))
            out.unlink(missing_ok=True)
        deps = subprocess.check_output([str(COMPILER), '--deps', str(src)], cwd=SOURCE, env=env, text=True).splitlines()
        src_deps = subprocess.check_output([str(COMPILER), '--src-deps', str(src)], cwd=SOURCE, env=env, text=True).splitlines()
        paths = {src, COMPILER, gate, Path(__file__),
                 *(REPO / p for p in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'))}
        for name in deps + src_deps:
            p = Path(name)
            if not p.is_absolute():
                p = SOURCE / p
            assert p.is_file(), ('actual compiler input is absent', str(p))
            paths.add(p)
            if p.suffix == '.olean':
                for suffix in SUFFIXES:
                    companion = p.with_suffix(suffix)
                    if companion.is_file():
                        paths.add(companion)
        inputs = {p: sha(p) for p in paths}
        command = [sys.executable, str(gate), '-DwarningAsError=true', '-j1', '-M4096',
                   '-o', str(target.with_suffix('.olean')),
                   '-i', str(target.with_suffix('.ilean')), str(src)]
        log = run / (module + '.log')
        print('Fresh actual source', module, inputs[src], flush=True)
        started = time.time()
        with log.open('w') as stream:
            result = subprocess.run(command, cwd=SOURCE, env=env, stdout=stream, stderr=subprocess.STDOUT)
        stable = all(p.is_file() and sha(p) == h for p, h in inputs.items())
        outputs = {str(target.with_suffix(s)): sha(target.with_suffix(s)) for s in SUFFIXES
                   if target.with_suffix(s).is_file()}
        record = {'module': module, 'source_sha256': inputs[src], 'command': command,
                  'compiler_sha256': EXPECTED, 'driver_sha256': sha(Path(__file__)),
                  'inputs_before': {str(p): h for p, h in inputs.items()},
                  'inputs_stable': stable, 'exit_code': result.returncode, 'outputs': outputs,
                  'log_sha256': sha(log), 'elapsed_seconds': time.time() - started,
                  'acceptance': 'partial-independent-original-dependency-diagnostic-only; owned-roots-not-attempted; hosted-common-fresh-and-audit-still-required'}
        write(run / (module + '.json'), record)
        print(log.read_text(), end='', flush=True)
        print('Result', module, result.returncode, 'inputs stable', stable, 'receipt', run, flush=True)
        if result.returncode or not stable or len(outputs) != 6:
            return 1
    assert all(sha(Path(p)) == h for p, h in EXPECTATIONS.items())
    print('All selected independent original dependencies passed; requested owned roots were not attempted; full action remains open. Shared inputs remain byte-identical.', flush=True)
    return 0


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == '--prepare-only':
        PREPARE_ONLY = True
        del sys.argv[1]
    raise SystemExit(main(sys.argv[1:]))
