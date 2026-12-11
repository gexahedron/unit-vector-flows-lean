#!/usr/bin/env python3
"""Six fresh interior-chart roots from one authenticated old dependency context.

Preparation reads bounded module records into SQLite. The checker phase starts
in a clean process and calls the unchanged common strict checker. Historical
dependency receipts retain their original flags. No unowned module is rebuilt.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import shutil
import sqlite3
import sys
import time

BASE = Path('/home/agent/jain-d032')
REPO = BASE / 'repo'
BACKED = Path('/workspace/library-files/jain-d032-local')
PREFIX = 'JainFirst.Unconditional.NativeInteriorCharts.'
ROOT_SHAS = {
    PREFIX + 'BaseForwardPhysicalCore': '50a1b8e4dae09f5d9c0f01b1eb96d001df484835f575e996870cf1eee58407e0',
    PREFIX + 'BaseRankUpper': 'ca7f52cd7b2a233a457092d7b22d0659076c5bd7a1b0c8f8e9130178c37ae4a8',
    PREFIX + 'BaseRank': '0bba43e28c2eb6d86467503a2fa1897f82600bb815ecd17d2a1ceaddf6ed46c4',
    PREFIX + 'BaseSlice': '883d2f879a7eb9129a9cdbc0bba6f6b3829c839e8e886ccc758fb27c999050d5',
    PREFIX + 'ProperSlice': 'cb925c7c885deb571e6c0411bd70236a8fef1c5bbe1dc8c92d54a320f0b45d78',
    PREFIX + 'RetainedTrineChart': '0b966313e8c38091474d2caaf5e1db0af05ae0e9eb358960f63a63ae00426a95',
}
ROOTS = list(ROOT_SHAS)
OWNED_EDGES = {m: [] for m in ROOTS}
OWNED_EDGES[PREFIX + 'BaseRank'] = [PREFIX + 'BaseRankUpper', PREFIX + 'BaseForwardPhysicalCore']
OWNED_EDGES[PREFIX + 'BaseSlice'] = [PREFIX + 'BaseRank']
INDEX = BACKED / 'old-cohort-extra-transfer/cohort-index.json'
INDEX_SHA = 'f918a7a803b8284bc7593096302bdf8933f0f5fb66805caae917e5a1eb7214a9'
QUALIFIED = INDEX.parent / 'imported-byte-qualification-stream.json'
QUALIFIED_SHA = 'ffb9d2cffa57beab09e2f14b5c4756ceccba66ad0bdbd8cd1578784ddfa3c2fa'
PARSER = REPO / 'tools/lean/native_interior_imported_bytes_check_d032.py'
PARSER_SHA = '8e74e0d8a069795d46eb257bc1ac31cf4fc8bcdcdd7c76920249c2301fb255c6'
CURRENT = BASE / 'build/1796832808791326150/qualification.json'
CURRENT_SHA = '00a3c63cbf1214b18772705fd6f386a8df453e11f45b4079bd197436cfa5ae83'
CI = REPO / 'tools/lean/ci.py'
CI_SHA = '8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be'
GATE = REPO / 'tools/lean/lean_gate.py'
GATE_SHA = '83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e'
OWN = {
    'JainFirst.Unconditional.NativeInteriorCharts.LocalDimension': (
        '1796831012238506705', 'd51b33ac4f901a43fd7d7fa66a4463c8b39e2d1d1a282bc73e90cd81fa1d8d4f'),
    'JainFirst.Unconditional.NativeInteriorCharts.OpenChart': (
        '1796833235598429913', '037a6798df05098a4f1f06aa69dc957009346ff2d1d827bd322e99e7d3c5c832'),
    'JainFirst.Unconditional.NativeInteriorCharts.ChartIndex': (
        '1796838442383016888', 'ee53b95c37be6a315641670f8a0d38769445d9d1501a512d6ea2a5e26a2b6b1c'),
}
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')


def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def write(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def small_json(path):
    assert Path(path).stat().st_size <= 4 * 1024 * 1024, ('oversized metadata', str(path))
    return json.loads(Path(path).read_text())


def source(module):
    assert re.fullmatch(r'JainFirst\.[A-Za-z0-9_.]+', module)
    return REPO / (module.replace('.', '/') + '.lean')


def artifact_module(relative):
    suffix = next((s for s in sorted(SUFFIXES, key=len, reverse=True)
                   if relative.endswith(s)), None)
    return (relative[:-len(suffix)].replace('/', '.'), suffix) if suffix else (None, None)


def prepare():
    assert digest(PARSER) == PARSER_SHA
    bounded = load_module('d032_bounded_imports', PARSER)
    run = BASE / 'build' / str(time.time_ns())
    backing = BACKED / 'build' / run.name
    backing.mkdir(parents=True, exist_ok=False)
    run.symlink_to(backing, target_is_directory=True)
    private = run / 'strict'
    private.mkdir()
    shutil.copyfile(Path(__file__), run / 'driver.py')
    write(run / 'summary.json', {'status': 'preparing', 'requested_roots': ROOTS,
                                'acceptance': 'none'})
    db = sqlite3.connect(run / 'selected-inputs.sqlite3')
    db.execute('PRAGMA cache_size=-2048')
    db.execute('PRAGMA temp_store=FILE')
    db.execute('PRAGMA mmap_size=0')
    db.executescript('''
        CREATE TABLE files(path TEXT PRIMARY KEY,sha TEXT,stamp TEXT,role TEXT);
        CREATE TABLE modules(module TEXT PRIMARY KEY,record TEXT,origin TEXT);
        CREATE TABLE outputs(module TEXT,suffix TEXT,path TEXT,sha TEXT,bytes INTEGER,
                             PRIMARY KEY(module,suffix));
        CREATE TABLE logs(module TEXT PRIMARY KEY,path TEXT);
        CREATE TABLE links(path TEXT PRIMARY KEY,source TEXT,sha TEXT);
    ''')

    def bind(path, expected, role):
        path = Path(path)
        st = path.stat()
        stamp = json.dumps([st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns])
        row = db.execute('SELECT sha,stamp FROM files WHERE path=?', (str(path),)).fetchone()
        if row:
            assert row[0] == expected, ('incompatible expected input', str(path))
        if not row or row[1] != stamp:
            assert path.is_file() and digest(path) == expected, ('input differs', str(path))
            db.execute('INSERT OR REPLACE INTO files VALUES(?,?,?,?)',
                       (str(path), expected, stamp, role))

    for path, expected in [(PARSER, PARSER_SHA), (INDEX, INDEX_SHA),
                           (QUALIFIED, QUALIFIED_SHA), (CURRENT, CURRENT_SHA),
                           (CI, CI_SHA), (GATE, GATE_SHA),
                           (bounded.EXTERNAL, bounded.EXPECTED_EXTERNAL),
                           (bounded.TOOLCHAIN / 'bin/lean', bounded.EXPECTED_COMPILER)]:
        bind(path, expected, 'pinned qualification or tool')
    assert bounded.small_top_field(QUALIFIED, 'qualified') is True
    assert bounded.small_top_field(bounded.EXTERNAL, 'qualified') is True
    external = bounded.small_top_field(bounded.EXTERNAL, 'records')
    views = {k: Path(v) for k, v in
             bounded.small_top_field(CURRENT, 'external_package_views').items()}

    def sparse_view(original, target, replacements):
        # A partial top-level namespace can shadow a complete later LEAN_PATH
        # entry. Retain the complete qualified package tree in one private view.
        assert original.is_dir()
        target.mkdir(parents=True, exist_ok=False)
        grouped = {}
        for relative, replacement in replacements.items():
            first, _, rest = relative.partition('/')
            grouped.setdefault(first, {})[rest] = replacement
        for name in sorted({p.name for p in original.iterdir()} | set(grouped)):
            child, destination = original / name, target / name
            updates = grouped.get(name)
            if updates is None:
                destination.symlink_to(child, target_is_directory=child.is_dir())
            elif '' in updates:
                assert len(updates) == 1
                destination.symlink_to(updates[''])
            else:
                sparse_view(child, destination, updates)

    replacements = {}
    for module, entry in external.items():
        package = {'Mathlib': 'mathlib', 'TauCeti': 'TauCeti'}[module.split('.', 1)[0]]
        bind(bounded.PACKAGES / package / (module.replace('.', '/') + '.lean'),
             entry['source_sha256'], 'recovered external module source')
        assert set(entry['companions']) == set(SUFFIXES)
        for suffix, row in entry['companions'].items():
            bind(row['path'], row['sha256'], 'recovered external companion')
            assert Path(row['path']).stat().st_size == row['bytes']
            replacements.setdefault(package, {})[module.replace('.', '/') + suffix] = Path(row['path'])
    for package, updates in replacements.items():
        original = views.get(package, bounded.PACKAGES / package / '.lake/build/lib/lean')
        view = run / 'external' / package
        sparse_view(original, view, updates)
        views[package] = view
    closure, edges = set(), {}

    def visit(module):
        if module in closure:
            return
        closure.add(module)
        edges[module] = [dep for dep in re.findall(
            r'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)',
            source(module).read_text()) if dep.startswith('JainFirst.')]
        for dep in edges[module]:
            visit(dep)

    for root in ROOTS:
        visit(root)
    assert len(closure) == 3348 and set(OWN) < closure
    old = closure - set(OWN) - set(ROOTS)
    assert len(old) == 3339
    for root in ROOTS:
        bind(source(root), ROOT_SHAS[root], 'fresh root source')
        assert set(d for d in edges[root] if d in ROOTS) == set(OWNED_EDGES[root])
        assert all(ROOTS.index(d) < ROOTS.index(root) for d in OWNED_EDGES[root])
    for module, entry in bounded.cohort_records(INDEX):
        if module not in old:
            continue
        assert set(entry['outputs']) == set(SUFFIXES)
        db.execute('INSERT INTO modules VALUES(?,?,?)',
                   (module, json.dumps(entry, sort_keys=True), 'original ordinary cohort'))
        for suffix, row in entry['outputs'].items():
            db.execute('INSERT INTO outputs VALUES(?,?,?,?,?)',
                       (module, suffix, row['path'], row['sha256'], row['bytes']))
    assert db.execute('SELECT COUNT(*) FROM modules').fetchone()[0] == 3339
    for module, (prior, expected) in OWN.items():
        receipt_path = BASE / 'build' / prior / 'strict-results.json'
        bind(receipt_path, expected, 'own successful receipt')
        records = [r for r in small_json(receipt_path)['records'] if r['module'] == module]
        assert len(records) == 1
        rec = records[0]
        assert rec['status'] == 'passed' and rec['exit_code'] == 0 and rec['inputs_stable'] is True
        assert rec['compiler_sha256'] == bounded.EXPECTED_COMPILER
        assert '-DwarningAsError=true' in rec['compiler_command']
        assert set(rec['outputs_sha256']) == {
            'strict/' + module.replace('.', '/') + suffix for suffix in SUFFIXES}
        rec['receipt_directory'] = str(receipt_path.parent)
        db.execute('INSERT INTO modules VALUES(?,?,?)',
                   (module, json.dumps(rec, sort_keys=True), 'fresh task-owned success'))
        for suffix in SUFFIXES:
            relative = 'strict/' + module.replace('.', '/') + suffix
            path = receipt_path.parent / relative
            db.execute('INSERT INTO outputs VALUES(?,?,?,?,?)',
                       (module, suffix, str(path), rec['outputs_sha256'][relative], path.stat().st_size))
    for path in INDEX.parent.glob('parts/part*/members/build/logs/*.log'):
        module = path.name[:-4]
        if module in old:
            db.execute('INSERT INTO logs VALUES(?,?)', (module, str(path)))
    db.commit()

    def package_input(package, leaf):
        return views.get(package, bounded.PACKAGES / package / '.lake/build/lib/lean') / leaf

    def actual_input(original):
        if '/JainFirst/' in original:
            relative = 'JainFirst/' + original.split('/JainFirst/', 1)[1]
            if relative.endswith('.lean'):
                return REPO / relative
            module, suffix = artifact_module(relative)
            row = db.execute('SELECT path FROM outputs WHERE module=? AND suffix=?',
                             (module, suffix)).fetchone()
            assert row, ('unselected project input', original)
            return Path(row[0])
        if '/.lake/packages/' in original:
            relative = original.split('/.lake/packages/', 1)[1]
            package, tail = relative.split('/', 1)
            marker = '.lake/build/lib/lean/'
            return (package_input(package, tail[len(marker):]) if tail.startswith(marker)
                    else bounded.PACKAGES / relative)
        if '/package-views/' in original:
            _, package, leaf = original.split('/package-views/', 1)[1].split('/', 2)
            return package_input(package, leaf)
        if '/external/' in original and original.startswith(str(BASE / 'build')):
            package, leaf = original.split('/external/', 1)[1].split('/', 1)
            return package_input(package, leaf)
        if '/lib/lean/' in original:
            return bounded.TOOLCHAIN / 'lib/lean' / original.split('/lib/lean/', 1)[1]
        for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
            if original.endswith('/' + name):
                return REPO / name
        raise ValueError(('unmapped recorded input', original))

    input_bindings = 0
    warnings = {}
    for module, record, origin in db.execute('SELECT module,record,origin FROM modules ORDER BY module'):
        entry = json.loads(record)
        bind(source(module), entry['source_sha256'], 'inherited current source')
        if origin == 'original ordinary cohort':
            bind(entry['receipt'], entry['receipt_sha256'], 'original compiler receipt')
            rec = small_json(entry['receipt'])
            assert rec['module'] == module and rec['exit_code'] == 0 and rec['stable'] is True
            assert rec['all_six_artifacts'] is True
            assert rec['source_and_imports_before'] == rec['source_and_imports_after'] == entry['source_and_imports']
            assert rec['compilerDistribution']['lean_binary_sha256'] == entry['compiler_sha256'] == bounded.EXPECTED_COMPILER
            historical = {p.split('/.lake/build/lib/lean/', 1)[1]: h
                          for p, h in rec['artifacts'].items()}
            assert set(historical) == {module.replace('.', '/') + s for s in SUFFIXES}
            for suffix in SUFFIXES:
                assert historical[module.replace('.', '/') + suffix] == entry['outputs'][suffix]['sha256']
            log = db.execute('SELECT path FROM logs WHERE module=?', (module,)).fetchone()
            assert log
            bind(log[0], rec['log_sha256'], 'original compiler log')
            inputs = entry['source_and_imports']
            flag = str(rec['warningAsError']).lower()
            warnings[flag] = warnings.get(flag, 0) + 1
        else:
            bind(Path(entry['receipt_directory']) / 'logs' / (module + '.log'),
                 entry['log_sha256'], 'own successful compiler log')
            inputs = entry['imports_sha256']
        for original, expected in inputs.items():
            bind(actual_input(original), expected, 'original actual import')
            input_bindings += 1
    for module, suffix, path, expected, size in db.execute('SELECT * FROM outputs'):
        bind(path, expected, 'inherited six-companion output')
        assert Path(path).stat().st_size == size
        target = private / (module.replace('.', '/') + suffix)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(path)
        db.execute('INSERT INTO links VALUES(?,?,?)', (str(target), path, expected))
    assert db.execute('SELECT COUNT(*) FROM outputs').fetchone()[0] == 20052
    old_regular = {s: h for s, h in db.execute(
        'SELECT suffix,sha FROM outputs WHERE module=?', ('JainFirst.Analysis.RegularZeroCoordinates',))}
    assert len(old_regular) == 6
    for root in ROOTS:
        stem = private / root.replace('.', '/')
        assert not list(stem.parent.glob(stem.name + '.*')), ('fresh owned output already present', root)
    manifest = small_json(REPO / 'lake-manifest.json')
    package_sources, package_outputs = [], []
    for entry in manifest['packages']:
        package = entry['name']
        root = bounded.PACKAGES / package
        package_sources.append(str(root))
        built = views.get(package, root / '.lake/build/lib/lean')
        if built.is_dir():
            package_outputs.append(str(built))
    for built in map(Path, package_outputs):
        assert not (built / 'JainFirst').exists() and not (built / 'JainFirst').is_symlink()
    gate = run / 'lean-gate'
    shutil.copyfile(GATE, gate)
    gate.chmod(0o755)
    bind(gate, GATE_SHA, 'private admission gate')
    bind(run / 'driver.py', digest(Path(__file__)), 'executed wrapper snapshot')
    ci = load_module('d032_common_ci_prepare', CI)
    plan = ci.plan(REPO, roots=ROOTS)
    plan.update(action='ordinary-low-dimensional-compactification--boundary-interior-charts',
                audits=[], roots=ROOTS, expected_owned_import_edges=OWNED_EDGES)
    assert plan['source_sha256'] == ROOT_SHAS
    write(run / 'plan.json', plan)
    environment = {
        'LEAN_PATH': os.pathsep.join([str(private), *package_outputs]),
        'LEAN_SRC_PATH': os.pathsep.join([str(REPO), *package_sources, str(bounded.TOOLCHAIN / 'src/lean')]),
        'JAIN_REAL_LEAN': str(bounded.TOOLCHAIN / 'bin/lean'),
        'JAIN_LEAN_SLOTS': str(BASE / 'worker-slots'), 'JAIN_LEAN_JOBS': '1',
        'JAIN_LEAN_MEMORY_MIB': '2000', 'LEAN': str(gate),
    }
    count = db.execute('SELECT COUNT(*) FROM files').fetchone()[0]
    db.commit()
    db.close()
    qualification = {
        'status': 'prepared-no-lean-invocation', 'acceptance': 'dependency acceleration only',
        'roots': ROOTS, 'source_commit': plan['source_commit'], 'source_closure_count': 3348,
        'old_dependency_count': 3339, 'own_successful_dependency_count': 3,
        'fresh_count': 6, 'six_part_outputs': 20052, 'original_input_bindings': input_bindings,
        'expected_owned_import_edges': OWNED_EDGES,
        'bound_files': count, 'old_warningAsError_counts': warnings,
        'old_regular_zero_coordinates_sha256': old_regular,
        'complete_external_package_views': {p: str(views[p]) for p in replacements},
        'cohort_index_sha256': INDEX_SHA, 'cohort_qualification_sha256': QUALIFIED_SHA,
        'wrapper_sha256': digest(run / 'driver.py'), 'common_checker_sha256': CI_SHA,
        'admission_gate_sha256': GATE_SHA, 'plan_sha256': digest(run / 'plan.json'),
        'selected_sqlite_sha256': digest(run / 'selected-inputs.sqlite3'),
        'environment': environment, 'preparation_peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    }
    write(run / 'qualification.json', qualification)
    write(run / 'summary.json', {'status': 'prepared-no-lean-invocation', 'requested_roots': ROOTS,
                                'acceptance': 'none'})
    print(json.dumps({'run': str(run), 'qualification_sha256': digest(run / 'qualification.json'),
                      **{k: qualification[k] for k in ('old_dependency_count', 'fresh_count',
                                                      'original_input_bindings', 'preparation_peak_rss_kib')}},
                     sort_keys=True), flush=True)
    return run, digest(run / 'qualification.json')


def check(run, expected_qualification):
    assert run.resolve().parent == BACKED / 'build'
    assert digest(run / 'qualification.json') == expected_qualification
    value = small_json(run / 'qualification.json')
    assert value['roots'] == ROOTS and value['fresh_count'] == 6
    assert digest(Path(__file__)) == value['wrapper_sha256']
    assert digest(CI) == value['common_checker_sha256'] == CI_SHA
    assert digest(run / 'plan.json') == value['plan_sha256']
    assert digest(run / 'selected-inputs.sqlite3') == value['selected_sqlite_sha256']
    plan = small_json(run / 'plan.json')
    assert plan['source_sha256'] == ROOT_SHAS and plan['roots'] == ROOTS
    assert plan['expected_owned_import_edges'] == value['expected_owned_import_edges'] == OWNED_EDGES
    db = sqlite3.connect('file:' + str(run / 'selected-inputs.sqlite3') + '?mode=ro', uri=True)
    db.execute('PRAGMA cache_size=-2048')
    db.execute('PRAGMA mmap_size=0')

    def unchanged():
        for path, expected in db.execute('SELECT path,sha FROM files'):
            if not Path(path).is_file() or digest(path) != expected:
                return False, path
        for path, original, expected in db.execute('SELECT path,source,sha FROM links'):
            if not Path(path).is_symlink() or os.readlink(path) != original or digest(path) != expected:
                return False, path
        return True, None

    stable, bad = unchanged()
    assert stable, ('prepared dependency changed before compilation', bad)
    for root in ROOTS:
        stem = run / 'strict' / root.replace('.', '/')
        assert not list(stem.parent.glob(stem.name + '.*')), ('fresh owned output already present', root)
    os.environ.update(value['environment'])
    ci = load_module('d032_common_ci_check', CI)
    write(run / 'summary.json', {'status': 'running-six-fresh-owned-roots', 'acceptance': 'none',
                                'qualification_sha256': expected_qualification})
    started = time.time()
    code = ci._strict_check_seeded(REPO, BASE / 'build', run / 'plan.json', run, 2000)
    stable, bad = unchanged()
    result = small_json(run / 'strict-results.json')['records']
    assert {r['module'] for r in result} == set(ROOTS) and len(result) == 6
    passed = [r['module'] for r in result if r['status'] == 'passed']
    failed = [r['module'] for r in result if r['status'] == 'failed']
    blocked = [r['module'] for r in result if r['status'] == 'blocked-by-failed-owned-import']
    complete = all(set(r['outputs_sha256']) == {
        'strict/' + r['module'].replace('.', '/') + suffix for suffix in SUFFIXES}
        for r in result if r['status'] == 'passed')
    all_passed = len(passed) == 6 and complete
    summary = {'status': 'six-fresh-owned-roots-passed' if code == 0 and stable and all_passed else 'partial-or-failed',
               'exit_code': code, 'inherited_inputs_stable': stable, 'changed_input': bad,
               'all_passed_outputs_complete': complete, 'passed_roots': passed,
               'failed_roots': failed, 'blocked_roots': blocked,
               'elapsed_seconds': time.time() - started,
               'python_peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
               'qualification_sha256': expected_qualification,
               'acceptance': 'fresh implementation progress in one old context; complete audit and original-contract review still required'}
    write(run / 'summary.json', summary)
    db.close()
    print(json.dumps(summary, sort_keys=True), flush=True)
    return 0 if code == 0 and stable and all_passed else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--prepare-only', action='store_true')
    ap.add_argument('--check-run', type=Path)
    ap.add_argument('--qualification-sha256')
    args = ap.parse_args()
    if args.check_run:
        assert args.qualification_sha256 and not args.prepare_only
        return check(args.check_run, args.qualification_sha256)
    assert args.qualification_sha256 is None
    run, pin = prepare()
    if args.prepare_only:
        return 0
    os.execv(sys.executable, [sys.executable, str(run / 'driver.py'), '--check-run', str(run),
                             '--qualification-sha256', pin])


if __name__ == '__main__':
    raise SystemExit(main())
