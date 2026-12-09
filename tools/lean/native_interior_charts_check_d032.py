#!/usr/bin/env python3
"""Compile task-owned roots with the repository's unchanged strict checker.

Compatible hosted dependency sources and every six-file compiled companion
are checked against the original native source graph and inherited inventory.
All outputs are private. This produces compiler evidence, not acceptance.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

BASE = Path('/home/agent/jain-d032')
REPO = BASE / 'repo'
CHECKPOINT = Path('/workspace/library-files/jain-39a2-intermediate-cache/hosted-packets/hosted-0ac9/evidence')
RECOVERED = Path('/workspace/library-files/jain-39a2-intermediate-cache/recovery/bodies/.lake/build/lib/lean')
PACKAGES = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages')
COMPILER = Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain/bin/lean')
EXPECTED_COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
SUPPLEMENT = Path('/workspace/library-files/jain-ba51-checkpoint-recovery')
CURRENT = Path('/workspace/library-files/jain-ba51-current-cache-recovery')
CURRENT_INDEX_SHA256 = 'a302e4bbf395baf257d95c47f59b68823eab14aa71a686f88fbcf77cb3d86883'
HASH_CACHE = BASE / 'verified-hash-cache-current.json'
HASHES = json.loads(HASH_CACHE.read_text()) if HASH_CACHE.exists() else {}

def sha(path):
    p = Path(path)
    s = p.stat()
    key = str(p)
    stamp = [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns]
    if key not in HASHES or HASHES[key]['stat'] != stamp:
        with p.open('rb') as f:
            HASHES[key] = {'stat': stamp, 'sha256': hashlib.file_digest(f, 'sha256').hexdigest()}
    return HASHES[key]['sha256']

def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')

def source(module):
    return REPO / (module.replace('.', '/') + '.lean')

def imports(path):
    return re.findall(r'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)', path.read_text())

def main(requested, qualification_only=False):
    assert requested and all(x.startswith('JainFirst.') for x in requested)
    assert sha(COMPILER) == EXPECTED_COMPILER
    graph_path = CHECKPOINT / 'control/source-graph.json'
    inventory_path = CHECKPOINT / 'run/strict-inherited.json'
    graph = json.loads(graph_path.read_text())
    inventory = json.loads(inventory_path.read_text())
    assert inventory['inputs_stable'] is True
    borrowed = {}
    for rec in inventory['borrowed'].values():
        marker = '/.lake/build/lib/lean/'
        assert marker in rec['source']
        relative = rec['source'].split(marker, 1)[1]
        borrowed[relative] = rec['sha256']
    order, seen = [], set()
    def visit(m):
        if m in seen:
            return
        seen.add(m)
        p = source(m)
        assert p.is_file(), ('missing project source', m)
        for dep in imports(p):
            if dep.startswith('JainFirst.'):
                visit(dep)
        order.append(m)
    for m in requested:
        visit(m)
    supplemental = json.loads((SUPPLEMENT / 'qualification.json').read_text())
    supplement_index = json.loads((SUPPLEMENT / 'index/index.json').read_text())
    assert sha(SUPPLEMENT / 'index/index.json') == supplemental['index_sha256']
    assert supplemental['compiler_sha256'] == EXPECTED_COMPILER
    assert supplement_index['inputs_stable'] is True
    objects, origins, source_hashes = {}, {}, {m: sha(source(m)) for m in order}
    cached = set()
    for m in order:
        if m in graph['modules'] and sha(source(m)) == graph['modules'][m]['source_sha256'] and m not in requested:
            origins[m] = 'hosted-0ac9-native-source-graph'
            cached.add(m)
            for ext in SUFFIXES:
                rel = m.replace('.', '/') + ext
                objects[rel] = (RECOVERED / rel, borrowed[rel])
        elif m in supplemental['qualified'] and source_hashes[m] == supplemental['qualified'][m]['source_sha256'] and m not in requested:
            rec = supplement_index['records'][m]
            assert source_hashes[m] == rec['source_sha256']
            origins[m] = 'ba51-source-import-output-qualified-checkpoint'
            cached.add(m)
            for ext in SUFFIXES:
                rel = m.replace('.', '/') + ext
                objects[rel] = (SUPPLEMENT / 'recovered/namespace' / rel, rec['artifacts_sha256']['namespace/' + rel])
    # Requalify original exported records in a new private namespace. Some
    # old qualifications stopped solely because a different peer output already
    # occupied its namespace. Such a collision never grants acceptance: we still
    # verify this index, source, full dependency closure, all six artifacts, and
    # every original imported byte below; no peer path is overwritten.
    assert supplement_index['compiler_sha256'] == EXPECTED_COMPILER
    for name, expected in supplement_index['pinned_inputs_sha256'].items():
        assert sha(REPO / name) == expected, ('supplement configuration differs', name)
    for m in order:
        if m in cached or m in requested:
            continue
        rec = supplement_index['records'].get(m)
        if rec is None or rec['source_sha256'] != source_hashes[m]:
            continue
        original_source = SUPPLEMENT / 'recovered' / rec['source_path']
        assert original_source.is_file() and sha(original_source) == source_hashes[m]
        expected_artifacts = {'namespace/' + m.replace('.', '/') + ext for ext in SUFFIXES}
        assert set(rec['artifacts_sha256']) == expected_artifacts
        origins[m] = 'ba51-requalified-private-source-import-output-checkpoint'
        cached.add(m)
        for ext in SUFFIXES:
            rel = m.replace('.', '/') + ext
            objects[rel] = (SUPPLEMENT / 'recovered/namespace' / rel,
                            rec['artifacts_sha256']['namespace/' + rel])
    # Authenticate the newer source/import/output-qualified packet. It remains
    # dependency acceleration only; requested roots are always compiled fresh.
    current_auth = json.loads((CURRENT / 'packet-authentication.json').read_text())
    assert current_auth['index_sha256'] == CURRENT_INDEX_SHA256
    assert sha(CURRENT / 'index/index.json') == CURRENT_INDEX_SHA256
    current_index = json.loads((CURRENT / 'index/index.json').read_text())
    assert current_index['inputs_stable'] is True
    assert current_index['compiler_sha256'] == EXPECTED_COMPILER
    assert current_auth['compiler_sha256'] == EXPECTED_COMPILER
    for name, expected in current_index['pinned_inputs_sha256'].items():
        assert sha(REPO / name) == expected, ('current packet configuration differs', name)
    for m in order:
        if m in cached or m in requested:
            continue
        rec = current_index['records'].get(m)
        if rec is None or rec['source_sha256'] != source_hashes[m]:
            continue
        original_source = CURRENT / 'recovered' / rec['source_path']
        assert original_source.is_file() and sha(original_source) == source_hashes[m]
        expected_artifacts = {'namespace/' + m.replace('.', '/') + ext for ext in SUFFIXES}
        assert set(rec['artifacts_sha256']) == expected_artifacts
        origins[m] = 'ba51-current-source-import-output-qualified-checkpoint'
        cached.add(m)
        for ext in SUFFIXES:
            rel = m.replace('.', '/') + ext
            objects[rel] = (CURRENT / 'recovered/namespace' / rel,
                            rec['artifacts_sha256']['namespace/' + rel])
    # A prior successful task-owned root can become an unchanged dependency.
    # Requested roots are always fresh. Check every source in its closure, all
    # prior actual imports, and each output before reusing a successful receipt.
    for previous in reversed(sorted((BASE / 'build').glob('*/strict-results.json'))):
        prior_run = previous.parent
        records = json.loads(previous.read_text())['records']
        qualification = json.loads((prior_run / 'qualification.json').read_text())
        prior_plan = json.loads((prior_run / 'plan.json').read_text())
        prior_sources = {**qualification['inherited_module_sources_sha256'], **prior_plan['source_sha256']}
        prior_sources.update(qualification.get('all_project_sources_sha256', {}))
        for rec in records:
            m = rec['module']
            if m not in seen or m in cached or m in requested or rec['status'] != 'passed':
                continue
            if rec['source_sha256'] != source_hashes[m] or not rec['inputs_stable']:
                continue
            if rec['compiler_sha256'] != EXPECTED_COMPILER:
                continue
            closure = set()
            def closure_visit(dep):
                if dep in closure:
                    return
                closure.add(dep)
                for d in imports(source(dep)):
                    if d.startswith('JainFirst.'):
                        closure_visit(d)
            closure_visit(m)
            if any(prior_sources.get(d) != source_hashes[d] for d in closure):
                continue
            if not all(Path(p).is_file() and sha(p) == h for p, h in rec['imports_sha256'].items()):
                continue
            if not all((prior_run / p).is_file() and sha(prior_run / p) == h for p, h in rec['outputs_sha256'].items()):
                continue
            if sha(prior_run / 'logs' / (m + '.log')) != rec['log_sha256']:
                continue
            cached.add(m)
            origins[m] = 'own-successful-receipt:' + str(previous)
            for ext in SUFFIXES:
                rel = m.replace('.', '/') + ext
                original = prior_run / 'strict' / rel
                assert original.is_file()
                objects[rel] = (original, rec['outputs_sha256']['strict/' + rel])
    # Never retain an artifact whose current project dependency needs rebuilding.
    for m in order:
        if m in cached and any(d.startswith('JainFirst.') and d not in cached for d in imports(source(m))):
            cached.remove(m)
    inherited = [m for m in order if m in cached]
    fresh = [m for m in order if m not in cached]
    run = BASE / 'build' / str(time.time_ns())
    run.mkdir(parents=True)
    private = run / 'strict'
    private.mkdir()
    expectations = {}
    for m in inherited:
        for ext in SUFFIXES:
            rel = m.replace('.', '/') + ext
            original, expected = objects[rel]
            assert original.is_file(), ('missing artifact', str(original))
            actual = sha(original)
            assert actual == expected, ('artifact differs', str(original))
            expectations[str(original)] = actual
            target = private / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(original)
    # The supplementary checkpoint records the exact imported bytes. Rebind
    # those paths to this private namespace and the pinned external packages.
    for m in inherited:
        if origins[m] != 'ba51-source-import-output-qualified-checkpoint':
            continue
        for original, expected in supplement_index['records'][m]['imports_sha256'].items():
            if '/.lake/packages/' in original:
                p = PACKAGES / original.split('/.lake/packages/', 1)[1]
            elif '/.lake/build/lib/lean/' in original:
                p = private / original.split('/.lake/build/lib/lean/', 1)[1]
            elif '/lib/lean/' in original:
                p = COMPILER.parent.parent / 'lib/lean' / original.split('/lib/lean/', 1)[1]
            else:
                raise ValueError(('unmapped supplemental input', original))
            if not p.exists() and p.suffix == '.ilean':
                qualified = supplemental['qualified'][m]['imports'][original]
                assert qualified.get('metadata_only') and qualified['sha256'] == expected, ('missing non-optional input', m, original, str(p), qualified)
                continue
            assert p.is_file() and sha(p) == expected, ('supplement input differs', m, str(p))
            expectations[str(p)] = expected
    for m in inherited:
        if origins[m] != 'ba51-requalified-private-source-import-output-checkpoint':
            continue
        for original, expected in supplement_index['records'][m]['imports_sha256'].items():
            if '/.lake/packages/' in original:
                p = PACKAGES / original.split('/.lake/packages/', 1)[1]
            elif '/.lake/build/lib/lean/' in original:
                p = private / original.split('/.lake/build/lib/lean/', 1)[1]
            elif '/lib/lean/' in original:
                p = COMPILER.parent.parent / 'lib/lean' / original.split('/lib/lean/', 1)[1]
            else:
                raise ValueError(('unmapped requalified supplement input', m, original))
            assert p.is_file() and sha(p) == expected, ('requalified supplement input differs', m, str(p))
            expectations[str(p)] = expected
    # Verify actual imported bytes of every newer borrowed module against its
    # authenticated compilation record, in the same private namespace used now.
    for m in inherited:
        if origins[m] != 'ba51-current-source-import-output-qualified-checkpoint':
            continue
        for original, expected in current_index['records'][m]['imports_sha256'].items():
            if '/.lake/packages/' in original:
                p = PACKAGES / original.split('/.lake/packages/', 1)[1]
            elif '/.lake/build/lib/lean/' in original:
                p = private / original.split('/.lake/build/lib/lean/', 1)[1]
            elif '/lib/lean/' in original:
                p = COMPILER.parent.parent / 'lib/lean' / original.split('/lib/lean/', 1)[1]
            else:
                raise ValueError(('unmapped current packet input', m, original))
            assert p.is_file() and sha(p) == expected, ('current packet input differs', m, str(p))
            expectations[str(p)] = expected
    provenance = json.loads((CHECKPOINT / 'control/provenance.json').read_text())
    for conf in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
        assert sha(REPO / conf) == provenance['common_helpers'][conf], ('configuration changed', conf)
    manifests = json.loads((REPO / 'lake-manifest.json').read_text())['packages']
    package_sources, package_outputs, revisions = [], [], {}
    for pkg in manifests:
        p = PACKAGES / pkg['name']
        rev = subprocess.check_output(['git', '-C', str(p), 'rev-parse', 'HEAD'], text=True).strip()
        assert rev == pkg['rev'], ('package revision differs', pkg['name'])
        revisions[pkg['name']] = rev
        package_sources.append(str(p))
        built = p / '.lake/build/lib/lean'
        if built.is_dir():
            assert not (built / 'JainFirst').exists()
            package_outputs.append(str(built))
    ci_path = REPO / 'tools/lean/ci.py'
    gate_path = REPO / 'tools/lean/lean_gate.py'
    assert sha(ci_path) == provenance['common_helpers']['tools/lean/ci.py']
    assert sha(gate_path) == provenance['common_helpers']['tools/lean/lean_gate.py']
    executable_gate = BASE / 'lean-gate'
    executable_gate.write_bytes(gate_path.read_bytes())
    executable_gate.chmod(0o755)
    spec = importlib.util.spec_from_file_location('jain_common_ci', ci_path)
    ci = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ci)
    plan = ci.plan(REPO, roots=fresh)
    # Preserve the source dependency order so the first task-owned lemmas are
    # checked before unrelated later prerequisites in this same closure.
    plan['roots'] = fresh
    plan['action'] = 'ordinary-low-dimensional-compactification--boundary-interior-charts'
    plan['audits'] = [m for m in requested if m.endswith(('Audit', 'AuditD032'))]
    write(run / 'plan.json', plan)
    env = {
        'LEAN_PATH': os.pathsep.join([str(private), *package_outputs]),
        'LEAN_SRC_PATH': os.pathsep.join([str(REPO), *package_sources, str(COMPILER.parent.parent / 'src/lean')]),
        'JAIN_REAL_LEAN': str(COMPILER),
        'JAIN_LEAN_SLOTS': str(BASE / 'worker-slots'),
        'JAIN_LEAN_JOBS': '1',
        'JAIN_LEAN_MEMORY_MIB': '4000',
        'LEAN': str(executable_gate),
    }
    write(run / 'qualification.json', {
        'acceptance': 'compiler-evidence-only-independent-audit-and-original-contract-review-required',
        'checkpoint': str(CHECKPOINT), 'source_graph_sha256': sha(graph_path),
        'inventory_sha256': sha(inventory_path), 'compiler_sha256': sha(COMPILER),
        'inherited_module_sources_sha256': {m: sha(source(m)) for m in inherited},
        'all_project_sources_sha256': source_hashes,
        'dependency_origins': {m: origins[m] for m in inherited},
        'supplement_qualification_sha256': sha(SUPPLEMENT / 'qualification.json'),
        'supplement_index_sha256': sha(SUPPLEMENT / 'index/index.json'),
        'inherited_artifacts_sha256': expectations, 'package_revisions': revisions,
        'current_packet_authentication_sha256': sha(CURRENT / 'packet-authentication.json'),
        'current_packet_index_sha256': sha(CURRENT / 'index/index.json'),
        'fresh_modules': fresh, 'requested_roots': requested,
        'common_checker_sha256': sha(ci_path), 'driver_sha256': sha(Path(__file__)),
        'environment': env,
    })
    (run / 'driver.py').write_bytes(Path(__file__).read_bytes())
    write(BASE / 'latest-build.json', {'run': str(run), 'requested_roots': requested})
    print('Qualified', len(inherited), 'source-identical checkpoint dependencies;', len(fresh), 'fresh modules; run', run, flush=True)
    if qualification_only:
        stable = all(sha(p) == h for p, h in expectations.items())
        write(run / 'summary.json', {
            'status': 'dependency-qualification-only-no-compilation-performed',
            'inherited_inputs_stable': stable, 'requested_roots': requested,
            'fresh_modules': fresh, 'acceptance': 'none',
        })
        print('Dependency qualification only; compilation not performed.', flush=True)
        return 0 if stable else 1
    os.environ.update(env)
    code = ci._strict_check_seeded(REPO, BASE / 'build', run / 'plan.json', run, 4000)
    stable = all(sha(p) == h for p, h in expectations.items())
    write(run / 'summary.json', {'exit_code': code, 'inherited_inputs_stable': stable,
        'requested_roots': requested, 'fresh_modules': fresh,
        'acceptance': 'compiler-evidence-only-independent-audit-and-original-contract-review-required'})
    return code if stable else 1

if __name__ == '__main__':
    try:
        qualification_only = sys.argv[1:2] == ['--qualify-only']
        code = main(sys.argv[2:] if qualification_only else sys.argv[1:], qualification_only)
    finally:
        temporary = HASH_CACHE.with_suffix('.' + str(os.getpid()) + '.tmp')
        temporary.write_text(json.dumps(HASHES, sort_keys=True))
        temporary.replace(HASH_CACHE)
    raise SystemExit(code)
