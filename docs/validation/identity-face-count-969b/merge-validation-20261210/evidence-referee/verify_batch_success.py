#!/usr/bin/env python3
"""Independent PR262 batch bootstrap/round/final-status evidence checker.

No Lean, Lake, network, cache restore or receipt rewriting. Provider ZIP hashes
and reviewed initial controller/source commits must be supplied by the root.
Only this review directory receives results. Original single-run checker stays
unchanged; its source-inventory/audit/JSON utility functions are reused.
"""
from __future__ import annotations

import argparse
import copy
from collections import Counter
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('original_pr262_audit_utilities', HERE / 'verify_compact_success.py')
C = importlib.util.module_from_spec(spec); spec.loader.exec_module(C)
PREFIX, FACETS, require, js, sha = C.PREFIX, C.FACETS, C.require, C.js, C.sha
BASE_SOURCE = 'f9ccd27a11c68d222df58a1ac7364c8c2d800565'
BASE_CONTROL_COMMIT = 'e138ae8376fdeae98cf7f66857b1c5085a494f7d'
BASE_CONTROL_BLOB = 'ef68a516a63e82425fd6353eee1c45427fc6cba4'
BASE_CONTROL_SHA = '0a27c8aefdd2dae11470de64cd8a5fb1f4c6d376381b8fc2a7f618d4db30d59b'
POLICY_PATH = 'ci/cache-transport/identity-face-batch-policy.json'
SOURCE_BRANCH = 'codex/pr262-merge-validation-20261210'
CONTROL_BRANCH = 'codex/pr262-bounded-check-20261210-codex'
EXTRAS = {PREFIX + 'ExactConjugacy': {
    'JainFirst.Pairwise.CobordismFixedBoundaryRetraction', 'Mathlib.Basic.Real.Basic',
    'Mathlib.Geometry.Manifold.IsManifold.Basic'}}
OLD_SCRIPTS = {
    '.github/scripts/identity-face-check-969b.py': 'b54848d838be914826f46bc133f96d7bf0237f8b5f5d37a319119c7ea174eff7',
    '.github/scripts/identity-face-restore-969b.py': 'd8afbb33aabb54435836bd154a0e8e493c7ca2ea71be90b48f7137a5b79f3047'}
EP = 'proof-evidence/'


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def git(*args):
    return subprocess.check_output(['git', '--no-optional-locks', '-c', 'core.fsmonitor=false', *args], cwd=C.REPO)


def project_tree(commit):
    result = {}
    for row in git('ls-tree', '-r', '-z', commit, '--', 'JainFirst.lean', 'JainFirst').split(b'\0'):
        if not row: continue
        header, path = row.split(b'\t', 1)
        if path.endswith(b'.lean'): result[path.decode()] = header.decode().split()
    return result


def control_rules(base, candidate, allowed_baseline):
    require(re.fullmatch(r'[0-9a-f]{40}', candidate.get('source_commit', '')), 'Full immutable proof SHA required')
    require(set(candidate) == set(base) and set(candidate['modules']) == set(base['modules']), 'Control schema/module inventory changed')
    normalized = copy.deepcopy(candidate); normalized['source_commit'] = base['source_commit']
    owners = base['proof']['expected']['roots']
    for module in owners:
        r = candidate['modules'][module]
        require(set(r) == {'git_blob', 'sha256', 'imports'}, 'Owned module record keys changed')
        old = set(base['modules'][module]['imports']); new = r['imports']; extra = EXTRAS.get(module, set())
        require(isinstance(new, list) and new == sorted(set(new)) and old <= set(new) <= old | extra,
                'Existing imports changed or addition escaped the three-name exception')
        require(extra <= allowed_baseline, 'Extra import not in authenticated baseline closure')
        normalized['modules'][module] = base['modules'][module]
    require(normalized == base, 'Audit/donor/config/warmup/manifest/nonowned/control policy changed')


def source_bindings(control, z=None):
    source, snapshots = {}, {}
    commit = control['source_commit']
    for m, r in control['modules'].items():
        path = m.replace('.', '/') + '.lean'; b = C.git_content(commit, path)
        require(C.git_blob(b) == r['git_blob'] and sha(b) == r['sha256'] and C.imports(b.decode()) == r['imports'],
                'Immutable source/import binding differs: ' + m)
        source[m] = b; snapshots['source-snapshots/' + path] = b
    for path, digest in control['configuration_sha256'].items():
        b = C.git_content(commit, path); require(sha(b) == digest, 'Pinned source controller/config differs')
        snapshots['source-snapshots/' + path] = b
    path = control['proof']['contribution']; b = C.git_content(commit, path)
    require(C.git_blob(b) == control['proof']['contribution_git_blob_sha'] and js(b) == control['proof']['expected'],
            'Contribution manifest binding differs')
    snapshots['source-snapshots/' + path] = b
    if z:
        require({n for n in z.namelist() if n.startswith('source-snapshots/')} == set(snapshots), 'Round source snapshot inventory differs')
        for path, b in snapshots.items(): require(z.read(path) == b, 'Archived source bytes differ: ' + path)
    return source


def baseline_closure(base):
    pending = list(base['proof']['expected']['roots'] + base['proof']['expected']['audits'])
    records, fringe, tree = {}, set(), project_tree(BASE_SOURCE)
    process = subprocess.Popen(['git', '-C', str(C.REPO), 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    try:
        while pending:
            m = pending.pop()
            if m in records: continue
            path = m.replace('.', '/') + '.lean'; mode, kind, oid = tree[path]
            require(mode in {'100644', '100755'} and kind == 'blob', 'Nonregular baseline source')
            process.stdin.write((oid + '\n').encode()); process.stdin.flush()
            head = process.stdout.readline().decode().split(); require(head[:2] == [oid, 'blob'], 'Wrong baseline Git object')
            b = process.stdout.read(int(head[2])); require(process.stdout.read(1) == b'\n' and C.git_blob(b) == oid, 'Baseline Git bytes differ')
            imp = C.imports(b.decode())
            records[m] = {'git_blob': C.git_blob(b), 'sha256': sha(b), 'imports': imp}
            pending.extend(d for d in imp if d.startswith('JainFirst.') and d not in records)
            fringe.update(d for d in imp if not d.startswith('JainFirst.'))
    finally:
        process.stdin.close(); process.stdout.close(); process.wait(timeout=10)
    return records, sorted(fringe)


def feedback(z, control, guard, evidence_path, archive_prefix=EP):
    """Reconcile every completed probe/build chain, including prior failures."""
    require(guard['source_commit'] == control['source_commit'] and
            guard['source_sha256'] == {m: r['sha256'] for m, r in control['modules'].items()} and
            guard['source_git_blobs'] == {m: r['git_blob'] for m, r in control['modules'].items()}, 'Guard source map differs')
    require(guard['identity']['compiler_sha256'] == C.COMPILER, 'Compiler identity differs')
    expected = control['proof']['expected']; owners = expected['roots']; owned_set = set(owners + expected['audits'])
    require(guard['requested_roots'] == owners and guard['requested_audits'] == expected['audits'], 'Feedback requested scope differs')
    pending, ordered = set(owners), []
    while pending:
        ready = sorted(m for m in pending if not (set(control['modules'][m]['imports']) & pending))
        require(ready, 'Owned source import cycle'); ordered += ready; pending -= set(ready)
    labels = {'owned-%02d-%s' % (i, m.rsplit('.', 1)[-1]): m for i, m in enumerate(ordered, 1)}
    expected_probes = {label: sorted(set(control['modules'][m]['imports']) - {'Lean'}) for label, m in labels.items()}
    for stage in control['warmup_stages']:
        ms = stage['modules']
        expected_probes['stage-' + stage['name']] = sorted({d for m in ms for d in control['modules'][m]['imports'] if d not in ms and d != 'Lean'})
    expected_probes['complete-owned-import-boundary'] = sorted({d for m in owned_set for d in control['modules'][m]['imports'] if d not in owned_set and d != 'Lean'})
    probes = C.indexed(guard.get('probes', []), 'name', 'probe')
    for label, p in probes.items():
        require(label in expected_probes and p['modules'] == expected_probes[label], 'Feedback probe escaped exact current import scope')
        require(sha(z.read(archive_prefix + 'probes/' + label + '.log')) == p['log_sha256'], 'Probe log hash differs')
        require(p['command'] == ['lake', '--no-ansi', '--wfail', '--no-build', 'build'] +
                ['+' + m + ':olean' for m in p['modules']], 'Non-native no-build probe')
    builds = guard.get('warmups', []) + guard.get('owned_results', [])
    if guard.get('full_fresh', {}).get('name'): builds += [guard['full_fresh']]
    checked = []
    for row in builds:
        if row.get('status', '').startswith('blocked-'): continue
        label = row['name']; pb = z.read(archive_prefix + 'plans/' + label + '.json'); p = js(pb)
        require(sha(pb) == row['plan_sha256'] and sha(z.read(archive_prefix + 'logs/' + label + '-build.log')) == row['log_sha256'],
                'Selected plan/build log hash differs')
        require(p['source_commit'] == control['source_commit'] and p['roots'] == row['roots'] and p['whole_project'] is False
                and p['source_sha256'] == {m: control['modules'][m]['sha256'] for m in row['roots']}, 'Build plan source/scope differs')
        run = row['common_latest']['run']; rid = PurePosixPath(run).name
        require(re.fullmatch(r'[0-9]+', rid) and run == evidence_path + '/state/runs/' + rid, 'Unexpected actual common-run path')
        rp = archive_prefix + 'state/runs/' + rid + '/'; summary = js(z.read(rp + 'summary.json'))
        require(js(z.read(rp + 'plan.json')) == p and summary['plan'] == p and summary['identity'] == guard['identity']
                and summary['exit_code'] == row['exit_code'] and summary['status'] == row['common_latest']['status'],
                'Common run plan/identity/outcome differs')
        require(p['audits'] == (control['proof']['expected']['audits'] if row['fresh'] else []), 'Common audit scope differs')
        checked.append({'label': label, 'source': p['source_commit'], 'common_run': run, 'exit_code': row['exit_code'],
                        'plan_sha256': sha(pb), 'log_sha256': row['log_sha256']})
    owned_rows = C.indexed(guard.get('owned_results', []), 'module', 'owned feedback result')
    require(set(owned_rows) <= set(owners), 'Feedback owned module inventory escaped manifest')
    return {'probes': len(probes), 'probe_exit_codes': {n: p['exit_code'] for n, p in probes.items()}, 'builds': checked,
            'guard_status': guard.get('status'), 'guard_exit_code': guard.get('exit_code'),
            'acceptance': guard.get('acceptance'), 'full_fresh': guard.get('full_fresh'),
            'owned_statuses': {m: r['status'] for m, r in owned_rows.items()}}


def fresh(z, control, guard, binding, source):
    expected = control['proof']['expected']; owners = expected['roots']; roots = owners + expected['audits']; rootset = set(roots)
    require(len(owners) == len(set(owners)) == 12 and len(rootset) == 13 and expected['action'] == C.ACTION,
            'Wrong13root contribution scope')
    require(guard['status'] == 'guarded-checks-complete' and guard['exit_code'] == 0 and guard['inputs_stable'] is True
            and guard['acceptance'] == 'fresh-compiler-and-runtime-consistency-results; independent-exhaustive-axiom-and-original-contract-review-required',
            'No completed fresh compiler/runtime result')
    require(guard['requested_roots'] == owners and guard['requested_audits'] == expected['audits'] and
            guard['passed_incremental_owned_roots'] == sorted(owners) and guard['complete_non_owned_boundary'] is True,
            'Owned/nonowned prerequisites incomplete')
    owned_rows = C.indexed(guard['owned_results'], 'module', 'owned result')
    require(set(owned_rows) == set(owners) and all(r['status'] == 'passed' and r['exit_code'] == 0 and r['fresh'] is False
                                                for r in owned_rows.values()), 'Twelve incremental roots did not all pass')
    require(len(guard['warmups']) == len(control['warmup_stages']) == 2, 'Warmup stage inventory differs')
    probes = C.indexed(guard['probes'], 'name', 'probe'); needed = {}
    for stage, r in zip(control['warmup_stages'], guard['warmups']):
        modules = stage['modules']; label = 'stage-' + stage['name']
        require(r['name'] == label and r['roots'] == sorted(modules) and r['status'] == 'passed' and r['exit_code'] == 0,
                'Bounded stage did not pass exact scope')
        needed[label] = sorted({d for m in modules for d in control['modules'][m]['imports'] if d not in modules and d != 'Lean'})
    for row in guard['owned_results']: needed[row['name']] = sorted(set(control['modules'][row['module']]['imports']) - {'Lean'})
    needed['complete-owned-import-boundary'] = sorted({d for m in roots for d in control['modules'][m]['imports'] if d not in rootset and d != 'Lean'})
    require(set(probes) == set(needed) and all(probes[n]['modules'] == ms and probes[n]['exit_code'] == 0 for n, ms in needed.items()),
            'No-build probe scope/completeness differs')
    evidence_path = binding['execution_workspace'] + '/identity-face-969b/proof-evidence'
    build = guard['full_fresh']; run = build['common_latest']['run']; rid = PurePosixPath(run).name
    require(build['fresh'] is True and build['roots'] == sorted(rootset) and build['exit_code'] == 0 and
            run == evidence_path + '/state/runs/' + rid, 'Wrong full fresh contribution run')
    rp = EP + 'state/runs/' + rid + '/'; rb = z.read(rp + 'strict-results.json'); ib = z.read(rp + 'strict-inherited.json')
    results, inherited = js(rb), js(ib)
    runtime = {'fresh_roots': 13, 'imports_and_outputs_rehashed': True, 'strict_results_sha256': sha(rb),
               'strict_inherited_sha256': sha(ib), 'independent_acceptance': False}
    require(guard['runtime_consistency'] == runtime and inherited['inputs_stable'] is True and
            set(inherited['owned_roots']) == rootset and len(inherited['owned_roots']) == 13, 'Fresh runtime/inherited binding differs')
    require(results['audits'] == expected['audits'] and results['acceptance'] == 'compiler-results-only-independent-audit-review-required',
            'Strict acceptance/audit boundary differs')
    records = C.indexed(results['records'], 'module', 'strict root'); require(set(records) == rootset, 'Fresh exact13root inventory differs')
    borrowed = inherited['borrowed']; strict_prefix = run + '/strict/'
    for path, row in borrowed.items():
        require(path.startswith(strict_prefix) and C.safe_relative(path[len(strict_prefix):]), 'Borrowed path outside round namespace')
        rel = path[len(strict_prefix):]
        require(not any(rel.startswith(m.replace('.', '/') + '.') for m in rootset), 'Cached owned output leaked into fresh namespace')
        require(row['source'] == binding['canonical_source_checkout'] + '/.lake/build/lib/lean/' + rel
                and C.digest_string(row['sha256']), 'Borrowed source/digest provenance differs')
    outputs = {run + '/' + p: h for r in records.values() for p, h in r['outputs_sha256'].items()}
    imports_seen, occurrences, seen_owned = {}, Counter(), set(); native_count = 0
    for row in results['records']:
        module = row['module']; stem = module.replace('.', '/')
        require(row['status'] == 'passed' and type(row['exit_code']) is int and row['exit_code'] == 0 and
                row['inputs_stable'] is True and row['source_sha256'] == control['modules'][module]['sha256'] and
                row['compiler_sha256'] == C.COMPILER, 'Fresh row did not pass stable exact source/compiler')
        args = ['-DwarningAsError=true', '-j1', '-M6000', '-o', strict_prefix + stem + '.olean', '-i', strict_prefix + stem + '.ilean',
                binding['canonical_source_checkout'] + '/' + stem + '.lean']
        require(row['compiler_command'] == ['/home/runner/work/_temp/identity-face-969b-toolchain/lean-4.36.0-linux/bin/lean'] + args
                and row['command'] == [evidence_path + '/state/toolchains/' + C.ABI + '/bin/lean'] + args,
                'Strict actual compiler/gate/source/options differ')
        log = z.read(rp + 'logs/' + module + '.log'); require(sha(log) == row['log_sha256'], 'Strict log hash differs')
        require(not re.search(rb'(?m)^(?:error:|warning:)|:\d+:\d+: (?:error|warning):', log), 'Strict warning/error diagnostic')
        require(set(row['outputs_sha256']) == {'strict/' + stem + f for f in FACETS}, 'Incomplete six-facet owned output')
        for path, digest in row['outputs_sha256'].items():
            require(C.safe_relative(path) and sha(z.read(rp + path)) == digest, 'Owned native bytes differ')
            native_count += 1
        require(isinstance(row['imports_sha256'], dict) and row['imports_sha256'], 'Missing imported fingerprints')
        for path, digest in row['imports_sha256'].items():
            require(C.digest_string(digest) and (path not in imports_seen or imports_seen[path] == digest), 'Unstable/malformed imported fingerprint')
            imports_seen[path] = digest
            if path in borrowed:
                require(borrowed[path]['sha256'] == digest, 'Borrowed direct imported fingerprint differs'); occurrences['borrowed_project'] += 1
            elif path.startswith(strict_prefix):
                require(outputs.get(path) == digest, 'Fresh owned import has no matching raw output')
                owner = next((m for m in rootset if path.startswith(strict_prefix + m.replace('.', '/') + '.')), None)
                require(owner in seen_owned, 'Fresh owned dependency was not compiled earlier'); occurrences['earlier_fresh_owned'] += 1
            elif path.startswith(binding['canonical_source_checkout'] + '/.lake/packages/'):
                rel = path.split('/.lake/packages/', 1)[1]
                require(C.safe_relative(rel) and '/.lake/build/lib/lean/' in rel, 'Unexpected locked package input path')
                occurrences['locked_package_original_runtime_rehashed'] += 1
            elif path.startswith('/home/runner/work/_temp/identity-face-969b-toolchain/lean-4.36.0-linux/lib/lean/'):
                require(C.safe_relative(path.split('/lib/lean/', 1)[1]), 'Unexpected pinned SDK input path')
                occurrences['pinned_sdk_original_runtime_rehashed'] += 1
            else: raise ValueError('Unclassified raw imported artifact path: ' + path)
        seen_owned.add(module)
    require(native_count == 78 and {n for n in z.namelist() if '/strict/' in n} ==
            {rp + 'strict/' + m.replace('.', '/') + f for m in rootset for f in FACETS}, 'Native strict artifact inventory differs')
    required, contracts, private = C.source_inventory(source, owners, source[PREFIX + 'Audit'].decode())
    audit = C.audit_rows(z.read(rp + 'logs/' + PREFIX + 'Audit.log'), required, contracts, owners, private)
    return {'fresh_roots': len(records), 'fresh_logs_rehashed': len(records), 'owned_native_facets_rehashed': native_count,
            'actual_run_path': run, 'runtime_consistency': runtime, 'borrowed_entries': len(borrowed),
            'distinct_imported_fingerprints': len(imports_seen), 'import_occurrences': dict(occurrences), 'audit': audit,
            'full_imported_fingerprints': imports_seen, 'strict_results_bytes': rb, 'strict_inherited_bytes': ib,
            'strict_results_sha256': sha(rb), 'strict_inherited_sha256': sha(ib)}


def verify(args):
    require(re.fullmatch(r'[0-9a-f]{40}', args.initial_event_commit) and re.fullmatch(r'[0-9a-f]{40}', args.source_commit), 'Full expected source/controller commits required')
    require(len(args.round) == len(args.round_sha256) and 0 <= len(args.round) <= 4 and
            (args.bootstrap_only or args.round), 'Supply all1..Nrounds and their provider hashes')
    require(not args.feedback_only or (not args.bootstrap_only and not args.require_final),
            'Feedback-only mode cannot assert bootstrap-only or require final proof success')
    bz, bi = C.zip_packet(args.bootstrap, args.bootstrap_sha256)
    initial = js(bz.read('initial-binding.json')); boot_state = js(bz.read('batch-state.json'))
    require(initial['initial_event_commit'] == boot_state['initial_event_commit'] == args.initial_event_commit and
            initial['run_id'] == boot_state['run_id'] == str(args.run_id) and initial['attempt'] == boot_state['attempt'] == str(args.attempt),
            'Bootstrap event/run/attempt binding differs')
    pb = C.git_content(args.initial_event_commit, POLICY_PATH); policy = js(pb)
    require(policy['controller_branch'] == CONTROL_BRANCH and policy['proof_branch'] == SOURCE_BRANCH and policy['max_rounds'] == 4,
            'Wrong batch branch/round policy')
    require(policy['authenticated_baseline_source'] == BASE_SOURCE and
            policy['authenticated_baseline_control_commit'] == BASE_CONTROL_COMMIT and
            policy['authenticated_baseline_control_git_blob'] == BASE_CONTROL_BLOB and
            policy['authenticated_baseline_control_sha256'] == BASE_CONTROL_SHA and
            policy['unchanged_original_scripts_sha256'] == OLD_SCRIPTS and
            policy['allowed_owned_import_additions'] == {k: sorted(v) for k, v in EXTRAS.items()},
            'Immutable policy baseline/original algorithm/import exceptions differ')
    require(initial['policy_sha256'] == boot_state['policy_sha256'] == sha(encoded(policy)), 'Initial policy hash differs')
    code = initial['fixed_code']; expected_paths = {policy[k] for k in ['fixed_check_script', 'fixed_restore_script', 'batch_script', 'rules_script', 'policy_path', 'workflow_path']}
    require(set(code) == expected_paths and boot_state['fixed_code'] == code, 'Initial fixed code inventory differs')
    for path, r in code.items():
        b = C.git_content(args.initial_event_commit, path)
        require(sha(b) == r['sha256'] and C.git_blob(b) == r['git_blob'], 'Archived initial executed code differs')
        if path in OLD_SCRIPTS: require(sha(b) == OLD_SCRIPTS[path], 'Original check/restore algorithm changed')
    baseb = C.git_content(BASE_CONTROL_COMMIT, C.CONTROL); base = js(baseb)
    require(C.git_blob(baseb) == BASE_CONTROL_BLOB and sha(baseb) == BASE_CONTROL_SHA and base['source_commit'] == BASE_SOURCE
            and initial['baseline_control'] == boot_state['baseline_control'] == base, 'Authenticated baseline control differs')
    initialb = C.git_content(args.initial_event_commit, C.CONTROL); ic = js(initialb)
    require(initial['initial_control'] == boot_state['initial_control'] == ic and
            initial['initial_control_git_blob'] == boot_state['initial_control_git_blob'] == C.git_blob(initialb), 'Initial source-control Git blob/data differs')
    invb = bz.read('bootstrap/inventory.json'); inv = js(invb)
    require({n for n in bz.namelist() if n.startswith('bootstrap/')} == {'bootstrap/' + n for n in inv} | {'bootstrap/inventory.json'},
            'Bootstrap safe inventory incomplete or has unexpected members')
    require(set(bz.namelist()) == {'bootstrap/' + n for n in inv} |
            {'bootstrap/inventory.json', 'initial-binding.json', 'batch-state.json'}, 'Unexpected bootstrap artifact member')
    for name, row in inv.items():
        b = bz.read('bootstrap/' + name); require(C.safe_relative(name) and len(b) == row['bytes'] and sha(b) == row['sha256'], 'Bootstrap member bytes differ')
    require(boot_state['bootstrap_inventory_sha256'] == sha(invb), 'Bootstrap inventory hash differs')
    closure, fringe = baseline_closure(base); cl = js(bz.read('bootstrap/baseline-import-closure.json'))
    require(cl == {'sources': closure, 'external_fringe': fringe}, 'Actual authenticated baseline source closure differs')
    allowed = set(closure) | set(fringe)
    require(boot_state['baseline_allowed_imports'] == sorted(allowed) and boot_state['baseline_project_tree'] == project_tree(BASE_SOURCE),
            'Bootstrap full source tree/import closure differs')
    control_rules(base, ic, allowed); source_bindings(ic)
    markerb = bz.read('bootstrap/donor-checkpoint.json'); marker = js(markerb)
    require(sha(markerb) == 'c560f25bf2880fc5805386696047f11a4f0fc7fd8471cb875c4538d4f5e6379c', 'Original authenticated donor marker changed')
    donor = js(bz.read('bootstrap/donor.json')); ready = js(bz.read('bootstrap/restore-ready.json'))
    require(donor['marker_sha256'] == sha(markerb) and donor['checkpoint_sha256'] == base['donor']['checkpoint_sha256'] and
            donor['run']['id'] == ready['donor_run'] == base['donor']['run'] and donor['artifact']['id'] == ready['donor_artifact'] == base['donor']['artifact'],
            'Authenticated donor/current restore identity differs')
    for file, digest in [('donor-progress-evidence.zip', base['donor']['diagnostic_zip_sha256']), ('donor-progress-status.zip', base['donor']['status_zip_sha256'])]:
        require(sha(bz.read('bootstrap/' + file)) == digest, 'Original donor progress evidence changed')
    require(marker['identity'] == ready['identity'] and ready['source_commit'] == ic['source_commit'] and ready['abi_key'] == C.ABI, 'Bootstrap source/ABI/compiler differs')
    manifest = js(C.git_content(ic['source_commit'], 'lake-manifest.json'))
    require(ready['package_heads'] == {p['name']: p['rev'] for p in manifest['packages']}, 'Locked package heads differ')
    if args.bootstrap_only:
        require(not args.round and not args.status and not args.require_final and args.source_commit == ic['source_commit'],
                'Bootstrap-only mode cannot assert a round/final success')
        return {'review': 'independent authenticated batch bootstrap preflight passed', 'run_id': args.run_id,
                'attempt': args.attempt, 'initial_event_commit': args.initial_event_commit,
                'source_commit': ic['source_commit'], 'bootstrap_packet': bi, 'initial_fixed_code': code,
                'bootstrap_inventory_sha256': sha(invb), 'baseline_project_closure': len(closure),
                'baseline_external_fringe': len(fringe), 'donor_marker_sha256': sha(markerb),
                'restored_identity': ready['identity'], 'locked_package_heads': ready['package_heads'],
                'archive_receipts_rewritten': False, 'mathematical_acceptance': 'none; no round/freshAudit checked'}
    rounds, previous_binding, success = [], None, None
    for number, (path, digest) in enumerate(zip(args.round, args.round_sha256), 1):
        z, zi = C.zip_packet(path, digest); binding = js(z.read('round-binding.json')); result = js(z.read('round-result.json'))
        expected_view = C.REMOTE + '/batch-private/round-%02d' % number
        require(binding['schema'] == 'pr262-round-binding/v1' and binding['round'] == number and binding['initial_event_commit'] == args.initial_event_commit
                and binding['source_branch'] == SOURCE_BRANCH and binding['controller_branch'] == CONTROL_BRANCH and binding['fixed_code'] == code
                and binding['policy_sha256'] == sha(encoded(policy)) and binding['bootstrap_inventory_sha256'] == sha(invb), 'Round controller/bootstrap binding differs')
        require(binding['execution_workspace'] == expected_view and binding['canonical_source_checkout'] == C.SOURCE_PATH
                and binding['state_directory'] == expected_view + '/identity-face-969b/proof-evidence/state'
                and binding['native_cache'] == '/home/runner/work/_temp/identity-face-969b/cache', 'Actual round/source/cache path binding differs')
        require(binding['previous_round_binding_sha256'] == (sha(encoded(previous_binding)) if previous_binding else None), 'Round binding chain differs')
        cb = z.read('control.json'); control = js(cb); data_commit = binding['controller_data_commit']
        require(C.git_blob(cb) == binding['control_git_blob'] and sha(cb) == binding['control_sha256'] and
                cb == C.git_content(data_commit, C.CONTROL) and control['source_commit'] == binding['source_commit'], 'Round actual control Git blob/source differs')
        if number == 1: require(data_commit == args.initial_event_commit and cb == initialb, 'Round1 control not initial event data')
        require(set(git('diff', '--name-only', args.initial_event_commit, data_commit).decode().splitlines()) <= {C.CONTROL}, 'Later helper commit changed more than control JSON')
        for p, row in code.items(): require(C.git_blob(C.git_content(data_commit, p)) == row['git_blob'], 'Later controller code changed')
        control_rules(base, control, allowed); source = source_bindings(control, z)
        t0, t1 = project_tree(BASE_SOURCE), project_tree(control['source_commit'])
        changed = {p for p in set(t0) | set(t1) if t0.get(p) != t1.get(p)}
        require(changed <= {m.replace('.', '/') + '.lean' for m in base['proof']['expected']['roots']}, 'Nonowned project Lean bytes changed')
        ib = z.read('evidence-inventory.json'); inventory = js(ib)
        require({n for n in z.namelist() if n.startswith(EP)} == set(inventory), 'Complete round evidence inventory differs')
        require(set(z.namelist()) == set(inventory) | {n for n in z.namelist() if n.startswith('source-snapshots/')} |
                {'control.json', 'round-binding.json', 'round-result.json', 'supervisor.log', 'evidence-inventory.json'},
                'Unexpected per-round artifact member')
        for p, row in inventory.items():
            b = z.read(p); require(len(b) == row['bytes'] and sha(b) == row['sha256'], 'Round evidence member hash differs')
        require(result['evidence_inventory_sha256'] == sha(ib) and result['command'] == ['python3', C.REMOTE + '/helper/' + policy['fixed_check_script']]
                and sha(z.read('supervisor.log')) == result['log_sha256'] and result['remaining_marked_pids'] == [], 'Round supervisor/worker/export binding differs')
        gb = z.read(EP + 'guard.json'); guard = js(gb)
        require(result['guard_sha256'] == sha(gb) and guard['identity'] == ready['identity'], 'Round guard/compiler bytes differ')
        detail = feedback(z, control, guard, expected_view + '/identity-face-969b/proof-evidence')
        row = {'round': number, 'packet': zi, 'binding': binding, 'result': result, 'guard_sha256': sha(gb), 'feedback': detail}
        if number == len(args.round):
            require(binding['source_commit'] == args.source_commit, 'Target round source differs')
            if args.feedback_only:
                require(result['compiler_success'] is False and result['exit_code'] != 0 and
                        guard['status'] != 'guarded-checks-complete', 'Feedback-only mode requires an unaccepted failed round')
            else:
                require(result['compiler_success'] is True and result['exit_code'] == 0
                        and result['timeout'] is False and result['orphan_cleanup_required'] is False, 'Target round was not a clean successful compiler result')
                success = fresh(z, control, guard, binding, source)
                preserve = HERE / ('batch-run-%s-round-%02d' % (args.run_id, number)); preserve.mkdir(exist_ok=True)
                for name, data in [('round-binding.json', z.read('round-binding.json')), ('control.json', cb), ('guard.json', gb),
                                   ('strict-results.json', success.pop('strict_results_bytes')), ('strict-inherited.json', success.pop('strict_inherited_bytes'))]:
                    (preserve / name).write_bytes(data)
                (preserve / 'all-imported-fingerprints.json').write_bytes(encoded(success.pop('full_imported_fingerprints')))
        else: require(result['compiler_success'] is False, 'A prior successful round should have stopped the batch')
        rounds.append(row); previous_binding = binding
    final_report = {'checked': False, 'reason': 'Final status not supplied yet; compiler round can be reviewed provisionally'}
    if args.status:
        require(args.status_sha256 is not None, 'Supply provider final-status SHA256')
        sz, si = C.zip_packet(args.status, args.status_sha256); state = js(sz.read('batch-state.json'))
        expected_success = None if args.feedback_only else len(rounds)
        expected_status = 'compiler-failed-or-expired' if args.feedback_only else 'compiler-success-review-required'
        require(state['initial_event_commit'] == args.initial_event_commit and state['run_id'] == str(args.run_id) and state['attempt'] == str(args.attempt)
                and state['fixed_code'] == code and state['baseline_control'] == base and state['initial_control'] == ic
                and state['compiler_success_round'] == expected_success and state['status'] == expected_status
                and len(state['rounds']) == len(rounds), 'Final batch outcome/code/source binding differs')
        for archived, actual in zip(rounds, state['rounds']): require(actual['binding'] == archived['binding'] and actual['result'] == archived['result'], 'Final state differs from immutable round record')
        require(state['pack_attempted'] is True and state['pack_result']['remaining_marked_pids'] == [], 'Final pack not attempted or worker remained')
        require(js(sz.read('final-pack-supervisor.json')) == state['pack_result'] and
                sha(sz.read('final-pack.log')) == state['pack_result']['log_sha256'] and
                state['pack_result']['command'] == ['python3', C.REMOTE + '/helper/' + policy['fixed_check_script'], '--pack-only'] and
                state['pack_result']['exit_code'] == 0 and state['pack_result']['timeout'] is False,
                'Final pack supervisor command/log/outcome differs')
        require(sha(sz.read('final-guard.json')) == rounds[-1]['guard_sha256'], 'Final guard differs from successful round guard')
        pack = js(sz.read('final-checkpoint-pack.json'))
        require(pack['source_commit'] == args.source_commit and pack['status'] == 'packed' and pack['exit_code'] == 0
                and C.digest_string(pack['archive_sha256']) and C.natural(pack['archive_bytes']), 'Final common checkpoint was not packed')
        final_report = {'checked': True, 'packet': si, 'checkpoint_pack': pack, 'batch_finished_unix': state['finished_unix'],
                        'compiler_outcome': 'failed; checkpoint is progress only' if args.feedback_only else 'fresh13roots passed; independent acceptance separate'}
    require(not args.require_final or final_report['checked'], 'Complete acceptance review requires final status')
    return {'review': ('independent authenticated batch failed-round feedback; no fresh acceptance' if args.feedback_only else
                      'independent authenticated batch bootstrap/round/fresh-runtime/audit evidence reconciliation'),
            'run_id': args.run_id, 'attempt': args.attempt, 'initial_event_commit': args.initial_event_commit,
            'source_commit': args.source_commit, 'bootstrap_packet': bi, 'initial_fixed_code': code,
            'bootstrap_inventory_sha256': sha(invb), 'baseline_project_closure': len(closure), 'baseline_external_fringe': len(fringe),
            'rounds': rounds, 'successful_fresh_round': success, 'final_status': final_report,
            'archive_receipts_rewritten': False, 'external_native_bytes_downloaded_or_locally_rehashed': False,
            'external_import_evidence_basis': 'Unchanged authenticated original helper rehashed real imported bytes on original runner; this review reconciles raw inherited/import/output receipts at exact archived round paths.',
            'provider_authentication_boundary': 'Parent verifies GitHub repository/run/attempt/workflow/head/event/artifact identities; this checker verifies supplied provider ZIP SHA256s and immutable Git code/data/source binding.',
            'mathematical_acceptance': ('none; failed feedback is not fresh compiler/Audit acceptance' if args.feedback_only else
                                       'separate independent review of actual70types/6bodies and original contract required; no status mutation')}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bootstrap', type=Path, required=True); p.add_argument('--bootstrap-sha256', required=True)
    p.add_argument('--round', type=Path, action='append', default=[]); p.add_argument('--round-sha256', action='append', default=[])
    p.add_argument('--bootstrap-only', action='store_true')
    p.add_argument('--feedback-only', action='store_true')
    p.add_argument('--status', type=Path); p.add_argument('--status-sha256'); p.add_argument('--require-final', action='store_true')
    p.add_argument('--run-id', type=int, required=True); p.add_argument('--attempt', type=int, default=1)
    p.add_argument('--initial-event-commit', required=True); p.add_argument('--source-commit', required=True)
    p.add_argument('--output', type=Path, required=True); args = p.parse_args()
    require(args.output.resolve().is_relative_to(HERE), 'Write review output only within own review directory')
    try: result = verify(args); code = 0
    except Exception as error: result = {'review': 'rejected', 'error': str(error), 'mathematical_acceptance': False}; code = 1
    args.output.write_bytes(encoded(result))
    print(json.dumps({k: result[k] for k in ['review', 'error', 'run_id', 'source_commit'] if k in result}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
