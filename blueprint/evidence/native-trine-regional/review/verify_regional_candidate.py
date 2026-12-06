#!/usr/bin/env python3
"""Independent, read-only verifier for the exact regional-trine evidence ZIP.

This does not execute the builder or deserialize Lean artifacts. It checks the
archived compiler evidence and exact-byte bindings. Project prerequisites may
be inherited; official external caches remain an explicitly inherited basis.
Provider authentication is a separate required input, collected through the
GitHub connector, and must show the completed successful run/job/artifact.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import zipfile

PROOF = 'e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec'
BASELINE = '1cabafaff1e8a0c9833e419511dd08a774218a27'
WORKFLOW_HEAD = '93a2d269e8bb55239977b7371119dc4915fc6327'
RUN = '47652669708'
JOB = 146092007168
WORKFLOW = 442953340
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
LEAN_ARCHIVE = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
LOGICAL = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
LEAN = '/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
PREFIX = 'JainFirst.Pairwise.'
NS = PREFIX + 'TrineAmbient.'
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
CONFIGS = ('lean-toolchain', 'lake-manifest.json', 'lakefile.toml')
STANDARDS = {'propext', 'Classical.choice', 'Quot.sound'}
HASHES = {
 'NativeTrineRegionalZeroData': '6ba4458332a5d96970d1ceb6b0ba7545915a4bac7ce65e5bc9845bcf6454dd7e',
 'NativeTrineRegionalZeroSmooth': 'e376b20383e849f51be09bf769764e8ea7570ca91982e0985bb838117f251104',
 'NativeTrineRegionalZeroEnergy': '54829f84314e295509f83f5bb5ddc8cd2f498ca4de0fb0c187f2e21f2cf68649',
 'NativeTrineRegionalZeroRecovery': '0bf8a7fb2fb4d30d59863573c6388c46c6bf4fc85ae840d5eaf7b4ffad5ab23c',
 'NativeTrineRegionalZeroNewton': '69ef4cef75c934683fdfc43ab4fd626dbf3a5364428d1ea0f68d752a6852d3e9',
 'NativeTrineRegionalFamilyValues': '038121c90b5522238fd27edf12876f8d87bf9b1bd3f641ec1c88ac061ed245ba',
 'NativeTrineRegionalFamilyJets': 'f97759ab0c67570bba8d84b00f4bc319378aafd7f582c0c6d24c9b36bcf41d40',
 'NativeTrineRegionalFamilyUniform': '23a446091d7f32584b1b4c82d75b6f2f5fdb2ca0f021673766aeabcd8a14c07a',
 'NativeTrineRegionalFamilyNonstationary': 'a3ee30480b929b95912f130ab204c8d426edddd4459e939bec6604593dd7996b',
 'NativeTrineRegionalFamilyEnergy': 'c6bd91ba5cdfebf365f902e5d5928103a098f31bcd2e8eb010bbbf680bb857bb',
 'NativeTrineRegionalFamilyFinite': 'bb01e4bcd4c6d27c72607183e40007b90dd216d254f0d614b672642f822e85fd',
 'NativeTrineRegionalFamilyAudit': 'd05fc2f879a14b9a5270068e2c0814428ed466b7ffa4359072c07fdc6a25323d',
}
PUBLIC = {
 'NativeTrineRegionalZeroData': [
  ('TrineRegionalZeroData', 'inductive'),
  ('TrineHeightGluingCorrectionData.toRegionalZero', 'definition'),
  ('TrineRegionalZeroData.physicalMap', 'definition'),
  *[(n, 'theorem') for n in ('TrineHeightGluingCorrectionData.toRegionalZero_physicalMap',
   'TrineRegionalZeroData.weak_equation', 'TrineRegionalZeroData.physicalMap_at_output',
   'TrineRegionalZeroData.physicalMap_at_input', 'TrineRegionalZeroData.physicalMap_trace',
   'TrineRegionalZeroData.physicalMap_boundary')]],
 'NativeTrineRegionalZeroSmooth': [(n, 'theorem') for n in (
  'TrineRegionalZeroData.physicalMap_equation', 'TrineRegionalZeroData.smooth')],
 'NativeTrineRegionalZeroEnergy': [('TrineRegionalZeroData.finiteEnergy', 'theorem')],
 'NativeTrineRegionalZeroRecovery': [('TrineRegionalZeroData.nativeStrip', 'definition'),
  *[(n, 'theorem') for n in ('TrineRegionalZeroData.nativeStrip_map',
   'TrineRegionalZeroData.exists_nativeStrip', 'TrineRegionalZeroData.nativeStrip_eq_of_map_eq')]],
 'NativeTrineRegionalZeroNewton': [('TrineHeightGluingInverseFamily.exists_regionalZero_newton_radius', 'theorem')],
 'NativeTrineRegionalFamilyValues': [(n, 'theorem') for n in (
  'TrineHeightGluingInverseFamily.exists_uniform_regionalZero_value_bound',
  'TrineHeightGluingInverseFamily.eventually_regionalZero_outer_displacement',
  'TrineHeightGluingInverseFamily.eventually_regionalZero_shifted_displacement',
  'TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_regionalZero_maps',
  'TrineHeightGluingInverseFamily.tendstoUniformlyOn_compact_shifted_regionalZero_maps',
  'trineRegional_exponential_bound_tendsto_zero')],
 'NativeTrineRegionalFamilyJets': [(n, 'theorem') for n in (
  'TrineHeightGluingInverseFamily.tendstoLocallyUniformlyOn_shifted_regionalZero_strips',
  'TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_regionalZero_jets')],
 'NativeTrineRegionalFamilyUniform': [(n, 'theorem') for n in (
  'TrineHeightGluingInverseFamily.eventually_regionalZero_shifted_jets',
  'TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_regionalZero_jets_filter')],
 'NativeTrineRegionalFamilyNonstationary': [(n, 'theorem') for n in (
  'TrineHeightGluingInverseFamily.exists_eventually_regionalZero_physicalMap_separation',
  'TrineHeightGluingInverseFamily.eventually_regionalZero_physicalMap_nonstationary',
  'TrineHeightGluingInverseFamily.eventually_regionalZero_recovery_nonstationary',
  'TrineHeightGluingInverseFamily.eventually_regionalZero_nativeStrip_nonstationary')],
 'NativeTrineRegionalFamilyEnergy': [(n, 'theorem') for n in (
  'TrineRegionalZeroData.energy_eq_add_of_class', 'trineRegionalFamily_tendsto_energy_of_eventually_class')],
 'NativeTrineRegionalFamilyFinite': [('TrineRegionalBranchData', 'inductive'),
  ('TrineRegionalFamilyData', 'inductive'), ('TrineRegionalFamilyData.recoveredStrip', 'definition'),
  ('TrineRegionalFamilyData.recoveredStrip_map', 'theorem'),
  ('TrineRegionalFamilyData.exists_nonstationaryNeck', 'theorem'),
  ('TrineRegionalFamilyData.quotient', 'definition'),
  *[(n, 'theorem') for n in ('TrineRegionalFamilyData.physicalJets',
   'TrineRegionalFamilyData.exists_uniformJetNeck', 'TrineRegionalFamilyData.exists_energyNeck_of_class')]],
}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read_json(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'duplicate JSON key: ' + key)
            result[key] = value
        return result
    def bad(value):
        raise ValueError('nonfinite JSON value: ' + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=bad)

def import_header(raw):
    # Independent header-only lexer: preserve duplicate public/import-all imports.
    text = raw.decode(); clean = []; i = 0; depth = 0
    while i < len(text):
        pair = text[i:i+2]
        if pair == '/-':
            depth += 1; i += 2
        elif depth and pair == '-/':
            depth -= 1; i += 2
        elif depth:
            clean.append('\n' if text[i] == '\n' else ' '); i += 1
        elif pair == '--':
            end = text.find('\n', i); i = len(text) if end < 0 else end
        else:
            clean.append(text[i]); i += 1
    found = []
    for line in ''.join(clean).splitlines():
        line = line.strip()
        if not line or line in ('module', 'prelude'):
            continue
        match = re.fullmatch(r'(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)', line)
        if not match:
            break
        names = match[1].split()
        require(all(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*', name) for name in names), 'unsupported module header')
        found += names
    return found

def artifacts(node):
    stem = node['output'][:-len('.olean')]
    return [stem + part for part in SUFFIXES]

def package_options(module, node):
    root = PurePosixPath(node['root']).name
    if root == 'mathlib' and module.split('.')[0] in {'Mathlib', 'Archive', 'Counterexamples'}:
        return ['-Dpp.unicode.fun=true', '-DautoImplicit=false', '-DmaxSynthPendingDepth=3',
         '-Dweak.linter.unreachableTactic=false', '-Dweak.linter.unnecessarySeqFocus=false',
         '-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.style.header=true',
         '-Dweak.linter.checkInitImports=true', '-Dweak.linter.allScriptsDocumented=true',
         '-Dweak.linter.style.longFile=1500']
    if root == 'TauCeti' and module.split('.')[0] == 'TauCeti':
        return ['-Dweak.linter.mathlibStandardSet=true', '-Dweak.linter.unusedVariables.analyzeTactics=true',
         '-Dweak.linter.style.longFile=1500', '-Dweak.linter.style.longFileDefValue=1500',
         '-Dweak.linter.style.header=true', '-DwarningAsError=true']
    return []

def main(args):
    def git(*command):
        return subprocess.check_output(['git', '-C', str(args.repo), *command])
    @lru_cache(None)
    def blob(path, commit=PROOF):
        return git('show', commit + ':' + path)
    targets = {PREFIX + name for name in HASHES}
    source_files = {'JainFirst/Pairwise/' + name + '.lean': value for name, value in HASHES.items()}
    require(len(targets) == 12, 'reviewer target inventory mismatch')
    require(all(sha(blob(path)) == value for path, value in source_files.items()), 'reviewed source commit differs')
    zip_digest = hashlib.file_digest(args.archive.open('rb'), 'sha256').hexdigest()
    with zipfile.ZipFile(args.archive) as z:
        infos = z.infolist(); names = [entry.filename for entry in infos if not entry.is_dir()]
        require(len(names) == len(set(names)), 'duplicate ZIP entry')
        for entry in infos:
            path = PurePosixPath(entry.filename)
            require(not path.is_absolute() and '..' not in path.parts, 'unsafe ZIP path')
            require(not stat.S_ISLNK(entry.external_attr >> 16), 'ZIP symlink')
        def raw(path):
            return z.read(path)
        def data(path):
            return read_json(raw(path))
        manifest = data('manifest.json')
        require(manifest['schema'] == 'trine-regional-zero-evidence/v1', 'manifest schema')
        require(manifest['source_commit'] == PROOF and manifest['compiler_sha256'] == COMPILER, 'manifest identity')
        require(manifest['run_id'] == RUN and manifest['run_attempt'] == '1', 'manifest run identity')
        require(manifest['candidate_complete'] is True, 'incomplete candidate')
        inventory = manifest['files']
        require(set(inventory) == set(names) - {'manifest.json'}, 'ZIP inventory incomplete')
        for path, recorded in inventory.items():
            body = raw(path)
            require(recorded == {'bytes': len(body), 'sha256': sha(body)}, 'ZIP entry mismatch: ' + path)
        candidate = data('trine-regional-zero-acceptance-candidate.json')
        require(candidate['schema'] == 'trine-regional-zero-hosted-candidate/v1', 'candidate schema')
        require(candidate['status'] == 'strict-checks-complete-independent-review-required', 'candidate not complete')
        require(candidate['proof_source_commit'] == PROOF and candidate['compiler_sha256'] == COMPILER, 'candidate identity')
        require(candidate['run_id'] == RUN and candidate['run_attempt'] == '1', 'candidate run')
        require(set(candidate['targets']) == targets and len(candidate['targets']) == 12, 'target inventory')
        require(candidate['owned_source_sha256'] == source_files, 'owned source pin')
        require(set(candidate['target_receipts']) == targets, 'target receipt inventory')
        begin, end = candidate['started_unix'], candidate['finished_unix']
        require(begin < end, 'candidate timestamps')
        preparation = data('ci-prepare.json')
        require(preparation['proof_source_commit'] == PROOF and preparation['files'] == source_files, 'preparation source')
        require(preparation['compiler_sha256'] == COMPILER and preparation['toolchain_archive_sha256'] == LEAN_ARCHIVE, 'compiler archive')
        require(preparation['workflow_commit'] == candidate['workflow_commit'] and preparation['workflow_sha'] == candidate['workflow_sha'], 'workflow preparation')
        require(preparation['logical_repo'] == LOGICAL and preparation['logical_lean'] == LEAN, 'logical paths')
        nodes = data('current-closure.json')
        source_snapshot = data('ci-bootstrap/source-config-before.json')
        require(source_snapshot == data('ci-bootstrap/source-config-after.json'), 'external bootstrap changed sources/configs')
        external = data('ci-bootstrap/external-artifacts.json')
        bootstrap = data('ci-bootstrap/provenance.json')
        require(bootstrap['status'] == 'ready' and bootstrap['all_six_external_parts'] is True, 'external bootstrap incomplete')
        require(bootstrap['sources_and_configurations_unchanged'] is True, 'external bootstrap stability')
        require(bootstrap['compiler']['lean_sha256'] == COMPILER and bootstrap['repository']['head'] == PROOF, 'bootstrap compiler/source')
        require(bootstrap['external_artifact_inventory_sha256'] == sha(raw('ci-bootstrap/external-artifacts.json')), 'external inventory hash')
        require(bootstrap['closure_sha256'] == sha(raw('current-closure.json')), 'closure hash')
        require(bootstrap['external_proof_build_fallback'] is False, 'unreviewed external build fallback')
        require(bootstrap['ci']['GITHUB_RUN_ID'] == RUN and bootstrap['ci']['GITHUB_RUN_ATTEMPT'] == '1', 'bootstrap run')
        for command in bootstrap['commands']:
            require(command['exit_code'] == 0, 'bootstrap command failed: ' + command['name'])
            require(sha(raw('ci-bootstrap/' + command['log'])) == command['log_sha256'], 'bootstrap log hash')
        root_configs = {LOGICAL + '/' + name: sha(blob(name)) for name in CONFIGS}
        require(all(source_snapshot[path] == value for path, value in root_configs.items()), 'root config differs from source pin')
        package_manifest = read_json(blob('lake-manifest.json'))
        pins = {row['name']: row for row in package_manifest['packages']}
        require(set(bootstrap['packages']) == set(pins), 'package pin inventory')
        for name, row in bootstrap['packages'].items():
            require(row['head'] == row['revision'] == pins[name]['rev'] and row['url'] == pins[name]['url'], 'package pin: ' + name)
        project = {m for m, n in nodes.items() if n['root'] == LOGICAL}
        require(set(external) == set(nodes) - project, 'external closure boundary')
        require(bootstrap['closure_count'] == len(nodes), 'closure count')
        require(bootstrap['external_module_count'] == len(external) and bootstrap['artifact_part_count'] == 6 * len(external), 'external count')
        for m, node in nodes.items():
            root = node['root']; relative = m.replace('.', '/')
            require(root == LOGICAL or root in {LOGICAL + '/.lake/packages/' + n for n in pins}, 'unexpected source root')
            require(node['source'] == root + '/' + relative + '.lean', 'source path: ' + m)
            require(node['output'] == root + '/.lake/build/lib/lean/' + relative + '.olean', 'output path: ' + m)
            require(node['source'] in source_snapshot, 'source missing from bootstrap inventory')
            if m in project:
                body = blob(relative + '.lean')
                require(source_snapshot[node['source']] == sha(body), 'project source not pinned: ' + m)
                require(import_header(body) == node['imports'], 'project import graph mismatch: ' + m)
            else:
                require(external[m]['source_sha256'] == source_snapshot[node['source']], 'external source inventory mismatch')
                require(set(external[m]['artifacts']) == set(SUFFIXES), 'external six parts: ' + m)
                for suffix, path in zip(SUFFIXES, artifacts(node)):
                    require(external[m]['artifacts'][suffix]['path'] == path, 'external path mismatch')
        # Every project module in the exact closure needs a complete direct receipt.
        receipts = {m: data('receipts/' + m + '.json') for m in project}
        final_outputs = {}
        for m, node in nodes.items():
            if m in project:
                hashes = receipts[m]['artifacts']
                require(set(hashes) == set(artifacts(node)), 'project six output hashes: ' + m)
            else:
                hashes = {part['path']: part['sha256'] for part in external[m]['artifacts'].values()}
            final_outputs.update(hashes)
        for m, q in receipts.items():
            node = nodes[m]
            require(q['module'] == m and q['exit_code'] == 0 and q['stable'] is True, 'project receipt failed: ' + m)
            require(q['all_six_artifacts'] is True, 'incomplete project outputs: ' + m)
            require(q.get('verificationKind') is None, 'non-direct project reuse requires additional reviewer: ' + m)
            require(q['compilerDistribution']['lean_binary_sha256'] == COMPILER, 'project compiler: ' + m)
            require(q['cwd'] == LOGICAL and isinstance(q['warningAsError'], bool), 'project cwd/strictness')
            command = q['command']
            require(command[:2] == [LEAN, '-j1'] and re.fullmatch(r'-M[1-9][0-9]*', command[2]), 'compiler recipe: ' + m)
            expected = command[:3] + (['-DwarningAsError=true'] if q['warningAsError'] else [])
            expected += ['-o', node['output'], '-i', node['output'][:-6] + '.ilean', node['source']]
            require(command == expected, 'compiler arguments: ' + m)
            wanted = {node['source']: source_snapshot[node['source']], **root_configs}
            for dep in node['imports']:
                if dep in nodes:
                    dn = nodes[dep]
                    wanted[dn['source']] = source_snapshot[dn['source']]
                    wanted.update({p: final_outputs[p] for p in artifacts(dn)})
            require(q['source_and_imports_before'] == q['source_and_imports_after'] == wanted, 'source/direct-import snapshot: ' + m)
            require(q['log_sha256'] == sha(raw('logs/' + m + '.log')), 'project log hash: ' + m)
        # Recompute the recursive certificates from the exact published source DAG.
        def package_configuration(node):
            if node['root'] == LOGICAL:
                return {}
            names = ('lakefile.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json')
            return {node['root'] + '/' + name: source_snapshot[node['root'] + '/' + name]
                    for name in names if node['root'] + '/' + name in source_snapshot}
        @lru_cache(None)
        def digest(m):
            if m not in nodes:
                payload = {'builtin': m, 'compiler': COMPILER}
            else:
                node = nodes[m]
                payload = {'module': m, 'source': node['source'], 'source_sha256': source_snapshot[node['source']],
                 'configuration': root_configs, 'packageConfiguration': package_configuration(node),
                 'packageOptions': package_options(m, node), 'compiler': COMPILER,
                 'imports': [[d, digest(d)] for d in node['imports']]}
            return sha(json.dumps(payload, sort_keys=True, separators=(',', ':')).encode())
        def certificate(m):
            seen = set(); pending = [m]
            while pending:
                n = pending.pop()
                if n in nodes and n not in seen:
                    seen.add(n); pending += nodes[n]['imports']
            return {'schema': 'recursive-source-dag-sha256-v1', 'module': m,
                    'sha256': digest(m), 'source_modules': len(seen)}
        policy = data('transitive-source-replay-policy.json')
        require(policy['schema'] == 'forced-transitive-source-replay-v1' and policy['baseline_immutable_source'] == BASELINE, 'source replay policy')
        changes = git('diff', '--name-only', '--diff-filter=ACMRT', BASELINE, PROOF, '--', 'JainFirst').decode().splitlines()
        changed_modules = {p[:-5].replace('/', '.') for p in changes if p.endswith('.lean')}
        require(set(policy['changed_project_sources']) == changed_modules, 'changed-source policy omits or invents source changes')
        require(set(policy['seeds']) == changed_modules | targets, 'source replay seeds')
        seeds = set(policy['seeds'])
        @lru_cache(None)
        def affected(m):
            return m in nodes and (m in seeds or any(affected(d) for d in nodes[m]['imports']))
        affected_modules = {m for m in nodes if affected(m)}
        replay_validation = candidate['source_replay_validation']
        require(replay_validation['policy_sha256'] == sha(raw('transitive-source-replay-policy.json')), 'policy SHA')
        rows = replay_validation['validated']
        require(replay_validation['affected_count'] == len(rows) == len(affected_modules), 'replay count')
        require({r['module'] for r in rows} == affected_modules, 'replay scope')
        for row in rows:
            m = row['module']; q = receipts[m]; replay = q['sourceReplay']; cert = certificate(m)
            require(row['receipt_sha256'] == sha(raw('receipts/' + m + '.json')), 'replay receipt hash')
            require(row['certificate'] == replay['before'] == replay['after'] == cert, 'recursive source certificate: ' + m)
            require(replay['kind'] == 'fresh-compiler' and isinstance(replay['strictInvocation'], bool), 'fresh replay kind')
            require(replay['started_unix_time'] <= replay['finished_unix_time'], 'replay time')
        # Owned targets must additionally be fresh, strict, and from this very job.
        owned_output_paths = set()
        for m in sorted(targets):
            q = receipts[m]; replay = q['sourceReplay']; ci = q['ciExecution']
            require(candidate['target_receipts'][m] == sha(raw('receipts/' + m + '.json')), 'owned receipt SHA')
            require(q['command'][:4] == [LEAN, '-j1', '-M10000', '-DwarningAsError=true'], 'strict owned recipe')
            require(q['warningAsError'] is True and replay['strictInvocation'] is True, 'owned strictness')
            require(ci['GITHUB_RUN_ID'] == RUN and ci['GITHUB_RUN_ATTEMPT'] == '1', 'owned receipt from another run')
            require(ci['GITHUB_SHA'] == candidate['workflow_commit'] and ci['CONSERVATION_CI_WORKFLOW_SHA'] == candidate['workflow_sha'], 'owned workflow identity')
            require(begin <= ci['started_unix_time'] <= ci['finished_unix_time'] <= end, 'owned invocation outside fresh queue')
            require(begin <= replay['started_unix_time'] <= replay['finished_unix_time'] <= end, 'owned replay outside fresh queue')
            require('memoryRetry' not in q, 'owned retry policy')
            for path, value in q['artifacts'].items():
                local = 'target-artifacts/' + path.removeprefix(LOGICAL + '/.lake/build/lib/lean/')
                owned_output_paths.add(local)
                require(sha(raw(local)) == value, 'owned output bytes differ: ' + path)
        require(len(owned_output_paths) == 72, 'owned part count')
        require({p for p in names if p.startswith('target-artifacts/')} == owned_output_paths, 'owned artifact scope')
        audit_log = raw('logs/' + PREFIX + 'NativeTrineRegionalFamilyAudit.log').decode()
        audit_rows, summaries = [], []
        for line in audit_log.splitlines():
            for marker, destination in [('NATIVE_TRINE_REGIONAL_AXIOMS ', audit_rows), ('NATIVE_TRINE_REGIONAL_ORIGIN ', summaries)]:
                if marker in line:
                    destination.append(read_json(line.split(marker, 1)[1]))
        owners = {PREFIX + owner for owner in PUBLIC}
        required = {NS + name: (PREFIX + owner, kind) for owner, heads in PUBLIC.items() for name, kind in heads}
        require(len(required) == 42 and Counter(kind for _, kind in required.values()) == {'theorem': 34, 'definition': 5, 'inductive': 3}, 'reviewer public inventory')
        require(len(summaries) == len(owners) == 11 and {s['module'] for s in summaries} == owners, 'audit origins')
        require(len(audit_rows) == len({row['name'] for row in audit_rows}), 'duplicate audit declaration')
        by_origin = defaultdict(list); seen_required = set()
        for row in audit_rows:
            require(row['module'] in owners, 'unexpected audit origin')
            require(isinstance(row['private'], bool) and isinstance(row['required_public'], bool), 'audit row types')
            require(set(row['axioms']) <= STANDARDS, 'nonstandard axiom: ' + row['name'])
            expect = required.get(row['name'])
            require(row['required_public'] == (expect is not None), 'required-head marker')
            if expect:
                require((row['module'], row['kind']) == expect and row['required_kind'] == expect[1] and row['private'] is False, 'wrong actual owner/kind/export')
                seen_required.add(row['name'])
            else:
                require(row['required_kind'] is None, 'unexpected required kind')
            by_origin[row['module']].append(row)
        require(seen_required == set(required), 'missing required public heads')
        for summary in summaries:
            rows = by_origin[summary['module']]
            require(rows and summary['declarations'] == len(rows), 'audit full declaration count')
            require(summary['private'] == sum(r['private'] for r in rows), 'audit private count')
            require(summary['required_public'] == sum(r['required_public'] for r in rows), 'audit required count')
            for key, kind in [('required_theorems', 'theorem'), ('required_definitions', 'definition'), ('required_inductives', 'inductive')]:
                require(summary[key] == sum(r['required_public'] and r['kind'] == kind for r in rows), 'audit kind total')
            require(set(summary['distinct_axioms']) == {a for r in rows for a in r['axioms']}, 'audit axiom summary')
        provider_status = 'pending'
        if args.provider:
            provider = read_json(args.provider.read_bytes())
            run, job, artifact = provider['run'], provider['job'], provider['artifact']
            require(run['id'] == int(RUN) and run['workflow_id'] == WORKFLOW and run['run_attempt'] == 1, 'provider run/workflow')
            require(run['head_sha'] == WORKFLOW_HEAD and run['status'] == 'completed' and run['conclusion'] == 'success', 'provider run not successful')
            require(run['path'] == '.github/workflows/trine-regional-zero-validation.yml', 'provider workflow path')
            require(job['id'] == JOB and job['run_id'] == int(RUN) and job['status'] == 'completed' and job['conclusion'] == 'success', 'provider job not successful')
            require(all(step['conclusion'] == 'success' for step in job['steps']), 'provider non-successful step')
            require(provider['merge_commit_sha'] == candidate['workflow_commit'] == candidate['workflow_sha'], 'workflow synthetic-merge identity')
            require(artifact['name'] == 'trine-regional-zero-evidence-' + RUN + '-1' and not artifact['expired'], 'provider artifact identity')
            require(artifact['workflow_run']['id'] == int(RUN) and artifact['workflow_run']['head_sha'] == WORKFLOW_HEAD, 'provider artifact run')
            require(artifact['size_in_bytes'] == args.archive.stat().st_size and artifact['digest'] == 'sha256:' + zip_digest, 'provider archive digest')
            require(provider['authentication'] == 'independently-read-through-github-connector', 'provider authentication declaration')
            provider_status = 'success-authenticated'
        result = {
         'schema': 'independent-regional-trine-evidence-review/v1',
         'status': 'packet-pass-provider-' + provider_status,
         'proof_source_commit': PROOF, 'run_id': int(RUN), 'job_id': JOB,
         'zip_sha256': zip_digest, 'zip_entries': len(names),
         'reviewer_script_sha256': sha(Path(__file__).read_bytes()),
         'owned_targets': 12, 'owned_strict_artifact_parts': 72,
         'source_closure_modules': len(nodes), 'project_receipts': len(project),
         'external_inherited_cache_modules': len(external),
         'recursive_source_replay_modules': len(affected_modules),
         'current_run_project_invocations': sum(q.get('ciExecution', {}).get('GITHUB_RUN_ID') == RUN for q in receipts.values()),
         'inherited_project_receipts': sum(q.get('ciExecution', {}).get('GITHUB_RUN_ID') != RUN for q in receipts.values()),
         'audit': {'origins': 11, 'declarations': len(audit_rows),
          'private_declarations': sum(row['private'] for row in audit_rows),
          'required_public': 42, 'required_kinds': {'theorem': 34, 'definition': 5, 'inductive': 3},
          'axioms': sorted({a for row in audit_rows for a in row['axioms']}),
          'origin_summaries': summaries},
         'scope': 'Independent exact-byte and compiler-evidence review; inherited project receipt/artifact chains and official pinned external caches are not claimed as freshly replayed proof kernels. Blueprint statuses remain a separate same-family contract review.'}
        if args.output:
            args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
        print(json.dumps(result, indent=2, sort_keys=True))

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--repo', type=Path, default=Path('/workspace/scratch/617874e288fc/unit-vector-flows-lean'))
    parser.add_argument('--provider', type=Path)
    parser.add_argument('--output', type=Path)
    main(parser.parse_args())
