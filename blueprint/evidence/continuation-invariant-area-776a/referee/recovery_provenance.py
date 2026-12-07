"""Independent path migration checks for resumed invariant-area evidence.

Historical inventories retain their exact bytes. This helper checks the new
path mapping and producer's complete body-check domain against those original
expected digests. The main checker independently rehashes actual direct inputs,
fresh outputs, logs and sources after the compiler queue has completed.
"""

import hashlib
import json
from pathlib import Path, PurePosixPath


PARTS = {'.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig'}
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
COMMON = '058834b6314028acea11e6f29a29b2f91796624c0554d73260ab5860d90f5b41'
EXTERNAL = 'de2a5497c5225def49e8577e556c801da2a416b132b1e8dca693bcd79e145f3a'
OFFICIAL = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
OFFICIAL_URL = 'https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst'
HISTORICAL_ENV = 'dcd38ed475d2af680d147c616273bf54584fcda58266909e9f48fafb20589a1d'
LEGACY = {
    'dependency-closure.json': '0e0245d60ab777bb8c0b384245babecc4cb4178b6165ba1ee559183c70a29a17',
    'dependency-verification.json': '615292a3ac884662e4a0ee437c221a73cfd87f913c6105d429b54702d5bb153c',
    'effective-closure-verification.json': 'd27f49ff2862cdf1f24f191c7a53886244bb06a96284e11bb15e030ba6571a6d',
}
CONFIGS = {
    'lean-toolchain': '582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a',
    'lakefile.toml': '112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d',
    'lake-manifest.json': '540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10',
}
PREREQUISITES = {
    'JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts':
        '601b463a4740fc694b54197dd599856df7b67a7b53ca864c9104c924b84b4bfd',
    'JainFirst.Unconditional.CrossBlock.Energy.FamilyCaps':
        'ab15e0d0b9b8aef4bd0de92b2351c4e80cff0358d4af263a57f5328206ed5226',
    'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPairArea':
        '2924659b9191ba2385f0df9e0cb26917333bcb116b5ebd56eea093453a75fc0f',
}


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_recovery(state, repo, recovery_path, source_review_path, method_review_path):
    state, repo = Path(state), Path(repo)
    support = {}

    def preserve(name, path, role, expected=None):
        pure = PurePosixPath(name)
        require(not pure.is_absolute() and '..' not in pure.parts and name not in support,
                'Unsafe or duplicated publication support name: ' + name)
        path = Path(path)
        require(path.is_file() and not path.is_symlink(), 'Missing regular support file: ' + str(path))
        digest = sha(path)
        require(expected is None or digest == expected, 'Changed support file: ' + str(path))
        support[name] = {'path': str(path), 'sha256': digest, 'role': role}
        return digest

    recovered = read(recovery_path)
    require(recovered['status'] == 'passed' and not recovered['errors'], 'Recovered closure body check failed')
    require(recovered['final_after_fresh_runs'] is True, 'Final full inherited body pass is absent')
    require(recovered['common_driver_sha256'] == COMMON, 'Recovered driver is not the frozen common driver')
    preserve('provenance/final-recovered-effective-closure.json', recovery_path, 'recovered-effective-closure')
    histories = {}
    for name, expected in LEGACY.items():
        item = recovered['legacy_metadata'][name]
        require(item['sha256'] == expected, 'Historical inventory reference changed: ' + name)
        preserve('provenance/legacy/' + name, item['path'], 'legacy-' + name.removesuffix('.json'), expected)
        histories[name] = read(item['path'])
    old = histories['effective-closure-verification.json']
    dependency = histories['dependency-verification.json']
    graph = histories['dependency-closure.json']
    require(old['status'] == 'passed' and not old['errors'] and not dependency['errors'],
            'Historical expected inventory was not a complete successful check')
    require(old['graph_sha256'] == LEGACY['dependency-closure.json']
            and old['dependency_verification_sha256'] == LEGACY['dependency-verification.json'],
            'Historical inventory cross-binding changed')
    require(old['environment_sha256'] == recovered['historical_environment_sha256'] == HISTORICAL_ENV,
            'Historical unavailable environment identity changed')
    for key, expected in [('external_modules', 8290), ('cached_project_modules', 2895),
                          ('verified_module_count', 11185), ('actual_lookup_files_checked', 78295)]:
        require(old[key] == recovered[key] == expected, 'Incomplete inherited domain: ' + key)
    require(set(recovered['modules']) == set(old['modules']), 'Recovered inherited module domain changed')
    external_info = recovered['authenticated_external_manifest']
    require(external_info['sha256'] == old['authenticated_external_manifest_sha256'] == EXTERNAL,
            'External authenticated manifest identity changed')
    preserve('provenance/external-artifacts.json', external_info['path'], 'external-authenticated-inventory', EXTERNAL)
    external = read(external_info['path'])
    require(len(external) == 8290, 'External inventory module domain changed')
    expected_files, authenticated = {}, {}

    def offer(path, digest):
        canonical = str(Path(path).resolve())
        require(canonical not in authenticated or authenticated[canonical] == digest,
                'Conflicting authenticated current path: ' + canonical)
        authenticated[canonical] = digest

    def inherited_file(path, digest):
        require(Path(path).is_file(), 'Recovered inherited body disappeared: ' + path)
        require(path not in expected_files, 'Recovered source/artifact path is duplicated: ' + path)
        expected_files[path] = digest
        offer(path, digest)

    strict_inherited = 0
    for module, prior in old['modules'].items():
        current = recovered['modules'][module]
        require(current['kind'] == prior['kind'] and current['source_sha256'] == prior['source_sha256'],
                'Recovered source identity changed: ' + module)
        require(set(current['outputs_sha256']) == set(current['resolved_outputs']) == PARTS
                and current['outputs_sha256'] == prior['outputs_sha256'],
                'Recovered six-part expected identity changed: ' + module)
        inherited_file(current['source'], current['source_sha256'])
        require(current['selected_lookup_root'] == str(state / 'dependency-view')
                and set(current['lookup_aliases']) == PARTS, 'Incomplete effective namespace binding: ' + module)
        for part in PARTS:
            inherited_file(current['resolved_outputs'][part], current['outputs_sha256'][part])
            alias = Path(current['lookup_aliases'][part])
            require(alias == state / 'dependency-view' / (module.replace('.', '/') + part)
                    and alias.resolve() == Path(current['resolved_outputs'][part]).resolve(),
                    'Effective lookup alias does not resolve to the authenticated body: ' + module + part)
        if prior['kind'] == 'external':
            original = external[module]
            require(original['source_sha256'] == prior['source_sha256']
                    and {p: v['sha256'] for p, v in original['artifacts'].items()} == prior['outputs_sha256'],
                    'External module differs from original authenticated inventory: ' + module)
        else:
            original = dependency['modules'][module]
            require(prior['kind'] == 'cached-project' and original['compiler_sha256'] == COMPILER
                    and original['source_sha256'] == prior['source_sha256']
                    and current['receipt_sha256'] == prior['receipt_sha256'] == original['receipt_sha256'],
                    'Inherited project recipe identity changed: ' + module)
            for part in PARTS:
                matches = [h for p, h in original['outputs_sha256'].items() if p.endswith(part)]
                require(matches == [prior['outputs_sha256'][part]], 'Inherited project output identity changed: ' + module)
            strict_inherited += bool(original['warningAsError'])
    require(recovered['files_sha256'] == expected_files and len(expected_files) == 78295,
            'Recovered file table does not exactly cover source plus six outputs for every module')
    require(strict_inherited == 38, 'Inherited strict/ordinary distinction changed')

    environment_info = recovered['environment']
    preserve('provenance/environment.json', environment_info['path'], 'environment', environment_info['sha256'])
    environment = read(environment_info['path'])
    require(environment['historical_environment_sha256'] == HISTORICAL_ENV
            and environment['compiler_sha256'] == COMPILER, 'Reconstructed environment binding changed')
    require(Path(environment_info['path']).resolve() == (state / 'environment.json').resolve(),
            'The recovery report did not bind the actual runner environment')
    require(set(environment['environment']) ==
            {'JAIN_REAL_LEAN', 'LEAN', 'LEAN_NUM_THREADS', 'LEAN_PATH', 'LEAN_SRC_PATH', 'PATH'},
            'Unexpected captured environment fields')
    require(environment['environment']['LEAN_NUM_THREADS'] == '1', 'Recovered thread count changed')
    require(environment['environment']['LEAN_PATH'] == str(state / 'dependency-view'),
            'Recovered environment does not use the single authenticated namespace view')
    compiler = Path(environment['environment']['JAIN_REAL_LEAN']).resolve()
    require(sha(compiler) == COMPILER, 'Recovered actual compiler bytes changed')

    runtime = recovered['runtime']
    require(runtime['official_archive_sha256'] == OFFICIAL and runtime['official_release_url'] == OFFICIAL_URL,
            'Pinned official Lean runtime provenance changed')
    preserve('provenance/official-runtime-recovery.json', runtime['report_path'], 'runtime-component-authentication', runtime['report_sha256'])
    runtime_report = read(runtime['report_path'])
    require(not runtime_report['errors'] and runtime_report['official_archive_sha256'] == OFFICIAL
            and runtime_report['source_url'] == OFFICIAL_URL, 'Official runtime body comparison failed')
    official_files = {}
    for item in [*runtime_report['stored'].values(), *runtime_report['verified_existing'].values()]:
        canonical = str(Path(item['path']).resolve())
        require(canonical not in official_files or official_files[canonical] == item['sha256'],
                'Official runtime verification has conflicting path aliases')
        official_files[canonical] = item['sha256']
    require(runtime['files_sha256'] == official_files and official_files.get(str(compiler)) == COMPILER,
            'Runtime expected files differ from actual official-archive comparison')
    for path, digest in official_files.items():
        offer(path, digest)
    for path, expected in CONFIGS.items():
        actual = repo / path
        require(sha(actual) == expected, 'Frozen configuration changed: ' + path)
        offer(actual, expected)
    require(sha(repo / 'tools/lean/ci.py') == COMMON, 'Actual common driver changed')

    initial_path = state / 'recovered-effective-closure.json'
    initial = read(initial_path)
    preserve('provenance/prelaunch-recovered-effective-closure.json', initial_path, 'prelaunch-recovered-effective-closure')
    require(initial['status'] == 'passed' and not initial['errors'] and initial['final_after_fresh_runs'] is False,
            'Initial successful recovered closure record is absent')
    for key in ('modules', 'files_sha256', 'legacy_metadata', 'environment', 'authenticated_external_manifest',
                'historical_environment_sha256', 'runtime', 'configuration', 'common_driver_sha256'):
        require(initial[key] == recovered[key], 'Initial/final recovery input mapping changed: ' + key)
    expected_probe = 'module\n' + '\n'.join('import ' + m for m in sorted(old['modules'])) + '\n'
    expected_native = {str(Path(m['resolved_outputs']['.olean']).resolve()) for m in recovered['modules'].values()}
    for label, record in [('initial', initial), ('final', recovered)]:
        native = record['native_lookup']
        require(native['exit_code'] == 0 and native['compiler_sha256'] == COMPILER
                and native['environment_sha256'] == environment_info['sha256'],
                'Complete native lookup probe did not succeed in the actual environment: ' + label)
        probe = Path(native['source'])
        require(probe.read_text() == expected_probe
                and native['command'] == [str(compiler), '--deps', str(probe)],
                'Native lookup probe did not import the exact complete inherited domain: ' + label)
        for field in ('source', 'stdout', 'stderr'):
            preserve('provenance/native-lookup/' + label + '-' + Path(native[field]).name,
                     native[field], 'native-full-closure-lookup-' + field, native[field + '_sha256'])
        require(Path(native['stderr']).read_text() == '', 'Native lookup probe emitted diagnostics: ' + label)
        actual_native = {str(Path(p).resolve()) for p in Path(native['stdout']).read_text().splitlines() if p.strip()}
        require(expected_native.issubset(actual_native) and native['expected_inherited_modules'] == 11185
                and native['actual_resolved_oleans'] == len(actual_native)
                and set(native['extra_trusted_runtime_oleans']) == actual_native - expected_native
                and (actual_native - expected_native).issubset(official_files),
                'Native lookup transcript does not cover every authenticated inherited module: ' + label)
    authenticated_path = state / 'authenticated-inputs.json'
    index = read(authenticated_path)
    preserve('provenance/authenticated-inputs.json', authenticated_path, 'authenticated-inputs')
    require(Path(index['recovered_closure_path']).resolve() == initial_path.resolve()
            and index['recovered_closure_sha256'] == sha(initial_path)
            and index['common_driver_sha256'] == COMMON, 'Authenticated index lost its original prelaunch binding')
    require({str(Path(p).resolve()): h for p, h in index['files_sha256'].items()} == authenticated,
            'Runner authenticated index contains missing or unauthenticated expected bytes')

    receipt_path = state / 'recovered-inherited-receipts.json'
    receipts = read(receipt_path)
    preserve('provenance/recovered-inherited-receipts.json', receipt_path, 'inherited-receipt-recovery')
    require(receipts['status'] == 'passed' and not receipts['errors']
            and receipts['reference_sha256'] == LEGACY['dependency-verification.json']
            and set(receipts['modules']) == set(dependency['modules']), 'Recovered raw inherited recipe domain changed')
    for module, row in receipts['modules'].items():
        prior = dependency['modules'][module]
        require(row['source_sha256'] == prior['source_sha256']
                and row['compiler_sha256'] == COMPILER and row['warningAsError'] == prior['warningAsError'],
                'Recovered raw recipe classification changed: ' + module)
        for kind, plural, suffix in [('receipt', 'receipts', '.json'), ('log', 'logs', '.log')]:
            require(row[kind]['sha256'] == prior[kind + '_sha256'], 'Recovered raw recipe digest changed: ' + module)
            preserve('provenance/inherited/' + plural + '/' + module + suffix,
                     row[kind]['path'], 'inherited-' + kind, prior[kind + '_sha256'])

    source_review = read(source_review_path)
    preserve('review/recovery-source-binding.json', source_review_path, 'reviewed-source-binding')
    for historical in source_review.get('source_review_history', []):
        relative = PurePosixPath(historical['path'])
        require(not relative.is_absolute() and '..' not in relative.parts,
                'Unsafe historical source-review path')
        preserve('review/history/' + relative.name, repo / str(relative),
                 'historical-source-review-binding', historical['sha256'])
    expected_sources = dict(PREREQUISITES)
    for relative, row in source_review['sources'].items():
        require(sha(repo / relative) == row['sha256'], 'Independent reviewed source changed: ' + relative)
        if relative.startswith('JainFirst/') and relative.endswith('.lean'):
            expected_sources[relative.removesuffix('.lean').replace('/', '.')] = row['sha256']
        elif relative.endswith('/referee/Check.lean'):
            expected_sources['ContinuationInvariantAreaConsumer'] = row['sha256']
    for module, expected in PREREQUISITES.items():
        require(sha(repo / (module.replace('.', '/') + '.lean')) == expected,
                'Fresh prerequisite source differs from the reviewed baseline: ' + module)
    require(source_review['original_action_status'] == 'open', 'Source review overclaims the original action')

    method = read(method_review_path)
    preserve('review/recovery-method-review.json', method_review_path, 'reviewed-recovery-method')
    require(method['status'] == 'passed' and method['scope'] == 'source-method-review', 'Recovery harness source review is absent')
    require(method['environment_sha256'] == environment_info['sha256']
            and method['prelaunch_recovered_closure_sha256'] == sha(initial_path),
            'Source-method review does not bind the actual prelaunch recovery snapshot')
    for name in ('run_owned.py', 'serialized_lean.py', 'prepare_recovered_closure.py'):
        item = method['files'][name]
        require(Path(item['path']).resolve() == (state / name).resolve(), 'Reviewed harness path changed: ' + name)
        preserve('helpers/' + name, item['path'], 'reviewed-recovery-helper', item['sha256'])
    require(method['files']['tools/lean/ci.py']['sha256'] == COMMON, 'Method review adopted a different common driver')
    preserve('helpers/frozen-common-ci.py', repo / 'tools/lean/ci.py', 'frozen-common-driver', COMMON)
    preserve('helpers/recovery_provenance.py', __file__, 'independent-recovery-checker')
    preserve('review/mathematical-review.md', repo / 'blueprint/evidence/continuation-invariant-area-776a/referee/mathematical-review.md',
             'bounded-mathematical-source-review', source_review.get('mathematical_review_sha256'))
    diagnostics_path = repo / 'blueprint/evidence/continuation-invariant-area-776a/referee/failed-diagnostics.json'
    if diagnostics_path.is_file():
        diagnostics = read(diagnostics_path)
        require(diagnostics['status'] == 'reviewed-diagnostics', 'Failed-attempt diagnostic review is absent')
        preserve('review/failed-diagnostics.json', diagnostics_path, 'failed-diagnostic-inventory')
        for name, item in diagnostics['files'].items():
            require(item['role'] == 'failed-attempt-diagnostic'
                    and not any(name.endswith(part) for part in PARTS),
                    'Failed binary or misclassified diagnostic entered publication support')
            preserve(name, item['path'], item['role'], item['sha256'])

    return {'closure': recovered, 'graph': graph, 'authenticated': authenticated,
            'publication_support_files': support, 'expected_sources': expected_sources,
            'method': method, 'environment_sha256': environment_info['sha256'],
            'source_review_sha256': sha(source_review_path), 'method_review_sha256': sha(method_review_path),
            'legacy_reports_sha256': LEGACY, 'prelaunch_closure_sha256': sha(initial_path),
            'authenticated_index_sha256': sha(authenticated_path),
            'inherited_strict_modules': 38, 'inherited_ordinary_modules': 2857,
            'historical_environment_status': 'Unavailable; retained digest identifies the historical environment only.'}


def check_run_method(state, row, recovery):
    run = Path(state) / 'runs' / row['tag']
    invocation = read(run / 'invocation.json')
    method = recovery['method']
    require(row['source_sha256'] == recovery['expected_sources'][row['module']],
            'Compiled source has not received exact independent source review: ' + row['module'])
    require(invocation['runner_sha256'] == method['files']['run_owned.py']['sha256']
            and invocation['launcher_sha256'] == method['files']['serialized_lean.py']['sha256']
            and invocation['common_driver_sha256'] == COMMON
            and invocation['environment_sha256'] == recovery['environment_sha256'],
            'Actual run differs from the reviewed harness or reconstructed environment: ' + row['tag'])
    require(invocation['fresh_root_parts_absent_before_launch'] is True,
            'Fresh output absence was not established before launch: ' + row['tag'])
    resolved = read(run / 'resolved-inputs-verification.json')
    require(resolved['authenticated_inventory_sha256'] == recovery['authenticated_index_sha256'],
            'Run resolution record names a different authenticated expected-input inventory: ' + row['tag'])
    minimum = (2400 if row['module'] == 'ContinuationInvariantAreaConsumer' else
               2200 if row['module'].endswith(('InvariantAreaBranes', 'InvariantAreaApplication', 'InvariantAreaAudit')) else 2000)
    require(invocation['minimum_available_MiB'] == minimum, 'Reviewed admission threshold changed: ' + row['tag'])
    for path in row['matching_operational_records']:
        native = read(path)
        require(native['minimum_available_MiB'] == minimum
                and native['memory_at_admission']['MemAvailable_KiB'] >= minimum * 1024,
                'Actual compiler launch did not satisfy its reviewed admission record: ' + row['tag'])
