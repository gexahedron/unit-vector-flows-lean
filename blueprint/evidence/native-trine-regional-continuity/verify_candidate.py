#!/usr/bin/env python3
"""Independent, read-only verifier for the exact native-continuity evidence ZIP.

This does not execute the builder or deserialize Lean artifacts. It checks the
archived compiler evidence and exact-byte bindings. Project prerequisites may
be inherited; official external caches remain an explicitly inherited basis.
Provider authentication is a separate required input, collected through the
GitHub connector, and must show the completed successful run/job/artifact.
"""
import argparse
import base64
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import zipfile

PROOF = None
BASELINE = '1cabafaff1e8a0c9833e419511dd08a774218a27'
WORKFLOW_HEAD = None
RUN = None
JOB = None
WORKFLOW = None
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
LEAN_ARCHIVE = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
LOGICAL = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
LEAN = '/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
PREFIX = 'JainFirst.Pairwise.'
# Public names below are fully qualified: the coherent consumers use the producer namespace.
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
CONFIGS = ('lean-toolchain', 'lake-manifest.json', 'lakefile.toml')
STANDARDS = {'propext', 'Classical.choice', 'Quot.sound'}
PUBLIC = {'NativeTrineRegionalContinuityTube': [('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuousOn_splicedCompactTube',
                                        'theorem')],
 'NativeTrineRegionalContinuity': [('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_compactValues',
                                    'theorem'),
                                   ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap',
                                    'theorem'),
                                   ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_nativeStrip_map',
                                    'theorem')],
 'NativeTrineRegionalContinuityFamily': [('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.regionalRayInclusion',
                                          'definition'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalRayInclusion',
                                          'theorem'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.regionalSourceNeighborhood',
                                          'definition'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.isOpen_regionalSourceNeighborhood',
                                          'theorem'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.mem_regionalSourceNeighborhood',
                                          'theorem'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.regionalSourceParameter',
                                          'definition'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalSourceParameter',
                                          'theorem'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.regionalSourceCoordinates',
                                          'definition'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap_on_ray',
                                          'theorem'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_nativeStrip_map_on_ray',
                                          'theorem'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_recovery_map_on_ray',
                                          'theorem'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_recovery_on_ray',
                                          'theorem'),
                                         ('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_quotient_on_ray',
                                          'theorem')],
 'NativeTrineRegionalContinuityLocal': [('JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap_on_ray_of_local_coordinates',
                                         'theorem')],
 'NativeTrineCoherentEscape': [('JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nonstationaryNeck_of_originalLocalPacket',
                                'theorem'),
                               ('JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_neck_quotient_outside_compacts_of_originalLocalPacket',
                                'theorem')],
 'NativeTrineCoherentContinuity': [('JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_regionalSourceCoordinates',
                                    'theorem'),
                                   ('JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_physicalMap',
                                    'theorem'),
                                   ('JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_recoveredStrip',
                                    'theorem'),
                                   ('JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_quotient',
                                    'theorem')]}
NAMES = (*PUBLIC, 'NativeTrineRegionalContinuityAudit')
HASHES = {}
NORMAL_HIGH_MODULES = {
    'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision',
    'JainFirst.Floer.Cards.TorusAlgebraBaseChange',
    'JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives',
    'JainFirst.Floer.V4.PairExistence.StationaryStripTrace',
}
MEMORY_FAILURE = (
    b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: "
    b"excessive memory consumption detected at 'interpreter' "
    b"(potential solution: increase memory consumption threshold)")
MAX_FAILED_RECEIPT_BYTES = 4 * 1024 * 1024
MAX_FAILED_LOG_BYTES = 4096


def normal_project_memory(module):
    if module in {PREFIX + name for name in NAMES} or module in NORMAL_HIGH_MODULES:
        return 10000
    return 6144 if module == 'JainFirst.DiscRotatingFredholm' else 4096


def project_command(node, memory, strict):
    return [LEAN, '-j1', '-M' + str(memory)] + (
        ['-DwarningAsError=true'] if strict else []) + [
        '-o', node['output'], '-i', node['output'][:-6] + '.ilean', node['source']]


def invocation_times(receipt):
    ci = receipt['ciExecution']
    for key in ('GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT'):
        require(isinstance(ci.get(key), str) and
                re.fullmatch(r'[1-9][0-9]*', ci[key]) is not None, 'Invalid retry run identity')
    for key in ('GITHUB_SHA', 'CONSERVATION_CI_WORKFLOW_SHA'):
        require(isinstance(ci.get(key), str) and
                re.fullmatch(r'[0-9a-f]{40}', ci[key]) is not None, 'Invalid retry helper identity')
    require(ci['GITHUB_SHA'] == ci['CONSERVATION_CI_WORKFLOW_SHA'], 'Retry workflow identity differs')
    start, finish = ci['started_unix_time'], ci['finished_unix_time']
    require(all(type(t) in (int, float) and math.isfinite(t) for t in (start, finish))
            and 0 < start <= finish, 'Invalid retry invocation times')
    return start, finish


def verified_project_memory(module, node, receipt, read_archive):
    """Independently check the frozen normal recipe or full inherited retry evidence.

    No helper code is imported or executed. Both embedded failure bytes and their
    separate archived history entries must agree. Owned roots cannot use retries.
    """
    budget = normal_project_memory(module)
    if 'memoryRetry' not in receipt:
        return budget, None
    require(module not in {PREFIX + name for name in NAMES} and
            node['root'] == LOGICAL and budget in (4096, 6144), 'Ineligible memory retry')
    envelope = receipt['memoryRetry']
    require(envelope['schema'] == 'gexahedron.lean-memory-retry/v1' and
            type(envelope['retry_number']) is int and envelope['retry_number'] == 1 and
            type(envelope['retry_memory_mib']) is int and envelope['retry_memory_mib'] == 10000,
            'Unsupported memory retry envelope')
    raw64, log64 = envelope['failed_receipt_b64'], envelope['failed_log_b64']
    require(isinstance(raw64, str) and len(raw64) <= 4 * ((MAX_FAILED_RECEIPT_BYTES + 2) // 3)
            and isinstance(log64, str) and len(log64) <= 4 * ((MAX_FAILED_LOG_BYTES + 2) // 3),
            'Oversized embedded memory failure')
    first_bytes = base64.b64decode(raw64, validate=True)
    first_log = base64.b64decode(log64, validate=True)
    require(len(first_bytes) <= MAX_FAILED_RECEIPT_BYTES and len(first_log) <= MAX_FAILED_LOG_BYTES,
            'Decoded failure exceeds limits')
    require(sha(first_bytes) == envelope['failed_receipt_sha256'] and
            sha(first_log) == envelope['failed_log_sha256'], 'Embedded failure digest mismatch')
    first = read_json(first_bytes)
    require(first['module'] == module and 'memoryRetry' not in first and
            'verificationKind' not in first, 'Nested or indirect memory failure')
    require(type(first['exit_code']) is int and first['exit_code'] != 0 and first['stable'] is True,
            'Not a stable failed compiler invocation')
    require(first_log.strip() == MEMORY_FAILURE and sha(first_log) == first['log_sha256'],
            'Not the exact observed memory exception')
    require(first['compilerDistribution'] == {'release': 'v4.36.0', 'lean_binary_sha256': COMPILER}
            and first['cwd'] == LOGICAL and first['warningAsError'] is False
            and first['command'] == project_command(node, budget, False), 'Failed baseline recipe differs')
    require(first['packageOptions'] == [] and first['packageConfiguration'] == {}
            and first['source_and_imports_before'] == first['source_and_imports_after'],
            'Failed input/configuration snapshots differ')
    require(isinstance(first.get('environment_sha256'), str) and
            re.fullmatch(r'[0-9a-f]{64}', first['environment_sha256']) is not None,
            'Missing failed environment fingerprint')
    first_start, first_finish = invocation_times(first)
    if 'sourceReplay' in first:
        replay = first['sourceReplay']
        require(replay['kind'] == 'fresh-compiler' and replay['strictInvocation'] is False
                and replay['before'] == replay['after'] and replay['started_unix_time'] == first_start
                and type(replay['finished_unix_time']) in (int, float)
                and math.isfinite(replay['finished_unix_time']) and first_finish <= replay['finished_unix_time'],
                'Failed recursive source certificate is unstable')
    require(type(envelope['baseline_memory_mib']) is int and envelope['baseline_memory_mib'] == budget
            and envelope['failed_ci'] == first['ciExecution'], 'Failure producer identity differs')
    stem = module + '.' + envelope['failed_receipt_sha256']
    history = '/workspace/scratch/33b22a72589c/build/receipts/history/'
    require(envelope['history'] == {
        'receipt': {'path': history + stem + '.json', 'sha256': envelope['failed_receipt_sha256']},
        'log': {'path': history + stem + '.log', 'sha256': envelope['failed_log_sha256']}},
        'Memory failure history identity differs')
    require(read_archive('receipts/history/' + stem + '.json') == first_bytes and
            read_archive('receipts/history/' + stem + '.log') == first_log,
            'Separately archived memory failure bytes differ')
    require(receipt['module'] == module and 'verificationKind' not in receipt and receipt['stable'] is True
            and receipt['command'] == project_command(node, 10000, False), 'Retry recipe differs')
    require(first['command'][:2] + ['-M10000'] + first['command'][3:] == receipt['command'],
            'Retry changed more than the memory cap')
    for key in ('cwd', 'warningAsError', 'packageOptions', 'packageConfiguration',
                'compilerDistribution', 'environment_sha256'):
        require(receipt[key] == first[key], 'Retry changed ' + key)
    require(receipt['source_and_imports_before'] == receipt['source_and_imports_after'] ==
            first['source_and_imports_after'], 'Inputs changed between memory attempts')
    start, finish = invocation_times(receipt)
    require(envelope['retry_ci'] == receipt['ciExecution'] and all(
        receipt['ciExecution'][key] == first['ciExecution'][key] for key in
        ('GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT', 'GITHUB_SHA', 'CONSERVATION_CI_WORKFLOW_SHA')),
        'Memory attempts come from different producers')
    admission = envelope['admission']
    require(type(admission['other_workers']) is int and admission['other_workers'] == 0
            and type(admission['available_memory_mib']) is int and admission['available_memory_mib'] >= 12048
            and type(admission['unix_time']) in (int, float) and math.isfinite(admission['unix_time'])
            and first_finish <= admission['unix_time'] <= start, 'Invalid isolated retry admission')
    require(('sourceReplay' in first) == ('sourceReplay' in receipt), 'Retry changed replay presence')
    if 'sourceReplay' in receipt:
        earlier, later = first['sourceReplay'], receipt['sourceReplay']
        require(all(earlier[key] == later[key] for key in ('kind', 'strictInvocation', 'before', 'after'))
                and earlier['finished_unix_time'] <= admission['unix_time']
                and later['started_unix_time'] == start
                and type(later['finished_unix_time']) in (int, float)
                and math.isfinite(later['finished_unix_time']) and finish <= later['finished_unix_time'],
                'Recursive source evidence changed between memory attempts')
    return 10000, {'module': module, 'baseline_memory_mib': budget,
                   'retry_memory_mib': 10000, 'failed_receipt_sha256': sha(first_bytes),
                   'failed_log_sha256': sha(first_log), 'producer': receipt['ciExecution'],
                   'admission': admission, 'separate_history_verified': True}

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
    global PROOF, WORKFLOW_HEAD, RUN, JOB, WORKFLOW, HASHES
    PROOF, WORKFLOW_HEAD = args.proof, args.helper_commit
    RUN, JOB, WORKFLOW = str(args.run_id), args.job_id, args.workflow_id
    require(re.fullmatch(r'[0-9a-f]{40}', PROOF) is not None, 'Expected immutable proof SHA')
    require(re.fullmatch(r'[0-9a-f]{40}', WORKFLOW_HEAD) is not None, 'Expected immutable helper SHA')
    def git(*command):
        return subprocess.check_output(['git', '-C', str(args.repo), *command])
    @lru_cache(None)
    def blob(path, commit=None):
        return git('show', (PROOF if commit is None else commit) + ':' + path)
    spec = read_json(blob('.github/scripts/trine-native-continuity-v6/expected-sources.json', WORKFLOW_HEAD))
    require(PROOF == '3ef4622c4de235583424cc1261a04d03568de9b0', 'This verifier is frozen for the corrected second proof')
    require(spec['source_commit'] == PROOF, 'Published helper pins another proof source')
    require(spec['checkpoint_key'] == 'trine-native-continuity-v5-linux-x64-ecb52-run-47680314318-attempt-1', 'Wrong failed-v5 progress key')
    require(spec['checkpoint_marker'] == {'schema': 'trine-native-continuity-exact-source-cache/v5', 'source_commit': 'd010a74756087defeed24f3642741535cae8a0d6', 'original_baseline_source': '1cabafaff1e8a0c9833e419511dd08a774218a27', 'compiler_sha256': 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00', 'run_id': '47680314318', 'run_attempt': '1', 'scope': 'Per-module receipt and full changed-source replay guards remain mandatory on restoration.'}, 'Wrong failed-v5 progress marker')
    require(spec['checkpoint_observation'] == {'status': 'failed-run-progress-only-not-acceptance', 'run_id': 47680314318, 'job_id': 146179592061, 'helper_commit': '00e7143dea3c96d0b27fda49bad4e4a0ba57ecf0', 'proof_source_commit': 'd010a74756087defeed24f3642741535cae8a0d6', 'checkpoint_key': 'trine-native-continuity-v5-linux-x64-ecb52-run-47680314318-attempt-1', 'provider_sha256': '9b26a0baa09d251df55624552cceed75d42c73097702370fcf7cb12a70aa34cb', 'job_log_sha256': 'c1e32d799cd8daeca4b169958578af3a9093dba0ea73fd0bdfbe8bb8c4743aba'}, 'Wrong failed-v5 progress provenance')
    require(spec['source_statement_review'] == {'file': 'coherent-bridges-and-producer-upstream-discharged.md', 'sha256': 'f724b48ebf359b6b1510c0fcba108cd6accdf8182c8f8e49ac7d6b2086b8187a', 'proof_source_commit': '3ef4622c4de235583424cc1261a04d03568de9b0', 'scope': 'Independent source and statement review only; not compiler or artifact acceptance.'}, 'Wrong current source/statement review binding')
    # Predecessor progress supplies no acceptance; current provider success remains mandatory.
    require(spec['targets'] == [PREFIX + name for name in NAMES], 'Published exact seven-root inventory')
    require(spec['audit_module'] == PREFIX + 'NativeTrineRegionalContinuityAudit', 'Published audit identity')
    expected_paths = {'JainFirst/Pairwise/' + name + '.lean' for name in NAMES}
    require(set(spec['files']) == expected_paths, 'Published owned-source scope')
    HASHES = {name: spec['files']['JainFirst/Pairwise/' + name + '.lean'] for name in NAMES}
    targets = {PREFIX + name for name in HASHES}
    source_files = {'JainFirst/Pairwise/' + name + '.lean': value for name, value in HASHES.items()}
    require(len(targets) == 7, 'reviewer target inventory mismatch')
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
        require(manifest['schema'] == 'trine-native-continuity-evidence/v6', 'manifest schema')
        require(manifest['source_commit'] == PROOF and manifest['compiler_sha256'] == COMPILER, 'manifest identity')
        require(manifest['run_id'] == RUN and manifest['run_attempt'] == '1', 'manifest run identity')
        require(manifest['candidate_complete'] is True, 'incomplete candidate')
        inventory = manifest['files']
        require(set(inventory) == set(names) - {'manifest.json'}, 'ZIP inventory incomplete')
        for path, recorded in inventory.items():
            body = raw(path)
            require(recorded == {'bytes': len(body), 'sha256': sha(body)}, 'ZIP entry mismatch: ' + path)
        require(data('ci-cache-pin.json') == spec['checkpoint_marker'], 'Restored exact predecessor marker differs from reviewed helper pin')
        candidate = data('trine-native-continuity-v6-acceptance-candidate.json')
        require(candidate['schema'] == 'trine-native-continuity-hosted-candidate/v6', 'candidate schema')
        require(candidate['status'] == 'strict-checks-complete-independent-review-required', 'candidate not complete')
        require(candidate['proof_source_commit'] == PROOF and candidate['compiler_sha256'] == COMPILER, 'candidate identity')
        require(candidate['run_id'] == RUN and candidate['run_attempt'] == '1', 'candidate run')
        require(set(candidate['targets']) == targets and len(candidate['targets']) == 7, 'target inventory')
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
        require(bootstrap['helper_sha256'] == sha(blob('.github/scripts/trine-native-continuity-v6/bootstrap_external.py', WORKFLOW_HEAD)), 'Bootstrap helper differs from reviewed commit')
        published_builder_hash = sha(blob('.github/scripts/trine-native-continuity-v6/lean_build.py', WORKFLOW_HEAD))
        require(bootstrap['builder_sha256'] == published_builder_hash and
                source_snapshot['/workspace/scratch/33b22a72589c/build/lean_build.py'] == published_builder_hash,
                'Executed builder differs from the published reviewed helper')
        published_targets_hash = sha(blob('.github/scripts/trine-native-continuity-v6/targets.txt', WORKFLOW_HEAD))
        require(bootstrap['target_inventory_sha256'] == published_targets_hash and
                source_snapshot['/workspace/scratch/33b22a72589c/build/new-targets.txt'] == published_targets_hash,
                'Executed target inventory differs from the published reviewed helper')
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
        verified_retries = []
        for m, q in receipts.items():
            node = nodes[m]
            require(q['module'] == m and q['exit_code'] == 0 and q['stable'] is True, 'project receipt failed: ' + m)
            require(q['all_six_artifacts'] is True, 'incomplete project outputs: ' + m)
            require(q.get('verificationKind') is None, 'non-direct project reuse requires additional reviewer: ' + m)
            require(q['compilerDistribution']['lean_binary_sha256'] == COMPILER, 'project compiler: ' + m)
            require(q['cwd'] == LOGICAL and isinstance(q['warningAsError'], bool), 'project cwd/strictness')
            command = q['command']
            memory, retry_evidence = verified_project_memory(m, node, q, raw)
            if retry_evidence is not None:
                verified_retries.append(retry_evidence)
            expected = project_command(node, memory, q['warningAsError'])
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
        require(len(owned_output_paths) == 42, 'owned part count')
        require({p for p in names if p.startswith('target-artifacts/')} == owned_output_paths, 'owned artifact scope')
        audit_log = raw('logs/' + PREFIX + 'NativeTrineRegionalContinuityAudit.log').decode()
        audit_rows, summaries = [], []
        for line in audit_log.splitlines():
            for marker, destination in [('NATIVE_TRINE_CONTINUITY_AXIOMS ', audit_rows), ('NATIVE_TRINE_CONTINUITY_ORIGIN ', summaries)]:
                if marker in line:
                    destination.append(read_json(line.split(marker, 1)[1]))
        owners = {PREFIX + owner for owner in PUBLIC}
        required = {name: (PREFIX + owner, kind) for owner, heads in PUBLIC.items() for name, kind in heads}
        require(len(required) == 24 and Counter(kind for _, kind in required.values()) == {'theorem': 20, 'definition': 4}, 'reviewer public inventory')
        require(len(summaries) == len(owners) == 6 and {s['module'] for s in summaries} == owners, 'audit origins')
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
            require(run['path'] == '.github/workflows/trine-compact-escape-validation.yml', 'provider workflow path')
            require(job['id'] == JOB and job['run_id'] == int(RUN) and job['status'] == 'completed' and job['conclusion'] == 'success', 'provider job not successful')
            require(all(step['conclusion'] == 'success' for step in job['steps']), 'provider non-successful step')
            require(provider['merge_commit_sha'] == candidate['workflow_commit'] == candidate['workflow_sha'], 'workflow synthetic-merge identity')
            require(artifact['name'] == 'trine-native-continuity-v6-evidence-' + RUN + '-1' and not artifact['expired'], 'provider artifact identity')
            require(artifact['workflow_run']['id'] == int(RUN) and artifact['workflow_run']['head_sha'] == WORKFLOW_HEAD, 'provider artifact run')
            require(artifact['size_in_bytes'] == args.archive.stat().st_size and artifact['digest'] == 'sha256:' + zip_digest, 'provider archive digest')
            require(provider['authentication'] == 'independently-read-through-github-connector', 'provider authentication declaration')
            provider_status = 'success-authenticated'
        result = {
         'schema': 'independent-native-continuity-evidence-review/v6',
         'status': 'packet-pass-provider-' + provider_status,
         'proof_source_commit': PROOF, 'run_id': int(RUN), 'job_id': JOB,
         'zip_sha256': zip_digest, 'zip_entries': len(names),
         'reviewer_script_sha256': sha(Path(__file__).read_bytes()),
         'owned_targets': 7, 'owned_strict_artifact_parts': 42,
         'source_closure_modules': len(nodes), 'project_receipts': len(project),
         'external_inherited_cache_modules': len(external),
         'recursive_source_replay_modules': len(affected_modules),
         'current_run_project_invocations': sum(q.get('ciExecution', {}).get('GITHUB_RUN_ID') == RUN for q in receipts.values()),
         'inherited_project_receipts': sum(q.get('ciExecution', {}).get('GITHUB_RUN_ID') != RUN for q in receipts.values()),
         'reviewed_builder_sha256': published_builder_hash,
         'normal_resource_recipes_verified': len(project) - len(verified_retries),
         'independently_verified_memory_retries': verified_retries,
         'audit': {'origins': 6, 'declarations': len(audit_rows),
          'private_declarations': sum(row['private'] for row in audit_rows),
          'required_public': 24, 'required_kinds': {'theorem': 20, 'definition': 4},
          'axioms': sorted({a for row in audit_rows for a in row['axioms']}),
          'origin_summaries': summaries},
         'scope': 'Independent exact-byte and compiler-evidence review; inherited project receipt/artifact chains and official pinned external caches are not claimed as freshly replayed proof kernels. Blueprint statuses remain a separate same-family contract review.'}
        if args.output:
            args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
        print(json.dumps(result, indent=2, sort_keys=True))

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--repo', type=Path, default=Path('/workspace/scratch/ecb52ac89d85/unit-vector-flows-lean'))
    parser.add_argument('--provider', type=Path, required=True)
    parser.add_argument('--proof', required=True)
    parser.add_argument('--helper-commit', required=True)
    parser.add_argument('--run-id', type=int, required=True)
    parser.add_argument('--job-id', type=int, required=True)
    parser.add_argument('--workflow-id', type=int, required=True)
    parser.add_argument('--output', type=Path)
    main(parser.parse_args())
