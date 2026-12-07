#!/usr/bin/env python3
"""Package accepted evidence, or materialize its preserved raw evidence.

Preparation of this script grants no acceptance. `stage` requires exact external
SHA256 pins for an acceptance:true independent review and its frozen expectation.
It never invokes Lean, Lake, a scheduler, a verifier, Git, or network access.
Every ZIP member is authenticated again before any destination is created.

The bundle preserves complete receipts/logs/import/source/audit evidence. Actual
Lean output parts are deliberately not copied: their bytes remain anchored to
the recorded provider artifact/checkpoint. Materializing this bundle alone is
not a replacement for authenticating those original output bytes.
"""
import argparse
import copy
import hashlib
import io
import json
import lzma
import math
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tarfile
import zipfile

MAX_CHUNK = 4 * 1024 * 1024
REPOSITORY = 'gexahedron/unit-vector-flows-lean'
CANON_BASE = '/workspace/scratch/33b22a72589c'
CANON_REPO = CANON_BASE + '/unit-vector-flows-lean'
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
PROJECTION = '9b4f8b8bea2e4584cd744185fe1ffd6d54afae681101aaa15a3ee44f416ad790'
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
REQUIRED_CONTROLS = {
    'ImportHeaders.lean', 'adaptation-provenance.json', 'audit_evidence.py',
    'bootstrap_external.py', 'ci_common.py', 'expected-sources.json',
    'fetch_checkpoint.py', 'lean_build.py', 'package_evidence.py', 'prepare_ci.py',
    'run_validation.py', 'source_policy.py', 'targets.txt', 'verify_imports.py',
    'workflow.yml',
}
REQUIRED_PROVENANCE_ROLES = {
    'consumer-reconstruction', 'expectation-reconstruction',
    'immutable-source-provenance', 'archive-authentication',
    'helper-independent-review', 'consumer-independent-review',
    'original-contract', 'recovery-source-code',
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def meta(data):
    return {'bytes': len(data), 'sha256': sha(data)}


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode()


def pretty(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False)+'\n').encode()


def parse(data):
    def pairs(rows):
        result = {}
        for key, value in rows:
            check(key not in result, 'Duplicate JSON key: '+key)
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('Non-finite JSON number: '+value)
    return json.loads(data, object_pairs_hook=pairs, parse_constant=invalid)


def safe_relative(name):
    check(isinstance(name, str) and name and '\\' not in name, 'Invalid relative path')
    path = PurePosixPath(name)
    check(not path.is_absolute() and '..' not in path.parts and str(path) == name,
          'Unsafe/noncanonical relative path: '+name)
    check(name not in ('.', '..'), 'Empty relative path')
    return name


def read_file(path):
    path = Path(path)
    check(stat.S_ISREG(path.lstat().st_mode), 'Expected regular local file: '+str(path))
    return path.read_bytes()


def pinned_file(path, digest):
    check(isinstance(digest, str) and re.fullmatch('[0-9a-f]{64}', digest), 'Invalid SHA256 pin')
    data = read_file(path)
    check(sha(data) == digest, 'Local file differs from explicit pin: '+str(path))
    return data


def unpack_xz(stored, expected):
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)
    raw = decoder.decompress(stored)
    check(decoder.eof and decoder.unused_data == b'', 'Incomplete or concatenated XZ stream')
    check(decoder.check == lzma.CHECK_CRC64, 'XZ does not use CRC64')
    check(meta(raw) == expected, 'XZ raw content differs')
    return raw


class Bundle:
    """Build bytes in memory; writing the requested new directory is the last step."""
    def __init__(self):
        self.files = {}
        self.payloads = {}
        self.artifact_members = {}
        self.collections = {}

    def file(self, name, data):
        safe_relative(name)
        check(name not in self.files, 'Duplicate bundle file: '+name)
        self.files[name] = data

    def payload(self, label, base_name, raw, *, compress=False, origin=None):
        check(label not in self.payloads, 'Duplicate payload label: '+label)
        safe_relative(base_name)
        if compress:
            stored = lzma.compress(raw, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC64, preset=4)
            check(unpack_xz(stored, meta(raw)) == raw, 'XZ round-trip differs')
            base_name += '.xz'
        else:
            stored = raw
        count = max(1, math.ceil(len(stored)/MAX_CHUNK))
        chunks = []
        for number in range(count):
            data = stored[number*MAX_CHUNK:(number+1)*MAX_CHUNK]
            name = base_name if count == 1 else base_name+'.part-'+str(number).zfill(4)
            self.file(name, data)
            chunks.append({'path': name, **meta(data)})
        check(b''.join(self.files[c['path']] for c in chunks) == stored, 'Chunk round-trip differs')
        row = {'encoding': 'xz' if compress else 'identity', 'raw': meta(raw),
               'stored': meta(stored), 'chunks': chunks, 'origin': origin,
               'round_trip_verified': True}
        if compress:
            row['xz'] = {'format': 'XZ', 'check': 'CRC64', 'preset': 4}
        self.payloads[label] = row
        return label

    def artifact(self, name, raw, *, compress=False):
        check(name not in self.artifact_members, 'Duplicate artifact member mapping: '+name)
        label = 'artifact:'+name
        self.payload(label, 'artifact/'+name, raw, compress=compress,
                     origin={'kind': 'authenticated-artifact-member', 'path': name})
        self.artifact_members[name] = {'payload': label}

    def tar_collection(self, label, members):
        check(label not in self.collections, 'Duplicate collection')
        index = {safe_relative(n): meta(b) for n, b in sorted(members.items())}
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode='w', format=tarfile.PAX_FORMAT) as archive:
            for name, data in sorted(members.items()):
                info = tarfile.TarInfo(name)
                info.size = len(data)
                info.mtime = 0
                info.uid = info.gid = 0
                info.uname = info.gname = ''
                info.mode = 0o644
                archive.addfile(info, io.BytesIO(data))
        raw = buffer.getvalue()
        with tarfile.open(fileobj=io.BytesIO(raw), mode='r:') as archive:
            got = {}
            for member in archive:
                check(member.isfile() and member.name not in got, 'Invalid generated TAR member')
                safe_relative(member.name)
                got[member.name] = meta(archive.extractfile(member).read())
        check(got == index, 'Generated TAR member round-trip differs')
        payload = 'collection:'+label
        member_index = 'collection-index:'+label
        self.payload(payload, 'collections/'+label+'.tar', raw, compress=True,
                     origin={'kind': 'lossless-raw-artifact-members'})
        self.payload(member_index, 'collections/'+label+'-members.json', pretty(index), compress=True,
                     origin={'kind': 'complete-raw-tar-member-index'})
        self.collections[label] = {'payload': payload, 'member_index_payload': member_index,
                                   'members': len(index), 'raw_tar': meta(raw)}
        for name in index:
            check(name not in self.artifact_members, 'Artifact member already mapped: '+name)
            self.artifact_members[name] = {'collection': label, 'member': name}


def authenticate(args):
    review_raw = pinned_file(args.review, args.review_sha256)
    expected_raw = pinned_file(args.expectation, args.expectation_sha256)
    review, expected = parse(review_raw), parse(expected_raw)
    check(review.get('schema') == 'relative-readout-independent-reconstruction/v1', 'Unrecognized review')
    check(review.get('acceptance') is True and review.get('diagnostic_only') is False,
          'Durable acceptance staging requires an accepted independent review')
    check('verification_error' not in review, 'Review retains a verification error')
    check(expected.get('schema') == 'reconstructed-focused-frozen-expectation/v1', 'Unexpected expectation schema')
    for name in ('artifact', 'proof', 'run', 'executed'):
        check(review[name] == expected[name], 'Review/expectation identity differs: '+name)
    check(review['provider']['conclusion'] == 'success', 'Accepted provider is not successful')
    check(len(expected['targets']) == 5 and len(set(expected['targets'])) == 5, 'Exactly five owned roots required')
    check(set(review['owned']) == set(expected['targets']), 'Review owned-root inventory differs')
    verifier_raw = pinned_file(args.verifier, review['reconstructed_verifier_sha256'])
    frozen = {}
    frozen_raw = {}
    for label, row in expected['frozen_inputs'].items():
        check(re.fullmatch('[a-z_]+', label) is not None, 'Unsafe frozen-input label')
        raw = pinned_file(Path(args.expectation).parent/row['path'], row['sha256'])
        frozen_raw[label] = raw
        frozen[label] = parse(raw)
    needed = {'graph', 'parser', 'sources', 'package_configuration', 'projection',
              'policy', 'inherited_replay', 'live_metadata', 'main_ancestry', 'original_live'}
    check(needed <= set(frozen), 'Missing frozen proof/provider inputs')
    check(len(frozen['projection']) == 2226 and sha(canonical(frozen['projection'])) == PROJECTION,
          'Prerequisite projection pin/count differs')
    check(len(frozen['inherited_replay']) == 31 and len(set(frozen['inherited_replay'])) == 31,
          'Inherited replay count differs')
    pure_raw = pinned_file(Path(args.expectation).parent/expected['pure_audit_parser'],
                           expected['controls']['audit_evidence.py'])
    provenance_raw = pinned_file(args.provenance_index, args.provenance_sha256)
    provenance = parse(provenance_raw)
    check(provenance.get('schema') == 'relative-readout-durable-provenance-inputs/v1', 'Provenance index schema')
    roles, provenance_files = set(), {}
    for name, row in provenance['files'].items():
        safe_relative(name)
        check(isinstance(row.get('roles'), list), 'Provenance roles required: '+name)
        roles.update(row['roles'])
        provenance_files[name] = pinned_file(Path(args.provenance_index).parent/row['path'], row['sha256'])
    check(REQUIRED_PROVENANCE_ROLES <= roles, 'Incomplete reconstruction/review provenance roles')
    reconstruction = [parse(provenance_files[n]) for n, row in provenance['files'].items()
                      if 'consumer-reconstruction' in row['roles']]
    check(len(reconstruction) == 1 and reconstruction[0]['reconstructed_verifier_sha256'] == sha(verifier_raw),
          'Consumer reconstruction provenance/verifier differs')
    artifact_raw = pinned_file(args.artifact, expected['artifact']['sha256'])
    check(len(artifact_raw) == expected['artifact']['bytes'], 'Artifact byte size differs')
    z = zipfile.ZipFile(io.BytesIO(artifact_raw))
    infos = z.infolist()
    names = [i.filename for i in infos]
    check(len(names) == len(set(names)), 'Duplicate ZIP members')
    for info in infos:
        safe_relative(info.filename)
        kind = stat.S_IFMT(info.external_attr >> 16)
        check(not info.is_dir() and kind in (0, stat.S_IFREG) and not (info.flag_bits & 1),
              'Nonregular or encrypted ZIP member')
    manifest_raw = z.read('manifest.json')
    manifest = parse(manifest_raw)
    check(sha(manifest_raw) == review['manifest_sha256'], 'Review raw manifest differs')
    check(len(manifest['files']) == review['manifest_members'], 'Review manifest count differs')
    check(set(names) == set(manifest['files']) | {'manifest.json'}, 'Exact ZIP membership differs')
    for name, row in manifest['files'].items():
        check(meta(z.read(name)) == row, 'Artifact member hash/size differs: '+name)
    check(manifest['schema'] == 'relative-readout-focused-evidence/v1' and manifest['candidate_complete'] is True,
          'Artifact has no completed candidate')
    identity = {'source_commit': expected['proof'], 'run_id': str(expected['run']),
                'run_attempt': str(expected['attempt']), 'workflow_commit': expected['executed'],
                'workflow_sha': expected['executed'], 'compiler_sha256': COMPILER}
    for key, value in identity.items():
        check(manifest[key] == value, 'Manifest identity differs: '+key)
    controls = {n[len('helpers/'):] for n in names if n.startswith('helpers/')}
    check(set(expected['controls']) == controls == REQUIRED_CONTROLS, 'All fifteen controls required')
    for name, digest in expected['controls'].items():
        check(sha(z.read('helpers/'+name)) == digest, 'Control pin differs: '+name)
    check(z.read('helpers/audit_evidence.py') == pure_raw, 'Independent pure audit parser differs')
    source_pins = {**expected['owned_sources'], **expected['configuration'],
                   expected['manifest']['path']: expected['manifest']['sha256']}
    for path, digest in source_pins.items():
        check(sha(z.read('proof-source/'+path)) == digest, 'Source/configuration/manifest pin differs: '+path)
    check(parse(z.read('current-closure.json')) == frozen['graph'], 'Frozen graph differs')
    check(parse(z.read('exact-import-closure.json')) == frozen['parser'], 'Frozen actual parser differs')
    check(parse(z.read('transitive-source-replay-policy.json')) == frozen['policy'], 'Frozen replay policy differs')
    before, after = z.read('focused-prerequisites-before.json'), z.read('focused-prerequisites-after.json')
    check(before == after, 'Full before/after prerequisite reports are not byte-identical')
    prereq = parse(before)
    check(review['prerequisites']['raw_before_sha256'] == review['prerequisites']['raw_after_sha256'] == sha(before),
          'Reviewed prerequisite report raw hash differs')
    check(review['prerequisites']['canonical_sha256'] == sha(canonical(prereq)), 'Reviewed prerequisite content differs')
    check(review['prerequisites']['project'] == 2226 and review['prerequisites']['external'] == 8290
          and review['prerequisites']['recomputed_inherited_certificates'] == 31, 'Reviewed prerequisite counts differ')
    status = parse(z.read('focused-status.json'))
    candidate = parse(z.read('focused-acceptance-candidate.json'))
    check(candidate['schema'] == 'relative-readout-focused-candidate/v1'
          and candidate['status'] == 'strict-checks-complete-independent-review-required', 'Candidate schema/status')
    check(candidate['proof_source_commit'] == expected['proof'] and candidate['targets'] == expected['targets'], 'Candidate proof/targets')
    for key in ('run_id', 'run_attempt', 'workflow_commit', 'workflow_sha', 'compiler_sha256'):
        check(candidate[key] == identity[key], 'Candidate identity differs: '+key)
    check(candidate['owned_source_sha256'] == expected['owned_sources'], 'Candidate source pins differ')
    check(status['candidate_complete'] is True and set(status['targets']) == set(expected['targets']), 'Status completeness differs')
    owned_output_hashes = {}
    for module in expected['targets']:
        row = review['owned'][module]
        raw = z.read('receipts/'+module+'.json')
        receipt = parse(raw)
        log = z.read('logs/'+module+'.log')
        check(row['strict_fresh_pass'] is True and row['exit_code'] == 0, 'Owned strict pass missing: '+module)
        check(row['receipt_sha256'] == sha(raw) == candidate['target_receipts'][module], 'Owned receipt hash differs')
        check(row['log_sha256'] == sha(log) == receipt['log_sha256'], 'Complete owned log differs')
        check(receipt['stable'] is True and receipt['warningAsError'] is True
              and receipt['exit_code'] == 0 and receipt['all_six_artifacts'] is True, 'Owned receipt status differs')
        check(status['targets'][module]['status'] == 'passed', 'Owned status is not passed')
        check(row['source_sha256'] == expected['owned_sources'][module.replace('.', '/')+'.lean'], 'Owned source binding differs')
        check(receipt['sourceReplay']['before'] == receipt['sourceReplay']['after'] == row['source_certificate'], 'Reviewed owned source certificate differs')
        check(receipt['sourceReplay']['kind'] == 'fresh-compiler' and receipt['sourceReplay']['strictInvocation'] is True,
              'Owned strict fresh certificate differs')
        ci = receipt['ciExecution']
        check(ci == row['ciExecution'] and ci['GITHUB_RUN_ID'] == str(expected['run'])
              and ci['GITHUB_RUN_ATTEMPT'] == str(expected['attempt'])
              and ci['GITHUB_SHA'] == ci['CONSERVATION_CI_WORKFLOW_SHA'] == expected['executed'], 'Owned run/attempt binding differs')
        parts = {f'target-artifacts/{module.replace(".", "/")}{suffix}' for suffix in SUFFIXES}
        check(parts <= set(manifest['files']), 'Owned output part missing')
        output_hashes = {f'{CANON_REPO}/.lake/build/lib/lean/{module.replace(".", "/")}{suffix}':
                         manifest['files'][f'target-artifacts/{module.replace(".", "/")}{suffix}']['sha256']
                         for suffix in SUFFIXES}
        check(receipt['artifacts'] == row['artifacts'] == output_hashes, 'Reviewed actual owned output hashes differ')
        owned_output_hashes[module] = {name: manifest['files'][name] for name in sorted(parts)}
    audits = parse(z.read('audit-summary.json'))
    check(audits == review['audits'] == candidate['actual_origin_audit'], 'Full audit summary differs')
    check(candidate['audit_summary_sha256'] == sha(z.read('audit-summary.json')), 'Audit summary raw hash differs')
    replay = candidate['source_replay_validation']
    replay_modules = set(expected['targets']) | set(frozen['inherited_replay'])
    check(replay['schema'] == 'recursive-source-dag-sha256-v1' and replay['affected_count'] == 36,
          'Full replay envelope differs')
    check(replay['policy_sha256'] == sha(z.read('transitive-source-replay-policy.json')), 'Replay policy hash differs')
    check(len(replay['validated']) == 36 and {r['module'] for r in replay['validated']} == replay_modules,
          'All 36 replay rows required')
    for row in replay['validated']:
        module = row['module']
        raw = z.read('receipts/'+module+'.json')
        receipt = parse(raw)
        check(row['receipt'] == CANON_BASE+'/build/receipts/'+module+'.json', 'Replay receipt path differs')
        check(row['receipt_sha256'] == sha(raw) and row['certificate'] == receipt['sourceReplay']['before']
              == receipt['sourceReplay']['after'], 'Raw replay receipt/certificate differs')
    spec = parse(z.read('helpers/expected-sources.json'))
    check(candidate['original_provider'] == spec['original_provider']
          and candidate['original_checkpoint'] == spec['checkpoint'], 'Original checkpoint candidate pins differ')
    check(sha(z.read('original-checkpoint/inventory.json')) == spec['checkpoint']['inventory_sha256'], 'Original inventory raw pin differs')
    return {'review': review, 'review_raw': review_raw, 'expected': expected, 'expected_raw': expected_raw,
            'frozen': frozen, 'frozen_raw': frozen_raw, 'verifier_raw': verifier_raw, 'pure_raw': pure_raw,
            'provenance': provenance, 'provenance_raw': provenance_raw, 'provenance_files': provenance_files,
            'zip': z, 'manifest': manifest, 'manifest_raw': manifest_raw, 'before': before,
            'candidate': candidate, 'owned_output_hashes': owned_output_hashes, 'spec': spec}


def prepare_bundle(args, data):
    b = Bundle()
    z, expected, manifest = data['zip'], data['expected'], data['manifest']
    names = set(manifest['files'])
    # The original accepted review, original frozen expectation, and verifier
    # remain byte-for-byte unchanged. Rebased paths are generated only later.
    b.payload('independent-review', 'independent/review.json', data['review_raw'])
    b.payload('frozen-expectation-original', 'independent/frozen-expectation.original.json', data['expected_raw'])
    b.payload('independent-verifier', 'independent/review_focused_reconstructed.py', data['verifier_raw'])
    b.payload('provenance-index-original', 'independent/provenance-inputs.original.json', data['provenance_raw'])
    frozen_map = {}
    for label, raw in sorted(data['frozen_raw'].items()):
        payload = 'frozen:'+label
        b.payload(payload, 'frozen/'+label+'.json', raw, compress=len(raw)>100_000,
                  origin={'kind': 'independently-frozen-input', 'label': label,
                          'original_path': expected['frozen_inputs'][label]['path']})
        frozen_map[label] = payload
    for name, raw in sorted(data['provenance_files'].items()):
        b.payload('provenance:'+name, 'provenance/'+name, raw, compress=len(raw)>100_000,
                  origin={'kind': 'explicitly-reviewed-provenance', **data['provenance']['files'][name]})
    b.artifact('manifest.json', data['manifest_raw'], compress=True)
    direct = {
        'focused-acceptance-candidate.json', 'focused-status.json', 'bounded-summary.json',
        'audit-summary.json', 'ci-prepare.json', 'ci-console.log', 'ci-cache-pin.json',
        'checkpoint-adoption.json', 'transitive-source-replay-policy.json',
        'exact-import-parser.log', 'disk-preflight.json',
    }
    direct |= {n for n in names if n.startswith(('helpers/', 'proof-source/', 'original-checkpoint/'))}
    direct |= {'receipts/'+m+'.json' for m in expected['targets']}
    direct |= {'logs/'+m+'.log' for m in expected['targets']}
    check(direct <= names, 'Required durable evidence member missing')
    for name in sorted(direct):
        raw = z.read(name)
        b.artifact(name, raw, compress=name == 'original-checkpoint/inventory.json' or len(raw)>100_000)
    for name in ('current-closure.json', 'exact-import-closure.json'):
        b.artifact(name, z.read(name), compress=True)
    # Keep one exact, complete report for both original names, never a summary.
    label = 'identical-prerequisite-reports'
    b.payload(label, 'artifact/focused-prerequisites-identical.json', data['before'], compress=True,
              origin={'kind': 'two-byte-identical-authenticated-artifact-members'})
    both = ('focused-prerequisites-before.json', 'focused-prerequisites-after.json')
    for name in both:
        b.artifact_members[name] = {'payload': label}
    b.file('prerequisite-report-index.json', pretty({
        'schema': 'byte-identical-prerequisite-reports/v1',
        'original_members': {name: meta(z.read(name)) for name in both},
        'byte_identical': True, 'payload': label, 'complete_raw_report_preserved': True,
        'compression': b.payloads[label],
    }))
    # All 2,226 current prerequisite receipts and complete logs are preserved;
    # memory-retry history is included exactly when referenced by a receipt.
    members, histories = {}, set()
    for module, pin in sorted(data['frozen']['projection'].items()):
        name = 'receipts/'+module+'.json'
        raw = z.read(name)
        check(sha(raw) == pin['receipt_sha256'], 'Frozen raw prerequisite receipt differs: '+module)
        receipt = parse(raw)
        log_name = 'logs/'+module+'.log'
        log = z.read(log_name)
        check(sha(log) == receipt['log_sha256'], 'Prerequisite raw log differs: '+module)
        members[name], members[log_name] = raw, log
        if 'memoryRetry' in receipt:
            for row in receipt['memoryRetry']['history'].values():
                prefix = CANON_BASE+'/build/'
                check(row['path'].startswith(prefix+'receipts/history/'), 'Unexpected retry-history path')
                history_name = row['path'][len(prefix):]
                history_raw = z.read(history_name)
                check(sha(history_raw) == row['sha256'], 'Retry history raw hash differs')
                members[history_name] = history_raw
                histories.add(history_name)
    b.tar_collection('prerequisite-receipts-logs-history', members)
    # Complete bootstrap metadata, source/configuration inventories, external
    # output hashes, and command logs are retained without output part bytes.
    boot_logs = {}
    for name in sorted(n for n in names if n.startswith('ci-bootstrap/')):
        if name.startswith('ci-bootstrap/logs/'):
            boot_logs[name] = z.read(name)
        else:
            b.artifact(name, z.read(name), compress=len(z.read(name))>100_000)
    b.tar_collection('bootstrap-command-logs', boot_logs)
    b.file('owned-output-hashes.json', pretty(data['owned_output_hashes']))
    b.file('source-replay-validation.json', pretty(data['candidate']['source_replay_validation']))
    run = expected['run']
    original = data['spec']['original_provider']
    remote = {
        'schema': 'provider-pinned-output-anchors/v1', 'repository': REPOSITORY,
        'observation_scope': 'Historical authenticated observations. No assertion that a remote artifact remains downloadable in the future.',
        'owned': {'artifact': expected['artifact'], 'run_id': run, 'attempt': expected['attempt'],
                  'source_commit': expected['proof'], 'helper_head': expected['helper'],
                  'executed_workflow_commit': expected['executed'], 'pull_request': expected['pr'],
                  'workflow_path': expected['workflow_path'],
                  'run_url': f'https://github.com/{REPOSITORY}/actions/runs/{run}',
                  'artifact_download_api': f'https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{expected["artifact"]["id"]}/zip',
                  'raw_manifest_sha256': sha(data['manifest_raw'])},
        'original_checkpoint': {'provider': original, 'checkpoint': data['spec']['checkpoint'],
                  'run_url': f'https://github.com/{REPOSITORY}/actions/runs/{original["run_id"]}',
                  'artifact_download_api': f'https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{data["spec"]["checkpoint"]["artifact_id"]}/zip'},
        'compiler_sha256': COMPILER,
        'output_bytes_preserved_in_this_bundle': False,
        'full_zip_consumer_requires': 'Original provider ZIP/output part bytes, or a fresh compilation with new evidence. Hashes alone do not recreate or recheck missing output bytes.',
    }
    b.file('remote-output-anchors.json', pretty(remote))
    replay_map = {'schema': 'durable-replay-input-map/v1', 'frozen_input_payloads': frozen_map,
                  'original_expectation_payload': 'frozen-expectation-original',
                  'review_payload': 'independent-review', 'verifier_payload': 'independent-verifier',
                  'pure_audit_parser_payload': 'artifact:helpers/audit_evidence.py'}
    b.file('replay-input-map.json', pretty(replay_map))
    b.file('artifact-member-map.json', pretty({'schema': 'preserved-artifact-members/v1',
                                             'members': b.artifact_members,
                                             'not_copied': sorted(names-set(b.artifact_members)),
                                             'omitted_bytes_remain_bound_by_full_raw_manifest': True}))
    b.file('collections.json', pretty(b.collections))
    b.file('bundle-payloads.json', pretty(b.payloads))
    b.file('stage_durable_reconstructed.py', read_file(__file__))
    b.file('README.md', (
        '# Retained continuation readout evidence\n\n'
        'This bundle records the scoped five-root contribution accepted by the preserved independent review. '
        'The mathematical action remains Open. The full audit and original compiler logs are retained.\n\n'
        '## Preserved evidence\n\n'
        'All five raw owned receipts and logs, all 2,226 prerequisite receipts and logs, referenced retry histories, '
        'all 36 recursive source-certificate rows, all fifteen executed controls, full actual parser/import graphs, '
        'source/configuration pins, complete checkpoint inventory and provider records, independently frozen live '
        'run/main-ancestry observations, and reconstruction/review provenance are preserved losslessly. '
        'The two prerequisite reports are byte-identical; one complete XZ payload restores either original name. '
        'Every compressed payload uses XZ preset 4 with CRC64 and was round-trip checked. Large compressed streams '
        'are split into deterministic pieces no larger than 4 MiB, with the exact concatenated hash recorded.\n\n'
        '## Verification boundaries\n\n'
        'Source, receipt, direct-import inventory, recursive-certificate, and audit evidence can be replayed from '
        'the preserved inputs. Actual Lean output part bytes are not included. Their complete hashes and provider '
        'identities remain in the raw artifact manifest, original checkpoint inventory, and owned-output index. '
        'Re-running the original full ZIP consumer also rechecks actual output bytes and therefore requires the '
        'original provider ZIP/output bytes. If those artifacts expire, hashes alone do not replace those bytes; '
        'fresh compilation would produce a new evidence record. Provider snapshots here are authenticated historical '
        'observations, not promises of future download availability.\n\n'
        '## Materialize for inspection or replay\n\n'
        'Use the independently recorded `bundle-index.json` SHA256 with:\n\n'
        '```text\npython3 stage_durable_reconstructed.py materialize --bundle BUNDLE_DIRECTORY '
        '--index-sha256 EXPECTED_INDEX_SHA256 --output NEW_DIRECTORY\n```\n\n'
        'Materialization authenticates every stored file/chunk, rechecks every XZ/TAR round trip, and writes raw '
        'evidence plus a relocated expectation and the exact independent verifier. It does not invoke a compiler '
        'or verifier. With the original provider ZIP available, the printed consumer command can be run separately. '
        'The relocated expectation only changes input paths; the original expectation remains byte-identical.\n\n'
        '`bundle-index.json` lists every payload file. It excludes itself and its detached SHA256 sidecar to avoid '
        'a self-referential hash. The externally recorded index hash anchors the complete bundle.\n'
    ).encode())
    summary = {'schema': 'durable-readout-bundle/v1', 'acceptance': True,
               'scope': 'Scoped five-root contribution evidence; mathematical action remains Open.',
               'proof': expected['proof'], 'run': run, 'attempt': expected['attempt'],
               'helper': expected['helper'], 'executed': expected['executed'],
               'artifact': expected['artifact'], 'review': meta(data['review_raw']),
               'frozen_expectation': meta(data['expected_raw']), 'verifier': meta(data['verifier_raw']),
               'provenance_index': meta(data['provenance_raw']),
               'project_prerequisite_receipts': 2226, 'project_prerequisite_logs': 2226,
               'referenced_history_members': len(histories), 'recursive_source_rows': 36,
               'owned_roots': expected['targets'], 'compressed_round_trips_verified': True,
               'maximum_stored_chunk_bytes': MAX_CHUNK, 'output_part_bytes_included': False,
               'files': {name: meta(raw) for name, raw in sorted(b.files.items())},
               'index_exclusions': ['bundle-index.json', 'bundle-index.sha256']}
    return b, summary


def stage(args):
    output = Path(args.output)
    check(not output.exists() and not output.is_symlink(), 'Output must be a new path')
    data = authenticate(args)
    bundle, index = prepare_bundle(args, data)
    # No target directory exists before every identity, archive, compression,
    # and collection check above has succeeded.
    output.mkdir(parents=False, exist_ok=False)
    for name, raw in bundle.files.items():
        path = output/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    index_raw = pretty(index)
    (output/'bundle-index.json').write_bytes(index_raw)
    (output/'bundle-index.sha256').write_text(sha(index_raw)+'  bundle-index.json\n')
    observed = {str(p.relative_to(output)): meta(read_file(p)) for p in output.rglob('*') if p.is_file()
                and str(p.relative_to(output)) not in ('bundle-index.json', 'bundle-index.sha256')}
    check(observed == index['files'], 'Written bundle inventory differs')
    print(json.dumps({'output': str(output), 'bundle_index_sha256': sha(index_raw),
                      'files': len(index['files']), 'bytes': sum(r['bytes'] for r in index['files'].values()),
                      'review_sha256': sha(data['review_raw']), 'acceptance': True}, sort_keys=True))


def materialize(args):
    root, output = Path(args.bundle), Path(args.output)
    check(not output.exists() and not output.is_symlink(), 'Materialization output must be new')
    index_raw = pinned_file(root/'bundle-index.json', args.index_sha256)
    index = parse(index_raw)
    check(index['schema'] == 'durable-readout-bundle/v1' and index['acceptance'] is True, 'Bundle schema/acceptance')
    check(read_file(root/'bundle-index.sha256') == (sha(index_raw)+'  bundle-index.json\n').encode(), 'Index sidecar differs')
    stored_names = {str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() or p.is_symlink()}
    check(stored_names == set(index['files']) | {'bundle-index.json', 'bundle-index.sha256'}, 'Bundle file membership differs')
    for name, expected_meta in index['files'].items():
        safe_relative(name)
        check(meta(read_file(root/name)) == expected_meta, 'Bundle file bytes differ: '+name)
    payloads = parse(read_file(root/'bundle-payloads.json'))
    decoded = {}
    for label, row in payloads.items():
        chunks = []
        for part in row['chunks']:
            raw = read_file(root/safe_relative(part['path']))
            check(meta(raw) == {'bytes': part['bytes'], 'sha256': part['sha256']}, 'Chunk hash differs')
            check(len(raw) <= MAX_CHUNK, 'Oversized chunk')
            chunks.append(raw)
        stored = b''.join(chunks)
        check(meta(stored) == row['stored'], 'Concatenated payload differs')
        if row['encoding'] == 'xz':
            raw = unpack_xz(stored, row['raw'])
        else:
            check(row['encoding'] == 'identity', 'Unknown encoding')
            raw = stored
            check(meta(raw) == row['raw'], 'Raw payload differs')
        decoded[label] = raw
    collections = parse(read_file(root/'collections.json'))
    collection_members = {}
    for label, row in collections.items():
        expected_members = parse(decoded[row['member_index_payload']])
        raw = decoded[row['payload']]
        check(meta(raw) == row['raw_tar'], 'TAR stream hash differs')
        actual = {}
        with tarfile.open(fileobj=io.BytesIO(raw), mode='r:') as archive:
            for member in archive:
                name = safe_relative(member.name)
                check(member.isfile() and name not in actual, 'Nonregular/duplicate TAR member')
                actual[name] = archive.extractfile(member).read()
        check({n: meta(b) for n, b in actual.items()} == expected_members and len(actual) == row['members'], 'TAR full member index differs')
        collection_members[label] = actual
    member_map = parse(read_file(root/'artifact-member-map.json'))['members']
    writes = {}
    for name, source in member_map.items():
        safe_relative(name)
        if 'payload' in source:
            raw = decoded[source['payload']]
        else:
            raw = collection_members[source['collection']][source['member']]
        writes['evidence/'+name] = raw
    # Preserve raw originals plus the complete decoded frozen/provenance inputs.
    for label, raw in decoded.items():
        if label.startswith('provenance:'):
            writes['provenance/'+safe_relative(label[len('provenance:'):])] = raw
    replay = parse(read_file(root/'replay-input-map.json'))
    original = decoded[replay['original_expectation_payload']]
    expected = parse(original)
    relocated = copy.deepcopy(expected)
    for label, payload in replay['frozen_input_payloads'].items():
        raw = decoded[payload]
        check(sha(raw) == expected['frozen_inputs'][label]['sha256'], 'Frozen original binding differs')
        name = 'inputs/'+label+'.json'
        writes[name] = raw
        relocated['frozen_inputs'][label]['path'] = name
    relocated['pure_audit_parser'] = 'audit_evidence.py'
    writes['audit_evidence.py'] = decoded[replay['pure_audit_parser_payload']]
    writes['frozen-expectation.original.json'] = original
    writes['rerun-expectation.json'] = pretty(relocated)
    writes['independent-review.json'] = decoded[replay['review_payload']]
    writes['review_focused_reconstructed.py'] = decoded[replay['verifier_payload']]
    check(meta(writes['review_focused_reconstructed.py']) == index['verifier'], 'Preserved verifier binding differs')
    output.mkdir(parents=False, exist_ok=False)
    for name, raw in writes.items():
        path = output/safe_relative(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    command = [sys.executable, str(output/'review_focused_reconstructed.py'), '--artifact', 'ORIGINAL_PROVIDER_ZIP',
               '--expectation', str(output/'rerun-expectation.json'), '--output', str(output/'rerun-review.json')]
    print(json.dumps({'materialized': str(output), 'raw_files': len(writes), 'consumer_command_not_executed': command,
                      'requires_original_output_bytes': True, 'compiler_invoked': False}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    create = commands.add_parser('stage', help='Prepare a new bundle only after an explicitly pinned accepted review')
    for name in ('artifact', 'review', 'review-sha256', 'expectation', 'expectation-sha256',
                 'verifier', 'provenance-index', 'provenance-sha256', 'output'):
        create.add_argument('--'+name, required=True)
    restore = commands.add_parser('materialize', help='Verify and restore preserved raw evidence; does not run the consumer')
    for name in ('bundle', 'index-sha256', 'output'):
        restore.add_argument('--'+name, required=True)
    args = parser.parse_args()
    try:
        (stage if args.command == 'stage' else materialize)(args)
    except (ValueError, KeyError, OSError, zipfile.BadZipFile, lzma.LZMAError, tarfile.TarError) as error:
        print('REFUSED: '+str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
