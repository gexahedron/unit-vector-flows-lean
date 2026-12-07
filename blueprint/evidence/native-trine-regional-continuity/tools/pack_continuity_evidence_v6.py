#!/usr/bin/env python3
"""Preserve a previously accepted native-continuity archive without compiled outputs.

Packing requires the exact provider ZIP, frozen full-ZIP acceptance, and the
separate final-artifact review. This tool does not grant compiler acceptance.
It writes only a new output directory; existing evidence/reviews are untouched.
Packing also requires explicit reviewed helper-commit/run-ID pins. For retained
verification those recorded pins may optionally be supplied again independently.
--verify checks retained original metadata and prior acceptance records only.
"""
import argparse
import base64
from collections import defaultdict
from contextlib import contextmanager
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import sys
import tempfile
import zipfile

sys.dont_write_bytecode = True

PROOF = '3ef4622c4de235583424cc1261a04d03568de9b0'
HELPER = None
RUN = None
ATTEMPT = 1
VERIFIER = '7ea5b087a9bf75eb10d8cb1c28a017079886ce41662d195fca84f1e4dbe4b02c'
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
LOGICAL = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
LEAN = '/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
PREFIX = 'JainFirst.Pairwise.'
# Exact public heads span the regional and coherent-producer namespaces.
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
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
TARGETS = tuple(PREFIX + name for name in NAMES)
SOURCE_HASHES = {'JainFirst/Pairwise/NativeTrineRegionalContinuityTube.lean': '55f555f49e76323d93e8e8d05e3e9f0e91981fb64c593e58e84afce6fd5dfe3e',
 'JainFirst/Pairwise/NativeTrineRegionalContinuity.lean': '3d23f713348459ebdaa9d7f23f555e3d390a6071e2b2e2b4acd4e6f757aac3dd',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityFamily.lean': 'af553b7019f8f23fdeccb56a3d06c2910747fe7c0554eaac9bf1b7b90d14e1e4',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityLocal.lean': 'd3c436a7f9763d05494650cded754c3ce27f3949ce204738b75dabd23385443d',
 'JainFirst/Pairwise/NativeTrineCoherentEscape.lean': 'ebd0c3b8e877d4003f8a4348dee75e7ff9058912ac749eb4a4e41e0d36f77337',
 'JainFirst/Pairwise/NativeTrineCoherentContinuity.lean': '4649ba30f4529321b83d0ac88af2ca8374705e7431667fdc7399f5959e51875f',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityAudit.lean': 'f5104181ad3a98419cf84a0183c73128606798767cad7e2a932791324a9e7f14'}
OMITTED = {f'target-artifacts/{module.replace(".", "/")}{suffix}'
           for module in TARGETS for suffix in SUFFIXES}
CANDIDATE = 'trine-native-continuity-v6-acceptance-candidate.json'
AUDIT_LOG = 'logs/' + PREFIX + 'NativeTrineRegionalContinuityAudit.log'
SCHEMA = 'native-trine-regional-continuity-durable-evidence/v6'
PACK_SCHEMA = 'native-trine-regional-continuity-original-metadata-jsonl/v6'
PART_SCHEMA = 'native-trine-regional-continuity-metadata-parts/v6'
PART_BYTES = 1024 * 1024
PART_DIRECTORY = 'original-metadata.jsonl.gz.parts'
PART_MANIFEST = 'original-metadata-parts.json'
MAX_ENTRY_BYTES = 128 * 1024 * 1024
MAX_METADATA_BYTES = 512 * 1024 * 1024
MAX_JSON_LINE_BYTES = 4 * ((MAX_ENTRY_BYTES + 2) // 3) + 65536
PLAIN_REVIEW = 'review/accepted-full-archive-review.json'
PLAIN_PROVIDER = 'review/provider-metadata.json'
PLAIN_INDEPENDENT = 'review/independent-artifact-acceptance.json'
PLAIN_REPORT = 'review/independent-artifact-report.md'
PLAIN_VERIFIER = 'review/verify_candidate.py'
PLAIN_PACKAGER = 'review/pack_continuity_evidence.py'
PLAIN_STATEMENT = 'review/coherent-bridges-and-producer-upstream-discharged.md'
STATEMENT_REVIEW_SHA256 = 'f724b48ebf359b6b1510c0fcba108cd6accdf8182c8f8e49ac7d6b2086b8187a'
FIXED_FILES = {
    PART_MANIFEST, 'original-manifest.json', 'compiled-output-digests.json',
    'audit/declarations.jsonl', 'audit/origins.json', 'README.md',
    PLAIN_REVIEW, PLAIN_PROVIDER, PLAIN_INDEPENDENT, PLAIN_REPORT, PLAIN_VERIFIER, PLAIN_PACKAGER, PLAIN_STATEMENT,
} | {'owned/' + prefix + module + suffix for module in TARGETS
     for prefix, suffix in (('receipts/', '.json'), ('logs/', '.log'))}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def sha_file(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def identity(raw):
    return {'bytes': len(raw), 'sha256': sha(raw)}


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()


def pretty(value):
    return json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True).encode() + b'\n'


def read_json(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'Duplicate JSON key: ' + key)
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('Nonfinite JSON value: ' + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)


def safe_name(name):
    require(isinstance(name, str) and name and '\\' not in name, 'Unsafe evidence path')
    path = PurePosixPath(name)
    require(not path.is_absolute() and '..' not in path.parts and str(path) == name,
            'Unsafe or noncanonical evidence path: ' + name)
    return name


def safe_path(root, name):
    path = root / safe_name(name)
    require(not path.is_symlink() and path.resolve().is_relative_to(root.resolve()),
            'Evidence symlink/path escape: ' + name)
    return path


def write_new(root, name, body):
    path = safe_path(root, name)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(body)


def configure_epoch(helper_commit, run_id):
    """Use explicit reviewed producer pins; never infer packing authority from a ZIP."""
    global HELPER, RUN
    require(isinstance(helper_commit, str) and re.fullmatch(r'[0-9a-f]{40}', helper_commit) is not None,
            'Supply the full independently reviewed immutable helper commit')
    require(type(run_id) is int and run_id > 0, 'Supply the exact independently reviewed run ID')
    HELPER, RUN = helper_commit, run_id


def check_provider(provider, accepted, archive_digest, archive_bytes):
    require(accepted['schema'] == 'independent-native-continuity-evidence-review/v6'
            and accepted['status'] == 'packet-pass-provider-success-authenticated',
            'Prior successful frozen full-ZIP acceptance is required')
    require(accepted['proof_source_commit'] == PROOF and accepted['zip_sha256'] == archive_digest
            and accepted['reviewer_script_sha256'] == VERIFIER and accepted['run_id'] == RUN,
            'Accepted source/archive/verifier/run differs')
    require(accepted['owned_targets'] == 7 and accepted['owned_strict_artifact_parts'] == 42
            and accepted['audit']['origins'] == 6 and accepted['audit']['required_public'] == 24
            and accepted['audit']['required_kinds'] == {'theorem': 20, 'definition': 4}, 'Wrong accepted inventory')
    require(provider['authentication'] == 'independently-read-through-github-connector',
            'Provider observation must have been collected independently')
    run, job, artifact = provider['run'], provider['job'], provider['artifact']
    require(run['id'] == RUN and run['run_attempt'] == ATTEMPT and run['head_sha'] == HELPER
            and run['event'] == 'pull_request'
            and run['path'] == '.github/workflows/trine-compact-escape-validation.yml',
            'Provider run identity differs')
    require(type(run['workflow_id']) is int and run['workflow_id'] > 0, 'Invalid workflow identity')
    require(job['id'] == accepted['job_id'] and job['run_id'] == RUN, 'Provider job identity differs')
    require(run['status'] == job['status'] == 'completed'
            and run['conclusion'] == job['conclusion'] == 'success'
            and all(step['conclusion'] == 'success' for step in job['steps']),
            'Successful provider run, job and steps are required')
    require(artifact['name'] == f'trine-native-continuity-v6-evidence-{RUN}-{ATTEMPT}'
            and artifact['expired'] is False
            and artifact['workflow_run']['id'] == RUN
            and artifact['workflow_run']['head_sha'] == HELPER, 'Provider artifact identity differs')
    require(artifact['digest'] == 'sha256:' + archive_digest
            and artifact['size_in_bytes'] == archive_bytes, 'Provider ZIP digest/size differs')
    require(re.fullmatch(r'[0-9a-f]{40}', provider['merge_commit_sha']) is not None,
            'Missing synthetic workflow-merge identity')


def check_independent(attestation, report_raw, accepted_raw, archive_digest):
    require(attestation['schema'] == 'native-trine-regional-continuity-independent-acceptance/v6'
            and attestation['status'] == 'pass' and attestation['independent'] is True
            and isinstance(attestation['reviewer'], str) and attestation['reviewer'].strip(),
            'Separate independent final-artifact acceptance is required')
    for key, value in (
            ('proof_source_commit', PROOF), ('verifier_sha256', VERIFIER),
            ('artifact_review_sha256', sha(accepted_raw)), ('archive_sha256', archive_digest),
            ('run_id', RUN), ('report_sha256', sha(report_raw))):
        require(attestation[key] == value, 'Independent acceptance binding differs: ' + key)


def audit_rows(log_raw, accepted):
    rows, origins = [], []
    for line in log_raw.decode().splitlines():
        for marker, destination in (('NATIVE_TRINE_CONTINUITY_AXIOMS ', rows),
                                    ('NATIVE_TRINE_CONTINUITY_ORIGIN ', origins)):
            if marker in line:
                destination.append(read_json(line.split(marker, 1)[1]))
    owners = {PREFIX + owner for owner in PUBLIC}
    required = {head: (PREFIX + owner, kind)
                for owner, heads in PUBLIC.items() for head, kind in heads}
    require(len(required) == 24 and len(origins) == len(owners) == 6
            and {row['module'] for row in origins} == owners, 'Wrong actual-origin/public inventory')
    require(len(rows) == len({row['name'] for row in rows}), 'Duplicate audited declaration')
    by_origin, seen = defaultdict(list), set()
    for row in rows:
        require(row['module'] in owners and type(row['private']) is bool
                and type(row['required_public']) is bool, 'Invalid audit owner/row types')
        require(set(row['axioms']) <= STANDARDS, 'Nonstandard recursive axiom')
        expected = required.get(row['name'])
        require(row['required_public'] == (expected is not None), 'Required public-head marker differs')
        if expected:
            require((row['module'], row['kind']) == expected and row['required_kind'] == expected[1]
                    and row['private'] is False, 'Required public owner/kind/export differs')
            seen.add(row['name'])
        else:
            require(row['required_kind'] is None, 'Unexpected required declaration kind')
        by_origin[row['module']].append(row)
    require(seen == set(required), 'Required public declaration missing')
    for summary in origins:
        group = by_origin[summary['module']]
        require(group and summary['declarations'] == len(group)
                and summary['private'] == sum(row['private'] for row in group)
                and summary['required_public'] == sum(row['required_public'] for row in group),
                'Actual-origin summary differs')
        for key, kind in (('required_theorems', 'theorem'), ('required_definitions', 'definition'),
                          ('required_inductives', 'inductive')):
            require(summary[key] == sum(row['required_public'] and row['kind'] == kind for row in group),
                    'Actual-origin kind summary differs')
        require(set(summary['distinct_axioms']) == {axiom for row in group for axiom in row['axioms']},
                'Actual-origin axiom summary differs')
    observed = accepted['audit']
    require(observed['declarations'] == len(rows)
            and observed['private_declarations'] == sum(row['private'] for row in rows)
            and observed['origin_summaries'] == origins
            and set(observed['axioms']) == {axiom for row in rows for axiom in row['axioms']},
            'Accepted actual audit differs from retained original log')
    return rows, origins


class ChunkWriter:
    """Stream gzip bytes directly to bounded parts; never make a giant output file."""
    def __init__(self, directory):
        self.directory = directory
        self.pending = bytearray()
        self.parts = []
        self.total = 0
        self.digest = hashlib.sha256()

    def write(self, body):
        self.digest.update(body)
        self.total += len(body)
        self.pending.extend(body)
        while len(self.pending) >= PART_BYTES:
            self.store(bytes(self.pending[:PART_BYTES]))
            del self.pending[:PART_BYTES]
        return len(body)

    def store(self, body):
        name = f'{PART_DIRECTORY}/part-{len(self.parts):04d}'
        write_new(self.directory, name, body)
        self.parts.append({'path': name, **identity(body)})

    def finish(self, archive_digest):
        if self.pending:
            self.store(bytes(self.pending))
            self.pending.clear()
        require(self.parts, 'Empty metadata transport')
        manifest = {
            'schema': PART_SCHEMA, 'proof_source_commit': PROOF, 'source_zip_sha256': archive_digest,
            'reassembled_name': 'original-metadata.jsonl.gz', 'part_bytes': PART_BYTES,
            'parts': self.parts, 'combined': {'bytes': self.total, 'sha256': self.digest.hexdigest()},
        }
        write_new(self.directory, PART_MANIFEST, pretty(manifest))
        return manifest


@contextmanager
def metadata_stream(directory, index):
    transport = read_json((directory / PART_MANIFEST).read_bytes())
    require(transport['schema'] == PART_SCHEMA and transport['proof_source_commit'] == PROOF
            and transport['source_zip_sha256'] == index['source_zip_sha256']
            and transport['reassembled_name'] == 'original-metadata.jsonl.gz'
            and transport['part_bytes'] == PART_BYTES, 'Metadata transport identity differs')
    require(transport['parts'] and len(transport['parts']) == index['metadata_transport_parts'],
            'Metadata part count differs')
    digest, total = hashlib.sha256(), 0
    with tempfile.TemporaryFile() as joined:
        for i, part in enumerate(transport['parts']):
            name = f'{PART_DIRECTORY}/part-{i:04d}'
            require(part['path'] == name and type(part['bytes']) is int
                    and 0 < part['bytes'] <= PART_BYTES
                    and (i == len(transport['parts']) - 1 or part['bytes'] == PART_BYTES),
                    'Metadata part order/size differs')
            body = safe_path(directory, name).read_bytes()
            require(part == {'path': name, **identity(body)}, 'Metadata part bytes differ')
            joined.write(body)
            digest.update(body)
            total += len(body)
        require(transport['combined'] == index['metadata_pack'] ==
                {'bytes': total, 'sha256': digest.hexdigest()}, 'Combined metadata gzip differs')
        joined.seek(0)
        with gzip.GzipFile(fileobj=joined, mode='rb') as stream:
            yield stream


def check_manifest(manifest, original_names):
    require(manifest['schema'] == 'trine-native-continuity-evidence/v6'
            and manifest['source_commit'] == PROOF and manifest['compiler_sha256'] == COMPILER
            and manifest['run_id'] == str(RUN) and manifest['run_attempt'] == str(ATTEMPT)
            and manifest['candidate_complete'] is True, 'Original manifest identity differs')
    require(set(manifest['files']) == set(original_names) - {'manifest.json'}, 'Original ZIP inventory differs')
    require({name for name in original_names if name.startswith('target-artifacts/')} == OMITTED
            and len(OMITTED) == 42, 'Compiled-output omission scope differs')
    for name in original_names:
        safe_name(name)
        if name != 'manifest.json':
            item = manifest['files'][name]
            require(set(item) == {'bytes', 'sha256'} and type(item['bytes']) is int
                    and item['bytes'] >= 0 and re.fullmatch(r'[0-9a-f]{64}', item['sha256']) is not None,
                    'Invalid original member identity')
        if name not in OMITTED:
            require(PurePosixPath(name).suffix in {'.json', '.log', '.toml'},
                    'Unexpected nonmetadata ZIP member; do not silently omit it: ' + name)


def check_owned(contents, manifest, provider, accepted):
    candidate = read_json(contents[CANDIDATE])
    require(candidate['schema'] == 'trine-native-continuity-hosted-candidate/v6'
            and candidate['status'] == 'strict-checks-complete-independent-review-required'
            and candidate['proof_source_commit'] == PROOF and candidate['compiler_sha256'] == COMPILER
            and candidate['run_id'] == str(RUN) and candidate['run_attempt'] == str(ATTEMPT),
            'Owned candidate identity differs')
    require(set(candidate['targets']) == set(TARGETS) and len(candidate['targets']) == 7
            and set(candidate['target_receipts']) == set(TARGETS)
            and candidate['owned_source_sha256'] == SOURCE_HASHES, 'Owned candidate inventory differs')
    require(candidate['workflow_commit'] == candidate['workflow_sha'] == provider['merge_commit_sha'],
            'Owned workflow-merge identity differs')
    begin, end = candidate['started_unix'], candidate['finished_unix']
    require(begin < end, 'Invalid owned candidate times')
    output_members = set()
    for module in TARGETS:
        name = 'receipts/' + module + '.json'
        receipt = read_json(contents[name])
        log_raw = contents['logs/' + module + '.log']
        require(candidate['target_receipts'][module] == sha(contents[name]), 'Owned receipt candidate binding differs')
        require(receipt['module'] == module and receipt['exit_code'] == 0
                and receipt['stable'] is True and receipt['all_six_artifacts'] is True
                and receipt['warningAsError'] is True and 'memoryRetry' not in receipt,
                'Owned receipt is not the successful direct strict invocation')
        source = LOGICAL + '/' + module.replace('.', '/') + '.lean'
        output = LOGICAL + '/.lake/build/lib/lean/' + module.replace('.', '/') + '.olean'
        require(receipt['command'] == [LEAN, '-j1', '-M10000', '-DwarningAsError=true',
                                      '-o', output, '-i', output[:-6] + '.ilean', source]
                and receipt['cwd'] == LOGICAL
                and receipt['compilerDistribution']['lean_binary_sha256'] == COMPILER,
                'Owned exact compiler recipe differs')
        require(receipt['source_and_imports_before'] == receipt['source_and_imports_after']
                and receipt['source_and_imports_after'][source] == SOURCE_HASHES[module.replace('.', '/') + '.lean']
                and receipt['log_sha256'] == sha(log_raw), 'Owned source/log stability differs')
        replay, ci = receipt['sourceReplay'], receipt['ciExecution']
        require(replay['kind'] == 'fresh-compiler' and replay['strictInvocation'] is True
                and replay['before'] == replay['after'], 'Owned fresh strict replay differs')
        require(ci['GITHUB_RUN_ID'] == str(RUN) and ci['GITHUB_RUN_ATTEMPT'] == str(ATTEMPT)
                and ci['GITHUB_SHA'] == ci['CONSERVATION_CI_WORKFLOW_SHA'] == provider['merge_commit_sha']
                and begin <= ci['started_unix_time'] <= ci['finished_unix_time'] <= end
                and begin <= replay['started_unix_time'] <= replay['finished_unix_time'] <= end,
                'Owned invocation producer/freshness differs')
        expected_paths = {output[:-6] + suffix for suffix in SUFFIXES}
        require(set(receipt['artifacts']) == expected_paths, 'Owned six-part digest inventory differs')
        for path, digest in receipt['artifacts'].items():
            member = 'target-artifacts/' + path.removeprefix(LOGICAL + '/.lake/build/lib/lean/')
            require(member in OMITTED and manifest['files'][member]['sha256'] == digest,
                    'Owned output digest differs from original manifest')
            output_members.add(member)
    require(output_members == OMITTED, 'Owned output digest coverage differs')
    return audit_rows(contents[AUDIT_LOG], accepted)


def check_retained_basis(contents, accepted):
    nodes = read_json(contents['current-closure.json'])
    before = read_json(contents['ci-bootstrap/source-config-before.json'])
    require(before == read_json(contents['ci-bootstrap/source-config-after.json']),
            'Retained source/configuration inventory is unstable')
    require(len(nodes) == accepted['source_closure_modules'], 'Retained source closure count differs')
    project = {module for module, node in nodes.items() if node['root'] == LOGICAL}
    require(len(project) == accepted['project_receipts'], 'Retained project receipt count differs')
    require(all('receipts/' + module + '.json' in contents and 'logs/' + module + '.log' in contents
                for module in project), 'Project closure receipt/log missing from retained metadata')
    external = read_json(contents['ci-bootstrap/external-artifacts.json'])
    require(set(external) == set(nodes) - project
            and len(external) == accepted['external_inherited_cache_modules'], 'Retained external basis differs')
    for relative, digest in SOURCE_HASHES.items():
        require(before[LOGICAL + '/' + relative] == digest, 'Retained owned source pin differs')


def readme(provider, accepted):
    artifact = provider['artifact']
    return f'''# Durable native-continuity compiler evidence

This packet records the previously accepted provider archive for immutable proof
`{PROOF}`, workflow helper `{HELPER}`, and
[run {RUN}](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/{RUN}).
The frozen full-archive verifier was `{VERIFIER}`. Its authenticated result and
the separate independent final-artifact acceptance are retained in `review/`.
The packager does not grant new compiler acceptance or execute Lean.

## Retained original bytes

Every original ZIP entry except the 42 owned compiled output parts is preserved.
This includes all project receipts, logs and failed-attempt histories, source and
configuration snapshots, the exact import graph, source-replay policy/results,
external source/output inventories, bootstrap provenance, and original manifest.
The original metadata bytes are base64 encoded in streaming JSON Lines and gzip
compressed into ordered files of at most 1 MiB in `{PART_DIRECTORY}/`.
`{PART_MANIFEST}` binds each part and their exact concatenation. `index.json`
binds every durable file, the original ZIP digest, manifest, and prior reviews.
No receipt or log is reserialized inside this original-byte archive.

The seven owned receipts/logs are also stored plainly under `owned/`. The actual
six-origin audit, including private and generated declarations, is copied to
`audit/`: {accepted['audit']['declarations']} declarations and 24 required public
heads: 20 theorems and four definitions. The original audit log remains in the retained byte archive.
`compiled-output-digests.json` preserves the exact sizes and SHA-256 digests of
all 42 omitted compiled output parts and binds them to the accepted ZIP.

## What survives artifact expiration

Git stores this metadata packet and the output digests; it does not store the
compiled `.olean`, private/server, `.ir`, `.ilean`, or signature output parts.
The original binary outputs were checked in the full-ZIP review and remain in
the GitHub artifact, which the workflow requests for 14 days. Provider artifact
ID: `{artifact['id']}`. Recorded provider expiration: `{artifact.get('expires_at', 'not supplied')}`.
The packager creates no permanent binary backup. After the hosted artifact and
any separately retained exact download are unavailable, this packet cannot
reconstruct the original ZIP or rehash the omitted output bytes.

A later metadata check verifies the retained original bytes, full metadata
coverage, owned receipts/logs, audit rows, output-digest links, and the recorded
provider/independent acceptance. It does not reauthenticate GitHub live, replay
Lean, or convert inherited project and external caches into fresh proof checks.
The original hosted ZIP contained the 42 owned output parts; it did not contain
the complete inherited project/external binary cache either.

Run the retained-metadata check from this directory:

```sh
python3 review/pack_continuity_evidence.py --verify . \\
  --helper-commit {HELPER} --run-id {RUN}
```

While the exact original ZIP is available, repeat the stronger original check:

```sh
python3 review/verify_candidate.py /path/to/evidence.zip \\
  --repo /path/to/unit-vector-flows-lean \\
  --provider review/provider-metadata.json \\
  --proof {PROOF} \\
  --helper-commit {HELPER} \\
  --run-id {RUN} --job-id {provider['job']['id']} --workflow-id {provider['run']['workflow_id']} \\
  --output /path/to/new-full-archive-review.json
```

That check also needs the immutable proof, baseline, and helper Git objects.
Fresh compilation can be attempted from their pinned source/configuration,
official compiler identity and package revisions, using the exact retained
commands and published workflow. It requires obtaining or rebuilding the
dependencies and does not promise byte-identical future output artifacts.

Four original geometric implementations establish full-square physical
continuity, including the consumer for smaller actual coordinate neighborhoods.
The two coherent-family bridges then use C.continuous_carried and the literal
C.regionalZero / C.toRegionalFamily projections, preserving the original
packets, offsets, corrections, branch geometry, source gauges and neck.
They prove the exact continuity and compact-escape application statements for
the same supplied C. Escape preserves the supplied nonstationarity threshold
and witnesses, increasing only the eventual neck. A companion derives a common
nonstationarity threshold without changing that neighboring action's status.

The separate statement review, `{STATEMENT_REVIEW_SHA256}`, is retained as
`review/coherent-bridges-and-producer-upstream-discharged.md`. It binds the same-C
consumer proof and the separately published upstream inverse/coherent-family
construction. This durable package records source-proof and artifact scope;
it does not choose blueprint statuses. The guarded integrator checks an explicit
latest-main pin, preserves every contract and direct prerequisite, and records
the actual two application status decisions only in its integration receipt.
A remaining reviewed recovery/nonstationarity input gives its exact Conditional
clause; all direct inputs Proved gives Proved without conditionalOn. No adjacent
action is changed. The intrinsic consumer implications acquire no new analytic
premise, and this artifact does not claim fresh compilation of the separate
upstream inverse. No injectivity, fullness or collar conclusion follows.
The first generic compact-escape proof and its acceptance remain unchanged.
'''.encode()


def verify(directory, quiet=False, expected_helper=None, expected_run=None):
    directory = directory.resolve()
    index = read_json((directory / 'index.json').read_bytes())
    require((expected_helper is None) == (expected_run is None), 'Supply both optional producer pins or neither')
    configure_epoch(index['helper_commit'] if expected_helper is None else expected_helper,
                    index['run_id'] if expected_run is None else expected_run)
    require(index['schema'] == SCHEMA and index['proof_source_commit'] == PROOF
            and index['helper_commit'] == HELPER and index['run_id'] == RUN
            and index['status'] == 'prior-provider-authenticated-full-archive-review-recorded',
            'Durable packet identity differs')
    paths = set()
    for path in directory.rglob('*'):
        require(not path.is_symlink(), 'Durable packet contains a symlink')
        if path.is_file():
            paths.add(str(path.relative_to(directory)))
    require(paths == set(index['files']) | {'index.json'}, 'Durable file inventory differs')
    for name, recorded in index['files'].items():
        path = safe_path(directory, name)
        require(recorded == {'bytes': path.stat().st_size, 'sha256': sha_file(path)},
                'Durable file bytes differ: ' + name)
    require(index['metadata_transport_manifest'] == PART_MANIFEST, 'Metadata transport path differs')
    part_records = read_json((directory / PART_MANIFEST).read_bytes())['parts']
    require(set(index['files']) == FIXED_FILES | {part['path'] for part in part_records},
            'Unexpected durable file or missing required file; compiled outputs must be omitted')
    require(sha_file(directory / PLAIN_VERIFIER) == VERIFIER,
            'The retained original full-ZIP verifier differs')
    require(sha_file(directory / PLAIN_STATEMENT) == STATEMENT_REVIEW_SHA256
            and index['statement_review_sha256'] == STATEMENT_REVIEW_SHA256,
            'The separate same-C statement review differs')
    accepted_raw = (directory / PLAIN_REVIEW).read_bytes()
    accepted = read_json(accepted_raw)
    provider = read_json((directory / PLAIN_PROVIDER).read_bytes())
    check_provider(provider, accepted, index['source_zip_sha256'], index['source_zip_bytes'])
    require(index['job_id'] == provider['job']['id']
            and index['workflow_id'] == provider['run']['workflow_id']
            and index['frozen_full_zip_verifier_sha256'] == VERIFIER, 'Indexed producer/verifier differs')
    require(index['binary_retention'] == {
        'in_git': False, 'provider_requested_days': 14,
        'provider_artifact_id': provider['artifact']['id'],
        'provider_recorded_expires_at': provider['artifact'].get('expires_at'),
        'reconstruct_original_zip_from_metadata': False,
        'rehash_omitted_binaries_from_metadata': False}, 'Binary-retention boundary differs')
    attestation = read_json((directory / PLAIN_INDEPENDENT).read_bytes())
    check_independent(attestation, (directory / PLAIN_REPORT).read_bytes(),
                      accepted_raw, index['source_zip_sha256'])
    manifest_raw = (directory / 'original-manifest.json').read_bytes()
    manifest = read_json(manifest_raw)
    check_manifest(manifest, set(manifest['files']) | {'manifest.json'})
    require(len(manifest['files']) + 1 == accepted['zip_entries'], 'Recorded accepted ZIP coverage differs')
    require(sha(manifest_raw) == index['original_manifest_sha256'], 'Original manifest identity differs')
    require(index['omitted_original_entries'] == sorted(OMITTED), 'Omitted binary scope differs')
    contents, metadata_bytes = {}, 0
    with metadata_stream(directory, index) as stream:
        header_raw = stream.readline(MAX_JSON_LINE_BYTES + 1)
        require(len(header_raw) <= MAX_JSON_LINE_BYTES and header_raw.endswith(b'\n'), 'Invalid metadata header')
        header = read_json(header_raw)
        require(header == {
            'schema': PACK_SCHEMA, 'proof_source_commit': PROOF,
            'source_zip_sha256': index['source_zip_sha256'],
            'original_manifest_sha256': sha(manifest_raw)}, 'Metadata header bindings differ')
        while True:
            line = stream.readline(MAX_JSON_LINE_BYTES + 1)
            if not line:
                break
            require(len(line) <= MAX_JSON_LINE_BYTES and line.endswith(b'\n'), 'Oversized/truncated metadata row')
            row = read_json(line)
            name = safe_name(row['path'])
            require(name not in contents and name not in OMITTED, 'Duplicate or omitted-binary metadata row')
            require(type(row['bytes']) is int and 0 <= row['bytes'] <= MAX_ENTRY_BYTES,
                    'Oversized metadata entry')
            body = base64.b64decode(row['base64'], validate=True)
            require(row == {'path': name, **identity(body), 'base64': row['base64']}, 'Encoded original bytes differ')
            metadata_bytes += len(body)
            require(metadata_bytes <= MAX_METADATA_BYTES, 'Oversized total metadata')
            contents[name] = body
    require(set(contents) == (set(manifest['files']) - OMITTED) | {'manifest.json'},
            'Retained original metadata coverage differs')
    require(contents['manifest.json'] == manifest_raw
            and len(contents) == index['retained_original_entries']
            and metadata_bytes == index['retained_original_bytes'], 'Retained original totals differ')
    for name, body in contents.items():
        if name != 'manifest.json':
            require(identity(body) == manifest['files'][name], 'Original member digest differs: ' + name)
    outputs = read_json((directory / 'compiled-output-digests.json').read_bytes())
    require(outputs['source_zip_sha256'] == index['source_zip_sha256']
            and outputs['proof_source_commit'] == PROOF
            and outputs['artifacts'] == {name: manifest['files'][name] for name in sorted(OMITTED)}
            and index['omitted_binary_bytes'] == sum(manifest['files'][name]['bytes'] for name in OMITTED),
            'Omitted output-digest bindings differ')
    rows, origins = check_owned(contents, manifest, provider, accepted)
    check_retained_basis(contents, accepted)
    for module in TARGETS:
        for prefix, suffix in (('receipts/', '.json'), ('logs/', '.log')):
            name = prefix + module + suffix
            require((directory / 'owned' / name).read_bytes() == contents[name], 'Plain owned bytes differ')
    require((directory / 'audit/declarations.jsonl').read_bytes() ==
            b''.join(canonical(row) + b'\n' for row in rows)
            and read_json((directory / 'audit/origins.json').read_bytes()) == origins,
            'Plain derived audit differs from original log')
    require(index['accepted_review_sha256'] == sha(accepted_raw)
            and index['independent_acceptance_sha256'] == sha_file(directory / PLAIN_INDEPENDENT)
            and index['provider_metadata_sha256'] == sha_file(directory / PLAIN_PROVIDER),
            'Acceptance/provider index bindings differ')
    result = {
        'status': 'PASS retained metadata and prior acceptance record; no omitted-binary recheck or Lean rerun',
        'proof_source_commit': PROOF, 'source_zip_sha256': index['source_zip_sha256'],
        'original_metadata_entries': len(contents), 'original_metadata_bytes': metadata_bytes,
        'owned_receipts': 7, 'owned_logs': 7, 'actual_origins': 6,
        'audit_declarations': len(rows), 'required_public_heads': 24,
        'omitted_compiled_parts': 42, 'compressed_metadata': index['metadata_pack'],
        'metadata_transport_parts': index['metadata_transport_parts'],
    }
    if not quiet:
        print(json.dumps(result, indent=2, sort_keys=True))
    return result


def pack(args):
    configure_epoch(args.helper_commit, args.run_id)
    output = args.output.absolute()
    require(not output.exists() and not output.is_symlink(), 'Refusing to overwrite any existing output directory')
    accepted_raw = args.accepted.read_bytes()
    accepted = read_json(accepted_raw)
    provider_raw = args.provider.read_bytes()
    provider = read_json(provider_raw)
    archive_digest = sha_file(args.archive)
    archive_bytes = args.archive.stat().st_size
    check_provider(provider, accepted, archive_digest, archive_bytes)
    verifier_raw = args.verifier.read_bytes()
    require(sha(verifier_raw) == VERIFIER, 'Frozen full-ZIP verifier bytes differ')
    statement_raw = args.statement_review.read_bytes()
    require(sha(statement_raw) == STATEMENT_REVIEW_SHA256, 'The independently reviewed same-C statement report differs')
    independent_raw = args.independent_review.read_bytes()
    independent = read_json(independent_raw)
    report_path = Path(independent['report_path'])
    if not report_path.is_absolute():
        report_path = args.independent_review.parent / report_path
    report_raw = report_path.read_bytes()
    check_independent(independent, report_raw, accepted_raw, archive_digest)
    # A new sibling staging directory prevents any overwrite of existing reviews.
    output.parent.mkdir(parents=True, exist_ok=True)
    staging = Path(tempfile.mkdtemp(prefix='.continuity-evidence-staging-', dir=output.parent))
    try:
        with zipfile.ZipFile(args.archive) as archive:
            infos = archive.infolist()
            names = [entry.filename for entry in infos if not entry.is_dir()]
            require(len(names) == len(set(names)), 'Duplicate ZIP member')
            for entry in infos:
                safe_name(entry.filename.rstrip('/') if entry.is_dir() else entry.filename)
                require(not stat.S_ISLNK(entry.external_attr >> 16), 'ZIP symlink member')
            manifest_raw = archive.read('manifest.json')
            manifest = read_json(manifest_raw)
            check_manifest(manifest, names)
            require(len(names) == accepted['zip_entries'], 'Accepted ZIP member count differs')
            for name in OMITTED:
                with archive.open(name) as stream:
                    digest = hashlib.file_digest(stream, 'sha256').hexdigest()
                require(manifest['files'][name] == {'bytes': archive.getinfo(name).file_size, 'sha256': digest},
                        'Original compiled output bytes differ before omission')
            retained = sorted(set(names) - OMITTED)
            require(sum(archive.getinfo(name).file_size for name in retained) <= MAX_METADATA_BYTES,
                    'Original metadata exceeds packager bound')
            chunked = ChunkWriter(staging)
            total = 0
            with gzip.GzipFile(filename='', fileobj=chunked, mode='wb', compresslevel=9, mtime=0) as compressed:
                compressed.write(canonical({
                    'schema': PACK_SCHEMA, 'proof_source_commit': PROOF,
                    'source_zip_sha256': archive_digest, 'original_manifest_sha256': sha(manifest_raw)}) + b'\n')
                for name in retained:
                    require(archive.getinfo(name).file_size <= MAX_ENTRY_BYTES, 'Oversized original metadata member')
                    body = archive.read(name)
                    total += len(body)
                    if name != 'manifest.json':
                        require(identity(body) == manifest['files'][name], 'Original metadata bytes differ: ' + name)
                    compressed.write(canonical({'path': name, **identity(body),
                                                'base64': base64.b64encode(body).decode('ascii')}) + b'\n')
            transport = chunked.finish(archive_digest)
            for module in TARGETS:
                for prefix, suffix in (('receipts/', '.json'), ('logs/', '.log')):
                    name = prefix + module + suffix
                    write_new(staging, 'owned/' + name, archive.read(name))
            rows, origins = audit_rows(archive.read(AUDIT_LOG), accepted)
            write_new(staging, 'audit/declarations.jsonl', b''.join(canonical(row) + b'\n' for row in rows))
            write_new(staging, 'audit/origins.json', pretty(origins))
            write_new(staging, 'original-manifest.json', manifest_raw)
            write_new(staging, 'compiled-output-digests.json', pretty({
                'source_zip_sha256': archive_digest, 'proof_source_commit': PROOF,
                'artifacts': {name: manifest['files'][name] for name in sorted(OMITTED)},
                'scope': 'Exact sizes and SHA-256 hashes of the 42 owned output parts checked in the accepted original ZIP. The compiled bytes are omitted from this durable metadata packet.'}))
        for name, body in (
                (PLAIN_REVIEW, accepted_raw), (PLAIN_PROVIDER, provider_raw),
                (PLAIN_INDEPENDENT, independent_raw), (PLAIN_REPORT, report_raw),
                (PLAIN_VERIFIER, verifier_raw), (PLAIN_PACKAGER, Path(__file__).read_bytes()),
                (PLAIN_STATEMENT, statement_raw),
                ('README.md', readme(provider, accepted))):
            write_new(staging, name, body)
        files = {str(path.relative_to(staging)): {'bytes': path.stat().st_size, 'sha256': sha_file(path)}
                 for path in sorted(staging.rglob('*')) if path.is_file()}
        index = {
            'schema': SCHEMA, 'status': 'prior-provider-authenticated-full-archive-review-recorded',
            'proof_source_commit': PROOF, 'helper_commit': HELPER, 'run_id': RUN,
            'job_id': provider['job']['id'], 'workflow_id': provider['run']['workflow_id'],
            'source_zip_sha256': archive_digest, 'source_zip_bytes': archive_bytes,
            'original_manifest_sha256': sha(manifest_raw),
            'accepted_review_sha256': sha(accepted_raw), 'provider_metadata_sha256': sha(provider_raw),
            'independent_acceptance_sha256': sha(independent_raw),
            'frozen_full_zip_verifier_sha256': VERIFIER,
            'statement_review_sha256': STATEMENT_REVIEW_SHA256,
            'retained_original_entries': len(retained), 'retained_original_bytes': total,
            'metadata_transport_manifest': PART_MANIFEST, 'metadata_transport_parts': len(transport['parts']),
            'metadata_pack': transport['combined'],
            'omitted_original_entries': sorted(OMITTED),
            'omitted_binary_bytes': sum(manifest['files'][name]['bytes'] for name in OMITTED),
            'binary_retention': {
                'in_git': False, 'provider_requested_days': 14,
                'provider_artifact_id': provider['artifact']['id'],
                'provider_recorded_expires_at': provider['artifact'].get('expires_at'),
                'reconstruct_original_zip_from_metadata': False,
                'rehash_omitted_binaries_from_metadata': False},
            'files': files,
            'scope': 'Durable original metadata and a record of prior provider-authenticated full-ZIP acceptance. Retained-metadata verification does not execute Lean, reauthenticate the provider live, or rehash/reconstruct omitted binary outputs.',
        }
        write_new(staging, 'index.json', pretty(index))
        result = verify(staging, quiet=True, expected_helper=HELPER, expected_run=RUN)
        require(not output.exists() and not output.is_symlink(), 'Output appeared while packing; refusing overwrite')
        staging.rename(output)
        print(json.dumps({'output': str(output), 'index_sha256': sha_file(output / 'index.json'),
                          **result}, indent=2, sort_keys=True))
    except BaseException:
        if staging.exists():
            shutil.rmtree(staging)
        raise


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', type=Path, help='Check a durable packet; no original ZIP or binaries are required.')
    parser.add_argument('--helper-commit', help='Exact independently reviewed immutable helper SHA; required when packing.')
    parser.add_argument('--run-id', type=int, help='Exact independently reviewed run ID; required when packing.')
    parser.add_argument('--archive', type=Path)
    parser.add_argument('--accepted', type=Path)
    parser.add_argument('--provider', type=Path)
    parser.add_argument('--independent-review', type=Path)
    parser.add_argument('--verifier', type=Path)
    parser.add_argument('--statement-review', type=Path)
    parser.add_argument('--output', type=Path,
                        help='A new directory, preferably blueprint/evidence/native-trine-regional-continuity/durable.')
    args = parser.parse_args()
    if args.verify:
        require(not any((args.archive, args.accepted, args.provider, args.independent_review,
                         args.verifier, args.statement_review, args.output)), '--verify cannot be combined with packing arguments')
        verify(args.verify, expected_helper=args.helper_commit, expected_run=args.run_id)
    else:
        if not all((args.archive, args.accepted, args.provider, args.independent_review,
                    args.verifier, args.statement_review, args.output, args.helper_commit, args.run_id)):
            parser.error('packing requires --helper-commit, --run-id, --archive, --accepted, --provider, --independent-review, --verifier, --statement-review and --output')
        pack(args)
