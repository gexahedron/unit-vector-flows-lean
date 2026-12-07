#!/usr/bin/env python3
"""Preserve already accepted endpoint-cap evidence, including owned binary outputs.

This is a storage and integrity tool, not a proof-acceptance authority. Packing
requires a successful provider record and an independent acceptance bound to the
exact reviewed helper, proof source, run and original ZIP. No compiler is run.
"""
import argparse
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tempfile
import zipfile

sys.dont_write_bytecode = True
SCHEMA = 'continuation-endpoint-caps-durable-evidence/v1'
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
PART_BYTES = 1024 * 1024
LOGICAL = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
MAX_BYTES = 768 * 1024 * 1024
CANDIDATE = 'endpoint-caps-acceptance-candidate.json'


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def digest_file(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def unique_json(raw):
    def pairs(items):
        output = {}
        for key, value in items:
            require(key not in output, 'Duplicate JSON key: ' + key)
            output[key] = value
        return output
    def invalid(value):
        raise ValueError('Nonfinite JSON value: ' + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)


def pretty(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + '\n').encode()


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()


def identity(raw):
    return {'bytes': len(raw), 'sha256': sha(raw)}



def stream_identity(stream):
    digest = hashlib.sha256()
    count = 0
    for chunk in iter(lambda: stream.read(1024 * 1024), b''):
        count += len(chunk)
        digest.update(chunk)
    return {'bytes': count, 'sha256': digest.hexdigest()}


def zip_identity(z, name):
    with z.open(name) as stream:
        return stream_identity(stream)


def write_entry_record(stream, source, name, expected):
    """Emit exactly canonical({base64, bytes, path, sha256}) without a large line."""
    stream.write(b'{"base64":"')
    digest = hashlib.sha256()
    count = 0
    tail = b''
    for chunk in iter(lambda: source.read(3 * 64 * 1024), b''):
        count += len(chunk)
        digest.update(chunk)
        chunk = tail + chunk
        n = len(chunk) // 3 * 3
        stream.write(base64.b64encode(chunk[:n]))
        tail = chunk[n:]
    if tail:
        stream.write(base64.b64encode(tail))
    observed = {'bytes': count, 'sha256': digest.hexdigest()}
    require(observed == expected, 'Original changed during transport emission: ' + name)
    # Sorted canonical JSON puts base64 before bytes, path, and sha256.
    stream.write(b'",' + canonical(dict(observed, path=name))[1:] + b'\n')


def write_new_stream(root, name, source):
    p = root / safe_name(name)
    require(not p.is_symlink() and p.resolve().is_relative_to(root.resolve()), 'Symlink/path escape')
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open('xb') as target:
        for chunk in iter(lambda: source.read(1024 * 1024), b''):
            target.write(chunk)


def read_entry_record(stream, sink=None):
    """Read our canonical JSONL envelope and hash/decode its base64 incrementally."""
    prefix = b'{"base64":"'
    first = stream.read(len(prefix))
    if not first:
        return None
    require(first == prefix, 'Noncanonical entry prefix')
    digest = hashlib.sha256()
    count = encoded_count = 0
    tail = b''
    while True:
        available = stream.peek(64 * 1024)
        require(available, 'Truncated base64 entry')
        end = available.find(b'"')
        final = end >= 0
        chunk = stream.read(end if final else len(available))
        encoded_count += len(chunk)
        require(encoded_count <= 192 * 1024 * 1024, 'Oversized entry record')
        chunk = tail + chunk
        if final:
            require(stream.read(1) == b'"', 'Missing base64 terminator')
            raw = base64.b64decode(chunk, validate=True)
            require(base64.b64encode(raw) == chunk, 'Noncanonical terminal base64')
            tail = b''
        else:
            # Keep the last quartet until its finality is known. This forbids
            # padding before the end even when a chunk ends exactly at '='.
            n = max(0, (len(chunk) // 4 - 1) * 4)
            require(b'=' not in chunk[:n], 'Early base64 padding')
            raw = base64.b64decode(chunk[:n], validate=True)
            tail = chunk[n:]
        count += len(raw)
        require(count <= MAX_BYTES, 'Reconstructed entry exceeds bound')
        digest.update(raw)
        if sink is not None:
            sink.write(raw)
        if final:
            break
    suffix = stream.readline(64 * 1024 + 1)
    require(suffix.endswith(b'\n') and len(suffix) <= 64 * 1024,
            'Oversized or unterminated entry metadata')
    require(len(prefix) + encoded_count + 1 + len(suffix) <= 192 * 1024 * 1024,
            'Oversized entry record')
    row = unique_json(b'{"base64":""' + suffix)
    require(set(row) == {'base64', 'bytes', 'path', 'sha256'} and row['base64'] == '',
            'Unexpected entry metadata')
    name = safe_name(row['path'])
    observed = {'bytes': count, 'sha256': digest.hexdigest()}
    require(observed == {k: row[k] for k in ('bytes', 'sha256')},
            'Reconstructed original differs: ' + name)
    require(suffix == b',' + canonical(dict(observed, path=name))[1:] + b'\n',
            'Noncanonical entry metadata')
    return name, observed


def safe_name(name):
    require(isinstance(name, str) and name and '\\' not in name, 'Unsafe evidence path')
    p = PurePosixPath(name)
    require(not p.is_absolute() and '..' not in p.parts and str(p) == name, 'Noncanonical path: ' + name)
    return name


def write_new(root, name, data):
    p = root / safe_name(name)
    require(not p.is_symlink() and p.resolve().is_relative_to(root.resolve()), 'Symlink/path escape')
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open('xb') as stream:
        stream.write(data)


def omission(name):
    if name.startswith('ci-bootstrap/logs/'):
        return 'Operational external-cache transport log; original digest retained only.'
    if name in {'ci-console.log', 'diagnostic-console.log'}:
        return 'Operational queue console; per-module compiler logs are retained verbatim.'
    return None


def validate_archive(z, expected):
    infos = z.infolist()
    require(len(infos) < 30000 and sum(x.file_size for x in infos) <= MAX_BYTES, 'Unexpected archive bounds')
    names = [safe_name(x.filename) for x in infos]
    require(len(names) == len(set(names)), 'Duplicate ZIP path')
    for item in infos:
        require(not item.is_dir() and not stat.S_ISLNK(item.external_attr >> 16), 'ZIP directory/link rejected')
    manifest = unique_json(z.read('manifest.json'))
    require(manifest['schema'] == 'endpoint-caps-evidence/v1' and manifest['candidate_complete'] is True,
            'Complete successful evidence manifest is required')
    require(manifest['source_commit'] == expected['proof'] and manifest['run_id'] == str(expected['run'])
            and manifest['run_attempt'] == '1' and manifest['compiler_sha256'] == COMPILER,
            'Manifest identity differs')
    require(set(names) == set(manifest['files']) | {'manifest.json'}, 'Original archive inventory differs')
    for name, row in manifest['files'].items():
        require(zip_identity(z, name) == row, 'Original archive entry differs: ' + name)
    return manifest


def validate_success(z, expected, review, provider, acceptance, report_raw):
    require(acceptance['status'] == 'accepted' and acceptance['independent'] is True,
            'A completed independent acceptance is required')
    for key, value in [('proof_source_commit', expected['proof']), ('helper_commit', expected['helper']),
                       ('run_id', expected['run']), ('archive_sha256', expected['zip_sha256']),
                       ('archive_bytes', expected['zip_bytes']), ('target_count', 18),
                       ('owned_artifact_count', 108), ('report_sha256', sha(report_raw))]:
        require(acceptance[key] == value, 'Independent acceptance binding differs: ' + key)
    for key, value in [('origins', 17), ('required_public', 97), ('required_theorems', 71),
                       ('required_definitions', 21), ('required_inductives', 5)]:
        require(acceptance['axiom_audit'][key] == value, 'Independent audit inventory differs: ' + key)
    require(provider['authentication'] == 'independently-read-through-github-connector',
            'Independent provider observation is required')
    run, job, artifact = provider['run'], provider['job'], provider['artifact']
    require(run['id'] == expected['run'] and run['head_sha'] == expected['helper'] and run['run_attempt'] == 1,
            'Provider run identity differs')
    require(run['status'] == job['status'] == 'completed' and run['conclusion'] == job['conclusion'] == 'success',
            'Completed successful provider run and job are required')
    require(run['event'] == 'pull_request' and run['path'] == '.github/workflows/endpoint-caps-validation.yml',
            'Provider workflow scope differs')
    require(job['run_id'] == expected['run'] and job['id'] == acceptance['job_id'], 'Provider job differs')
    require(artifact['id'] == acceptance['artifact_id'] and artifact['size_in_bytes'] == expected['zip_bytes']
            and artifact['digest'] == 'sha256:' + expected['zip_sha256']
            and artifact['workflow_run']['id'] == expected['run']
            and artifact['workflow_run']['head_sha'] == expected['helper'], 'Provider artifact differs')
    require(review['proof_source_commit'] == expected['proof'] and len(review['files']) == 18,
            'Frozen helper review pin differs')
    for path, row in review['files'].items():
        arc = 'helpers/workflow.yml' if path.startswith('.github/workflows/') else 'helpers/' + Path(path).name
        require(identity(z.read(arc)) == row, 'Actual helper differs from reviewed bytes: ' + path)
    spec = unique_json(z.read('helpers/expected-sources.json'))
    require(spec['source_commit'] == expected['proof'] and spec['target_count'] == 18
            and spec['origin_count'] == 17 and spec['required_public_heads'] == 97,
            'Exact source/inventory specification differs')
    require(len(spec['targets']) == len(set(spec['targets'])) == 18, 'Owned target inventory differs')
    for group in ('files', 'dependency_files', 'configuration_files'):
        for path, digest in spec[group].items():
            require(sha(z.read('proof-source/' + path)) == digest, 'Frozen source differs: ' + path)
    candidate = unique_json(z.read(CANDIDATE))
    require(candidate['status'] == 'strict-checks-complete-independent-review-required'
            and candidate['proof_source_commit'] == expected['proof']
            and candidate['run_id'] == str(expected['run']) and candidate['run_attempt'] == '1'
            and candidate['compiler_sha256'] == COMPILER and candidate['targets'] == spec['targets']
            and candidate['owned_source_sha256'] == spec['files']
            and candidate['dependency_source_sha256'] == spec['dependency_files'],
            'Strict hosted candidate identity differs')
    outputs = {}
    target_rows = []
    for module in spec['targets']:
        path = 'receipts/' + module + '.json'
        raw = z.read(path); receipt = unique_json(raw)
        require(sha(raw) == candidate['target_receipts'][module], 'Owned receipt hash differs')
        require(receipt['module'] == module and receipt['exit_code'] == 0 and receipt['stable'] is True
                and receipt['warningAsError'] is True and receipt['all_six_artifacts'] is True,
                'Owned receipt is not a successful strict stable invocation: ' + module)
        require(receipt['source_and_imports_before'] == receipt['source_and_imports_after'], 'Owned inputs changed')
        require(receipt['compilerDistribution']['lean_binary_sha256'] == COMPILER
                and receipt['ciExecution']['GITHUB_RUN_ID'] == str(expected['run'])
                and receipt['ciExecution']['GITHUB_RUN_ATTEMPT'] == '1'
                and receipt['sourceReplay']['kind'] == 'fresh-compiler'
                and receipt['sourceReplay']['strictInvocation'] is True
                and receipt['sourceReplay']['before'] == receipt['sourceReplay']['after'],
                'Owned fresh compiler/source replay binding differs')
        source = module.replace('.', '/') + '.lean'
        require(receipt['source_and_imports_before'][LOGICAL + '/' + source] == spec['files'][source],
                'Owned receipt/source binding differs')
        require(sha(z.read('logs/' + module + '.log')) == receipt['log_sha256'], 'Owned compiler log differs')
        wanted = {LOGICAL + '/.lake/build/lib/lean/' + module.replace('.', '/') + suffix for suffix in SUFFIXES}
        require(set(receipt['artifacts']) == wanted, 'Owned six-part output inventory differs')
        for absolute, digest in receipt['artifacts'].items():
            arc = 'target-artifacts/' + absolute.split('/.lake/build/lib/lean/', 1)[1]
            raw = z.read(arc)
            require(sha(raw) == digest, 'Owned compiled bytes differ: ' + arc)
            outputs[arc] = identity(raw)
        target_rows.append({'module': module, 'receipt_sha256': sha(z.read(path)),
                            'log_sha256': receipt['log_sha256'], 'seconds': receipt['seconds']})
    require(len(outputs) == 108, 'Exactly 108 actual owned output parts are required')
    audit_spec = spec['audits'][0]
    audit_log = z.read('logs/' + audit_spec['audit_module'] + '.log').decode()
    namespace = {'__name__': 'endpoint_caps_reviewed_audit_adapter'}
    exec(compile(z.read('helpers/audit_evidence.py'), '<reviewed endpoint audit adapter>', 'exec'), namespace)
    observed = namespace['validate_log'](audit_log, audit_spec)
    require(len(observed['origins']) == 17 and observed['required_public'] == 97
            and observed['required_theorems'] == 71 and observed['required_definitions'] == 21
            and observed['required_inductives'] == 5, 'Actual audit inventory differs')
    hosted = unique_json(z.read('audit-summary.json'))
    require(hosted == [dict(observed, audit_module=audit_spec['audit_module'])]
            and candidate['actual_origin_audit'] == hosted
            and candidate['audit_summary_sha256'] == sha(z.read('audit-summary.json')),
            'Strict candidate and actual audit disagree')
    axioms = sorted({a for row in observed['origins'] for a in row['distinct_axioms']})
    require(set(axioms) <= ALLOWED_AXIOMS, 'Unexpected originating recursive axiom')
    return spec, candidate, observed, outputs, target_rows, axioms


def sanitize_provider(provider, original_raw):
    """Publish an allowlisted derivative, never arbitrary provider input bytes."""
    responses = provider['original_response_sha256']
    require(isinstance(responses, dict) and {'run', 'artifacts'} <= set(responses)
            and ('job' in responses or 'jobs' in responses), 'Original provider-response digests required')
    require(all(re.fullmatch(r'[A-Za-z0-9_-]{1,48}', key)
                and isinstance(value, str) and re.fullmatch(r'[0-9a-f]{64}', value)
                for key, value in responses.items()), 'Invalid provider-response digest map')
    run, job, artifact = provider['run'], provider['job'], provider['artifact']
    # These retained values have been checked against immutable identities above.
    return {
        'schema': 'continuation-endpoint-caps-sanitized-provider/v1',
        'derived': True,
        'source_authentication': provider['authentication'],
        'input_provider_record_sha256': sha(original_raw),
        'original_provider_response_sha256': responses,
        'original_provider_response_representation':
            'Exact saved connector-response payload bytes; raw HTTP response bytes are not exposed by the connector.',
        'canonical_input_component_sha256': {
            key: sha(canonical(provider[key])) for key in ('run', 'job', 'artifact')},
        'run': {key: run[key] for key in
                ('id', 'head_sha', 'run_attempt', 'status', 'conclusion', 'event', 'path')},
        'job': {key: job[key] for key in ('id', 'run_id', 'status', 'conclusion')},
        'artifact': {
            'id': artifact['id'], 'size_in_bytes': artifact['size_in_bytes'], 'digest': artifact['digest'],
            'workflow_run': {key: artifact['workflow_run'][key] for key in ('id', 'head_sha')}},
        'scope': 'Allowlisted identity/conclusion derivative of independently authenticated provider observations. '
                 'Original operational logs and transport/download URLs are intentionally absent.'}


class ChunkWriter:
    def __init__(self, root):
        self.root, self.pending, self.parts = root, bytearray(), []
        self.total, self.digest = 0, hashlib.sha256()
    def write(self, data):
        self.digest.update(data); self.total += len(data); self.pending.extend(data)
        while len(self.pending) >= PART_BYTES:
            self.flush_part(bytes(self.pending[:PART_BYTES])); del self.pending[:PART_BYTES]
        return len(data)
    def flush_part(self, data):
        name = f'original-bytes.jsonl.gz.parts/part-{len(self.parts):04d}'
        write_new(self.root, name, data); self.parts.append({'path': name, **identity(data)})
    def finish(self):
        if self.pending:
            self.flush_part(bytes(self.pending)); self.pending.clear()
        return {'part_bytes': PART_BYTES, 'parts': self.parts,
                'combined': {'bytes': self.total, 'sha256': self.digest.hexdigest()}}


def pack(args):
    require(re.fullmatch('[0-9a-f]{40}', args.proof) and re.fullmatch('[0-9a-f]{40}', args.helper), 'Full source/helper pins required')
    require(not args.output.exists(), 'Output directory must be new')
    require(not (args.output.parent / 'continuation-endpoint-caps-build.json').exists(),
            'Accepted build record must not already exist')
    expected = {'proof': args.proof, 'helper': args.helper, 'run': args.run,
                'zip_sha256': digest_file(args.archive), 'zip_bytes': args.archive.stat().st_size}
    review = unique_json(args.helper_review.read_bytes())
    provider_raw = args.provider.read_bytes()
    provider = unique_json(provider_raw)
    acceptance = unique_json(args.acceptance.read_bytes())
    report_raw = args.report.read_bytes()
    with zipfile.ZipFile(args.archive) as z:
        manifest = validate_archive(z, expected)
        spec, candidate, audit, outputs, targets, axioms = validate_success(
            z, expected, review, provider, acceptance, report_raw)
        public_provider = sanitize_provider(provider, provider_raw)
        # Only after all acceptance bindings pass do we create an output directory.
        args.output.mkdir(parents=True)
        retained, omitted = {}, {}
        for name in sorted(z.namelist()):
            why = omission(name)
            if why:
                omitted[name] = {**zip_identity(z, name), 'reason': why}
            else:
                retained[name] = zip_identity(z, name)
        writer = ChunkWriter(args.output)
        with gzip.GzipFile(fileobj=writer, mode='wb', filename='', mtime=0, compresslevel=9) as stream:
            for name, row in retained.items():
                with z.open(name) as source:
                    write_entry_record(stream, source, name, row)
        transport = writer.finish()
        write_new(args.output, 'original-bytes-parts.json', pretty(transport))
        write_new(args.output, 'retained-entry-manifest.json', pretty(retained))
        write_new(args.output, 'omitted-operational-logs.json', pretty(omitted))
        write_new(args.output, 'original-manifest.json', z.read('manifest.json'))
        write_new(args.output, 'owned-output-manifest.json', pretty(outputs))
        for module in spec['targets']:
            for prefix, suffix in [('receipts/', '.json'), ('logs/', '.log')]:
                name = prefix + module + suffix
                write_new(args.output, 'owned/' + name, z.read(name))
        for name in z.namelist():
            if name.startswith('helpers/') or name.startswith('proof-source/'):
                write_new(args.output, name, z.read(name))
        write_new(args.output, 'audit/summary.json', pretty(audit))
        for marker, filename in [('CONTINUATION_ENDPOINT_CAPS_AXIOMS', 'declarations.jsonl'),
                                 ('CONTINUATION_ENDPOINT_CAPS_PUBLIC', 'public-types.jsonl')]:
            lines = z.read('logs/' + spec['audits'][0]['audit_module'] + '.log').decode().splitlines()
            rows = [unique_json(line.split(marker, 1)[1]) for line in lines if marker in line]
            write_new(args.output, 'audit/' + filename, b''.join(canonical(row) + b'\n' for row in rows))
        write_new(args.output, 'review/independent-acceptance.json', args.acceptance.read_bytes())
        write_new(args.output, 'review/independent-report.md', report_raw)
        write_new(args.output, 'review/provider-metadata.json', pretty(public_provider))
        write_new(args.output, 'review/helper-manifest.json', args.helper_review.read_bytes())
        write_new(args.output, 'review/pack_endpoint_evidence.py', Path(__file__).read_bytes())
        readme = f'''# Accepted continuation endpoint-cap evidence

Proof source: `{args.proof}`. Reviewed helper: `{args.helper}`.
Provider run: `{args.run}`. The independent acceptance and provider observation
are retained in `review/`. This packet preserves all 18 fresh strict compiler
receipts, their logs, all 108 owned output byte strings, the complete 17-origin /
97-public-head recursive axiom audit, exact source/helper bytes, and the inherited
project-receipt and external-cache metadata boundary.

The original-byte stream is deterministic base64 JSONL inside a gzip stream split
into bounded parts. To verify and reconstruct it, run:

```sh
python3 review/pack_endpoint_evidence.py --verify . --extract /path/to/new-directory
```

The default verification only streams and rehashes the entries. `--extract` writes
all retained original byte strings into a new directory. All omitted files are
operational transport/queue logs listed with their original digests in
`omitted-operational-logs.json`. Per-module compiler logs are retained verbatim.
No raw provider job logs or signed artifact download URLs are part of this packet.

The external cache is an inherited foundation; this record does not claim a fresh
rebuild of Lean, Mathlib, Tau Ceti or all inherited project dependencies. Successful
endpoint constructions do not themselves establish the remaining relative-class,
Maslov, energy or full Jain conjecture statements.
'''
        write_new(args.output, 'README.md', readme.encode())
        files = {str(p.relative_to(args.output)): identity(p.read_bytes())
                 for p in args.output.rglob('*') if p.is_file()}
        index = {'schema': SCHEMA, **expected, 'source_zip_sha256': expected['zip_sha256'],
                 'source_zip_bytes': expected['zip_bytes'], 'retained_entries': len(retained),
                 'omitted_operational_entries': len(omitted), 'owned_artifact_parts': len(outputs),
                 'transport': transport['combined'], 'files': files,
                 'scope': 'Previously independently accepted proof evidence; preserved original bytes and inherited foundation metadata.'}
        write_new(args.output, 'index.json', pretty(index))
        record = {'schema': 'continuation-endpoint-caps-accepted-build/v1', 'status': 'accepted',
                  'target_count': 18, 'targets': targets, 'proof_source_commit': args.proof,
                  'proof_source_tree': spec['source_tree'], 'helper_commit': args.helper,
                  'source_sha256': spec['files'], 'dependency_source_sha256': spec['dependency_files'],
                  'configuration_files': spec['configuration_files'], 'compiler_sha256': COMPILER,
                  'provider': public_provider, 'independent_review': {'path': 'continuation-endpoint-caps/review/independent-acceptance.json',
                      'sha256': sha(args.acceptance.read_bytes()), 'report_sha256': sha(report_raw)},
                  'axiom_audit': {'origins': 17, 'required_public': 97,
                      'required_theorems': 71, 'required_definitions': 21, 'required_inductives': 5,
                      'declarations': audit['declarations'], 'private': audit['private'], 'exported': audit['exported'],
                      'distinct_axioms': axioms, 'allowed_recursive_axioms': sorted(ALLOWED_AXIOMS),
                      'summary_path': 'continuation-endpoint-caps/audit/summary.json',
                      'summary_sha256': sha(pretty(audit))},
                  'full_evidence': {'path': 'continuation-endpoint-caps/index.json',
                      'sha256': sha(pretty(index)), 'owned_artifact_parts': 108,
                      'original_zip_sha256': expected['zip_sha256'], 'retained_entries': len(retained)},
                  'foundation': {'scope': 'Pinned official external caches and recursively source-validated inherited project receipts.',
                      'source_replay_validation': candidate['source_replay_validation']},
                  'scope': 'Two supporting endpoint-cap/area actions only; downstream relative-class, Maslov, energy and full-conjecture conclusions remain separate.'}
    verify(args.output, None)
    write_new(args.output.parent, 'continuation-endpoint-caps-build.json', pretty(record))
    print(json.dumps({'status': 'packed-and-reverified', 'owned_artifacts': 108,
                      'retained_entries': len(retained), 'parts': len(transport['parts']),
                      'compressed_bytes': transport['combined']['bytes'], 'output': str(args.output)}))


def verify(root, extract):
    index = unique_json((root / 'index.json').read_bytes())
    require(index['schema'] == SCHEMA, 'Unexpected packet schema')
    actual = {str(p.relative_to(root)) for p in root.rglob('*') if p.is_file()}
    require(actual == set(index['files']) | {'index.json'}, 'Packet inventory differs')
    for name, row in index['files'].items():
        p = root / safe_name(name)
        require(not p.is_symlink() and p.resolve().is_relative_to(root.resolve()), 'Packet path escape')
        require(identity(p.read_bytes()) == row, 'Packet bytes differ: ' + name)
    transport = unique_json((root / 'original-bytes-parts.json').read_bytes())
    retained = unique_json((root / 'retained-entry-manifest.json').read_bytes())
    output_parts = unique_json((root / 'owned-output-manifest.json').read_bytes())
    require(len(output_parts) == index['owned_artifact_parts'] == 108, 'Owned output count differs')
    require(len(retained) == index['retained_entries'], 'Retained entry count differs')
    if extract is not None:
        require(not extract.exists(), 'Extraction directory must be new')
        extract.mkdir(parents=True)
    digest, total = hashlib.sha256(), 0
    with tempfile.TemporaryFile(dir=root.parent) as joined:
        for i, part in enumerate(transport['parts']):
            require(part['path'] == f'original-bytes.jsonl.gz.parts/part-{i:04d}', 'Part order differs')
            raw = (root / part['path']).read_bytes()
            require(identity(raw) == {k: part[k] for k in ('bytes', 'sha256')}, 'Transport part differs')
            require(0 < len(raw) <= PART_BYTES and (i == len(transport['parts'])-1 or len(raw) == PART_BYTES),
                    'Part bounds differ')
            joined.write(raw); digest.update(raw); total += len(raw)
        require({'bytes': total, 'sha256': digest.hexdigest()} == transport['combined'] == index['transport'],
                'Concatenated gzip stream differs')
        joined.seek(0); seen = set(); all_bytes = 0; reconstructed = 0
        with gzip.GzipFile(fileobj=joined, mode='rb') as compressed:
            with io.BufferedReader(compressed, buffer_size=64 * 1024) as stream:
                while True:
                    sink = tempfile.TemporaryFile(dir=root.parent) if extract is not None else None
                    try:
                        entry = read_entry_record(stream, sink)
                        if entry is None:
                            break
                        name, observed = entry
                        require(name in retained and name not in seen,
                                'Unknown or duplicate reconstructed entry')
                        require(observed == retained[name], 'Reconstructed original differs: ' + name)
                        all_bytes += observed['bytes']
                        require(all_bytes <= MAX_BYTES, 'Reconstruction exceeds bound')
                        if name in output_parts:
                            require(observed == output_parts[name], 'Reconstructed owned output differs')
                            reconstructed += 1
                        if extract is not None:
                            sink.seek(0)
                            write_new_stream(extract, name, sink)
                        seen.add(name)
                    finally:
                        if sink is not None:
                            sink.close()
        require(seen == set(retained) and reconstructed == 108, 'Incomplete retained byte stream')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', type=Path)
    parser.add_argument('--extract', type=Path)
    for name in ('archive', 'helper-review', 'provider', 'acceptance', 'report', 'output'):
        parser.add_argument('--' + name, type=Path)
    parser.add_argument('--proof'); parser.add_argument('--helper'); parser.add_argument('--run', type=int)
    args = parser.parse_args()
    if args.verify:
        verify(args.verify, args.extract)
        print(json.dumps({'status': 'verified', 'packet': str(args.verify), 'owned_artifacts': 108}))
    else:
        require(all(getattr(args, name) is not None for name in
                    ('archive', 'helper_review', 'provider', 'acceptance', 'report', 'output', 'proof', 'helper', 'run')),
                'All explicit packing inputs are required')
        pack(args)


if __name__ == '__main__':
    main()
