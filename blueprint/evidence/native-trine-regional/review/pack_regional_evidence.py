#!/usr/bin/env python3
"""Preserve an already independently accepted regional-trine evidence packet.

This helper never grants new compiler acceptance. Its durable verifier checks
retained original evidence bytes and records, not omitted compiled binaries.
The original full-ZIP verifier and its authenticated success result are kept.
"""
import argparse
import base64
from collections import Counter
from contextlib import contextmanager
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import shutil
import stat
import sys
import tempfile
import zipfile
sys.dont_write_bytecode = True
import verify_regional_candidate as V

SCHEMA = 'regional-trine-durable-evidence/v1'
PACK_SCHEMA = 'regional-trine-original-metadata-bytes/v1'
PART_SCHEMA = 'regional-trine-metadata-transport-parts/v1'
PART_BYTES = 1024 * 1024
PART_MANIFEST = 'original-metadata-parts.json'
PART_DIRECTORY = 'original-metadata.json.gz.parts'

def sha_file(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def write(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(body)

def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()

def store_metadata_parts(stream, directory):
    """Split finalized gzip bytes without changing their order or encoding."""
    stream.seek(0)
    combined = hashlib.sha256(); total = 0; parts = []
    while body := stream.read(PART_BYTES):
        name = f'{PART_DIRECTORY}/part-{len(parts):04d}'
        write(directory / name, body)
        parts.append({'path': name, 'bytes': len(body), 'sha256': V.sha(body)})
        combined.update(body); total += len(body)
    V.require(parts, 'empty metadata transport')
    manifest = {'schema': PART_SCHEMA, 'reassembled_name': 'original-metadata.json.gz',
                'part_bytes': PART_BYTES, 'parts': parts,
                'combined': {'bytes': total, 'sha256': combined.hexdigest()}}
    write(directory / PART_MANIFEST, json.dumps(manifest, indent=2, sort_keys=True).encode() + b'\n')
    return manifest

@contextmanager
def reassembled_metadata(directory):
    """Authenticate each bounded part and the exact combined gzip in a temp file."""
    manifest = V.read_json((directory / PART_MANIFEST).read_bytes())
    V.require(manifest['schema'] == PART_SCHEMA and
              manifest['reassembled_name'] == 'original-metadata.json.gz' and
              manifest['part_bytes'] == PART_BYTES, 'metadata transport identity')
    parts = manifest['parts']; V.require(parts, 'empty metadata transport')
    combined = hashlib.sha256(); total = 0
    with tempfile.TemporaryFile() as stream:
        for i, part in enumerate(parts):
            name = f'{PART_DIRECTORY}/part-{i:04d}'
            V.require(part['path'] == name, 'metadata transport part order/path')
            V.require(0 < part['bytes'] <= PART_BYTES and
                      (i == len(parts) - 1 or part['bytes'] == PART_BYTES),
                      'metadata transport part bound')
            path = directory / name
            V.require(not path.is_symlink() and path.resolve().is_relative_to(directory.resolve()),
                      'unsafe metadata transport path')
            V.require(path.stat().st_size == part['bytes'], 'metadata transport part byte count')
            body = path.read_bytes()
            V.require(part == {'path': name, 'bytes': len(body), 'sha256': V.sha(body)},
                      'metadata transport part hash')
            stream.write(body); combined.update(body); total += len(body)
        V.require(manifest['combined'] == {'bytes': total, 'sha256': combined.hexdigest()},
                  'metadata transport combined identity')
        stream.seek(0)
        yield stream, manifest

def audit_rows(log):
    rows = []; origins = []
    for line in log.decode().splitlines():
        for marker, destination in [('NATIVE_TRINE_REGIONAL_AXIOMS ', rows), ('NATIVE_TRINE_REGIONAL_ORIGIN ', origins)]:
            if marker in line:
                destination.append(V.read_json(line.split(marker, 1)[1]))
    required = {V.NS + name: (V.PREFIX + origin, kind)
                for origin, heads in V.PUBLIC.items() for name, kind in heads}
    V.require(len(required) == 42 and len(origins) == 11, 'unexpected audit inventory')
    V.require(len(rows) == len({row['name'] for row in rows}), 'duplicate audit declaration')
    seen = set()
    for row in rows:
        V.require(set(row['axioms']) <= V.STANDARDS, 'nonstandard axiom')
        expectation = required.get(row['name'])
        V.require(row['required_public'] == (expectation is not None), 'public inventory marker')
        if expectation:
            V.require((row['module'], row['kind']) == expectation and not row['private'], 'public owner/kind')
            V.require(row['required_kind'] == expectation[1], 'required declaration kind')
            seen.add(row['name'])
    V.require(seen == set(required), 'missing required public declaration')
    return rows, origins

def check_provider(provider, accepted, archive_digest):
    V.require(accepted['status'] == 'packet-pass-provider-success-authenticated', 'independent full-ZIP success is required')
    V.require(accepted['proof_source_commit'] == V.PROOF and accepted['zip_sha256'] == archive_digest, 'acceptance source/archive')
    V.require(provider['authentication'] == 'independently-read-through-github-connector', 'provider authentication')
    run, job, artifact = provider['run'], provider['job'], provider['artifact']
    V.require(run['id'] == int(V.RUN) and run['workflow_id'] == V.WORKFLOW and run['head_sha'] == V.WORKFLOW_HEAD,
              'provider source/run identity')
    V.require(job['id'] == V.JOB and job['run_id'] == int(V.RUN), 'provider job identity')
    V.require(run['status'] == job['status'] == 'completed' and run['conclusion'] == job['conclusion'] == 'success',
              'successful provider run/job required')
    V.require(artifact['digest'] == 'sha256:' + archive_digest and artifact['workflow_run']['id'] == int(V.RUN),
              'provider archive digest')

def pack(args):
    destination = args.output
    V.require(not destination.exists() or not any(destination.iterdir()), 'refuse nonempty output directory')
    accepted_raw = args.accepted.read_bytes(); accepted = V.read_json(accepted_raw)
    provider_raw = args.provider.read_bytes(); provider = V.read_json(provider_raw)
    archive_digest = sha_file(args.archive)
    check_provider(provider, accepted, archive_digest)
    V.require(accepted['reviewer_script_sha256'] == sha_file(Path(V.__file__)), 'full-ZIP verifier changed after acceptance')
    destination.mkdir(parents=True, exist_ok=True)
    targets = sorted(V.PREFIX + name for name in V.HASHES)
    with zipfile.ZipFile(args.archive) as z:
        entries = [info for info in z.infolist() if not info.is_dir()]
        names = [entry.filename for entry in entries]
        V.require(len(names) == len(set(names)), 'duplicate ZIP entry')
        for entry in entries:
            p = PurePosixPath(entry.filename)
            V.require(not p.is_absolute() and '..' not in p.parts and not stat.S_ISLNK(entry.external_attr >> 16), 'unsafe ZIP entry')
        manifest_raw = z.read('manifest.json'); manifest = V.read_json(manifest_raw)
        V.require(manifest['source_commit'] == V.PROOF and manifest['run_id'] == V.RUN and manifest['candidate_complete'], 'wrong manifest')
        V.require(set(manifest['files']) == set(names) - {'manifest.json'}, 'original ZIP inventory')
        omitted = sorted(name for name in names if name.startswith('target-artifacts/'))
        V.require(len(omitted) == 72, 'compiled output omission count')
        retained = sorted(set(names) - set(omitted))
        metadata_bytes = 0
        # Stream the exact gzip into a temporary file, then retain bounded parts.
        # No giant uncompressed extraction or monolithic upload file is created.
        with tempfile.TemporaryFile() as stream:
            with gzip.GzipFile(filename='', fileobj=stream, mode='wb', compresslevel=9, mtime=0) as out:
                header = {'schema': PACK_SCHEMA, 'proof_source_commit': V.PROOF,
                          'source_zip_sha256': archive_digest, 'original_manifest_sha256': V.sha(manifest_raw)}
                out.write(canonical(header)[:-1] + b',"entries":[')
                for i, name in enumerate(retained):
                    body = z.read(name); metadata_bytes += len(body)
                    identity = {'bytes': len(body), 'sha256': V.sha(body)}
                    if name != 'manifest.json':
                        V.require(manifest['files'][name] == identity, 'original metadata changed: ' + name)
                    row = {'path': name, **identity, 'base64': base64.b64encode(body).decode('ascii')}
                    if i:
                        out.write(b',')
                    out.write(canonical(row))
                out.write(b']}\n')
            transport = store_metadata_parts(stream, destination)
        for module in targets:
            for kind, extension in [('receipts', '.json'), ('logs', '.log')]:
                name = kind + '/' + module + extension
                write(destination / 'owned' / name, z.read(name))
        audit_log = z.read('logs/' + V.PREFIX + 'NativeTrineRegionalFamilyAudit.log')
        rows, origins = audit_rows(audit_log)
        V.require(len(rows) == accepted['audit']['declarations'] and origins == accepted['audit']['origin_summaries'], 'accepted audit differs')
        write(destination / 'audit/declarations.jsonl', b''.join(canonical(row) + b'\n' for row in rows))
        write(destination / 'audit/origins.json', json.dumps(origins, indent=2, sort_keys=True).encode() + b'\n')
        write(destination / 'original-manifest.json', manifest_raw)
        output_inventory = {name: manifest['files'][name] for name in omitted}
        write(destination / 'compiled-output-digests.json', json.dumps({
            'scope': 'These 72 exact output parts were byte-hashed in the accepted full-ZIP review. Their binaries are intentionally omitted from this durable metadata packet.',
            'source_zip_sha256': archive_digest, 'artifacts': output_inventory}, indent=2, sort_keys=True).encode() + b'\n')
    write(destination / 'review/independent-acceptance.json', accepted_raw)
    write(destination / 'review/provider-metadata.json', provider_raw)
    if args.integration:
        integration_raw = args.integration.read_bytes(); integration = V.read_json(integration_raw)
        V.require(integration['proof_source_commit'] == V.PROOF and integration['project_and_external_closure_equal'] is True,
                  'integration source identity is not verified')
        write(destination / 'review/integration-closure.json', integration_raw)
    script_root = Path(__file__).parent
    for name in ('verify_regional_candidate.py', 'pack_regional_evidence.py', 'compare_regional_closure.py'):
        shutil.copyfile(script_root / name, destination / 'review' / name)
    readme = '''# Durable regional-trine compiler evidence

This directory records the independently authenticated successful verification
of proof source COMMIT. It preserves all original non-binary evidence bytes,
including every project dependency receipt/log/history, complete source and
external-output inventories, configuration snapshots, the recursive replay
policy/results, bootstrap provenance, and the original ZIP manifest.

The 12 owned receipts/logs and the exhaustive actual-origin audit are also
stored plainly for inspection. Provider run/job/artifact metadata and the
independent full-ZIP verification result are in `review/`. The hosted artifact
URL is a convenience; these records remain available after its expiration.

The ordered binary files in `original-metadata.json.gz.parts/` are at most
1 MiB each. `original-metadata-parts.json` records every part's size and SHA-256,
and the size and SHA-256 of their exact concatenation. The standalone verifier
checks these identities and reassembles the gzip in a temporary file; no large
connector upload or permanently reassembled file is required.

The concatenation is deterministic gzip-compressed JSON. Each entry
stores its original path, byte count, SHA-256 and exact bytes as base64. This
preserves the original receipt/log hashes without reserializing their contents.
All original ZIP entries are retained except the 72 compiled output parts.
Their complete byte counts and hashes are preserved in both the original
manifest and `compiled-output-digests.json`, and their actual bytes were checked
by the recorded full-ZIP review. This metadata packet does not contain those
binaries and does not claim that a later metadata-only check replays Lean.

To validate the retained packet's hashes, complete metadata coverage, exact
owned receipts/logs, output-digest bindings and audit inventory:

    python3 review/pack_regional_evidence.py --verify .

To repeat the stronger original archive check when the exact ZIP is available:

    python3 review/verify_regional_candidate.py /path/to/evidence.zip \\
      --repo /path/to/unit-vector-flows-lean \\
      --provider review/provider-metadata.json

That check also reconstructs the exact source DAG from the immutable proof
commit and its recorded baseline. The repository must have both git objects.
Fresh compilation can be reproduced from the pinned proof commit, official
Lean archive/compiler identity and package revisions, using the exact commands
retained in the receipts and the published verification workflow. The metadata
verifier alone is not a replacement for fresh compilation.

The source result establishes regional-zero implications and consequences of
a supplied finite family. It does not construct the coherent correction family,
and the seven broad coherent-family blueprint actions remain Open.
'''.replace('COMMIT', V.PROOF)
    write(destination / 'README.md', readme.encode())
    files = {str(path.relative_to(destination)): {'bytes': path.stat().st_size, 'sha256': sha_file(path)}
             for path in sorted(destination.rglob('*')) if path.is_file()}
    index = {'schema': SCHEMA, 'status': 'independent-full-artifact-review-recorded',
             'proof_source_commit': V.PROOF, 'source_zip_sha256': archive_digest,
             'source_zip_bytes': args.archive.stat().st_size,
             'run_id': int(V.RUN), 'job_id': V.JOB,
             'retained_original_entries': len(retained), 'retained_original_bytes': metadata_bytes,
             'metadata_pack_bytes': transport['combined']['bytes'],
             'metadata_pack_sha256': transport['combined']['sha256'],
             'metadata_transport_manifest': PART_MANIFEST,
             'metadata_transport_parts': len(transport['parts']),
             'omitted_original_entries': omitted,
             'omitted_binary_bytes': sum(output_inventory[name]['bytes'] for name in omitted),
             'files': files,
             'scope': 'Durable record of prior authenticated full-ZIP compiler/artifact acceptance. A retained-basis check validates metadata bytes and bindings; it does not rehash omitted binaries or execute Lean.'}
    write(destination / 'index.json', json.dumps(index, indent=2, sort_keys=True).encode() + b'\n')
    verify(destination)

def verify(directory):
    index = V.read_json((directory / 'index.json').read_bytes())
    V.require(index['schema'] == SCHEMA and index['proof_source_commit'] == V.PROOF, 'durable identity')
    paths = {str(path.relative_to(directory)) for path in directory.rglob('*')
             if path.is_file() and '__pycache__' not in path.relative_to(directory).parts}
    V.require(paths == set(index['files']) | {'index.json'}, 'durable file inventory')
    for path, identity in index['files'].items():
        file = directory / path
        V.require(not file.is_symlink() and file.resolve().is_relative_to(directory.resolve()), 'unsafe durable path')
        V.require(identity == {'bytes': file.stat().st_size, 'sha256': sha_file(file)}, 'durable file mismatch: ' + path)
    V.require(index['metadata_transport_manifest'] == PART_MANIFEST, 'metadata transport manifest path')
    with reassembled_metadata(directory) as (compressed, transport):
        V.require(transport['combined'] == {'bytes': index['metadata_pack_bytes'],
                                          'sha256': index['metadata_pack_sha256']} and
                  len(transport['parts']) == index['metadata_transport_parts'], 'metadata transport index binding')
        with gzip.GzipFile(fileobj=compressed, mode='rb') as stream:
            pack = V.read_json(stream.read())
    V.require(pack['schema'] == PACK_SCHEMA and pack['proof_source_commit'] == V.PROOF, 'metadata pack identity')
    V.require(pack['source_zip_sha256'] == index['source_zip_sha256'], 'archive identity mismatch')
    contents = {}
    for entry in pack['entries']:
        name = entry['path']; path = PurePosixPath(name)
        V.require(name not in contents and not path.is_absolute() and '..' not in path.parts, 'unsafe/duplicate metadata entry')
        body = base64.b64decode(entry['base64'], validate=True)
        V.require(len(body) == entry['bytes'] and V.sha(body) == entry['sha256'], 'encoded metadata bytes')
        contents[name] = body
    manifest_raw = contents['manifest.json']; manifest = V.read_json(manifest_raw)
    V.require(V.sha(manifest_raw) == pack['original_manifest_sha256'], 'original manifest hash')
    V.require(manifest_raw == (directory / 'original-manifest.json').read_bytes(), 'plain manifest differs')
    omitted = set(index['omitted_original_entries'])
    V.require(len(omitted) == 72 and all(name.startswith('target-artifacts/') for name in omitted), 'omitted binary scope')
    V.require(set(contents) - {'manifest.json'} == set(manifest['files']) - omitted, 'retained metadata scope incomplete')
    V.require(len(contents) == index['retained_original_entries'], 'retained metadata count')
    V.require(sum(len(body) for body in contents.values()) == index['retained_original_bytes'], 'retained byte count')
    for name, body in contents.items():
        if name != 'manifest.json':
            V.require(manifest['files'][name] == {'bytes': len(body), 'sha256': V.sha(body)}, 'metadata does not match original manifest')
    outputs = V.read_json((directory / 'compiled-output-digests.json').read_bytes())
    V.require(outputs['artifacts'] == {name: manifest['files'][name] for name in omitted}, 'omitted output inventory')
    candidate = V.read_json(contents['trine-regional-zero-acceptance-candidate.json'])
    V.require(candidate['proof_source_commit'] == V.PROOF and candidate['run_id'] == V.RUN, 'candidate source/run')
    for module in sorted(V.PREFIX + name for name in V.HASHES):
        receipt_name = 'receipts/' + module + '.json'; log_name = 'logs/' + module + '.log'
        for name in (receipt_name, log_name):
            V.require((directory / 'owned' / name).read_bytes() == contents[name], 'plain owned file differs')
        receipt = V.read_json(contents[receipt_name])
        V.require(V.sha(contents[receipt_name]) == candidate['target_receipts'][module], 'owned receipt candidate binding')
        V.require(receipt['exit_code'] == 0 and receipt['stable'] and receipt['all_six_artifacts'], 'owned receipt not successful')
        V.require(receipt['command'][:4] == [V.LEAN, '-j1', '-M10000', '-DwarningAsError=true'], 'strict owned recipe')
        V.require(receipt['log_sha256'] == V.sha(contents[log_name]), 'owned log binding')
        V.require(receipt['sourceReplay']['kind'] == 'fresh-compiler' and receipt['sourceReplay']['strictInvocation'], 'owned fresh strict replay')
        V.require(receipt['sourceReplay']['before'] == receipt['sourceReplay']['after'], 'owned replay instability')
        V.require(receipt['ciExecution']['GITHUB_RUN_ID'] == V.RUN, 'owned producer run')
        for path, value in receipt['artifacts'].items():
            name = 'target-artifacts/' + path.removeprefix(V.LOGICAL + '/.lake/build/lib/lean/')
            V.require(name in omitted and outputs['artifacts'][name]['sha256'] == value, 'receipt/output digest binding')
    log = contents['logs/' + V.PREFIX + 'NativeTrineRegionalFamilyAudit.log']
    rows, origins = audit_rows(log)
    plain_rows = [V.read_json(line) for line in (directory / 'audit/declarations.jsonl').read_bytes().splitlines()]
    V.require(rows == plain_rows and origins == V.read_json((directory / 'audit/origins.json').read_bytes()), 'extracted audit mismatch')
    accepted = V.read_json((directory / 'review/independent-acceptance.json').read_bytes())
    provider = V.read_json((directory / 'review/provider-metadata.json').read_bytes())
    check_provider(provider, accepted, index['source_zip_sha256'])
    V.require(accepted['reviewer_script_sha256'] == sha_file(directory / 'review/verify_regional_candidate.py'), 'original verifier identity')
    V.require(accepted['audit']['declarations'] == len(rows) and accepted['audit']['origin_summaries'] == origins, 'accepted audit record')
    print(json.dumps({'status': 'PASS retained metadata and prior acceptance record; no binary recheck or Lean rerun',
                      'directory': str(directory), 'original_metadata_entries': len(contents),
                      'owned_receipts': 12, 'owned_logs': 12, 'audit_declarations': len(rows),
                      'public_heads': 42, 'omitted_compiled_parts': 72,
                      'compressed_metadata_bytes': transport['combined']['bytes'],
                      'compressed_metadata_sha256': transport['combined']['sha256'],
                      'metadata_transport_parts': len(transport['parts'])}, indent=2))

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', type=Path, help='Validate a retained packet; no archive or binaries needed.')
    parser.add_argument('--archive', type=Path)
    parser.add_argument('--accepted', type=Path)
    parser.add_argument('--provider', type=Path)
    parser.add_argument('--integration', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.verify:
        verify(args.verify)
    else:
        parser.error('packing requires --archive, --accepted, --provider and --output') if not all(
            (args.archive, args.accepted, args.provider, args.output)) else pack(args)
