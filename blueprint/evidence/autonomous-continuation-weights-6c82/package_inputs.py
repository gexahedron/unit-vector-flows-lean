#!/usr/bin/env python3
"""Stage lossless, bounded evidence files locally. Never publish or grant proof acceptance."""
from __future__ import annotations
import argparse
import ast
import base64
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import sys

MIB = 1024 * 1024
MAX_STORED = 191 * 1024
PART_BYTES = 128 * 1024
MAX_UPLOAD_JSON = 256 * 1024


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def pairs(items):
    value = {}
    for name, item in items:
        require(name not in value, 'Duplicate JSON field: ' + name)
        value[name] = item
    return value


def read(path, limit=32*MIB):
    path = Path(path)
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= limit,
            'Missing/nonregular/oversize JSON input: ' + str(path))
    return json.loads(path.read_text(), object_pairs_hook=pairs)


def canonical(name):
    p = PurePosixPath(name)
    return (bool(name) and bool(p.parts) and len(name) <= 1024 and not p.is_absolute()
            and p.as_posix() == name and all(x not in {'', '.', '..'} for x in p.parts)
            and '\\' not in name and not any(ord(x) < 32 for x in name))


def limit(name):
    return 513*MIB if name == 'raw/provider-compact.zip' else 96*MIB if name == 'primary/job.log' else 32*MIB


def literal_constants(path, wanted):
    found = {}
    for node in ast.parse(Path(path).read_text()).body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id in wanted:
                    require(target.id not in found, 'Repeated frozen constant')
                    found[target.id] = ast.literal_eval(node.value)
    require(set(found) == set(wanted), 'Missing frozen transport/reviewer constants')
    return found


def write_bytes(root, name, data):
    require(canonical(name) and len(data) <= MAX_STORED, 'Stored file exceeds bound or has unsafe path: ' + name)
    target = root / name
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open('xb') as output:
        output.write(data)
    return {'path': name, 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def measure(path, codec, maximum):
    require(path.is_file() and not path.is_symlink(), 'Missing/nonregular input: ' + str(path))
    total, digest = 0, hashlib.sha256()
    opener = gzip.open if codec == 'gzip' else open
    with opener(path, 'rb') as stream:
        while block := stream.read(min(MIB, maximum-total+1)):
            total += len(block)
            require(total <= maximum, 'Decoded input exceeds bound')
            digest.update(block)
    return {'bytes': total, 'sha256': digest.hexdigest()}


def stage_one(root, name, source, source_encoding, pinned=None):
    require(canonical(name) and source_encoding in {'identity', 'gzip'}, 'Invalid input mapping')
    source = Path(source)
    decoded = measure(source, source_encoding, limit(name))
    if pinned is not None:
        require(decoded['sha256'] == pinned, 'Pinned original input changed: ' + name)
    if source_encoding == 'gzip':
        require(name != 'raw/provider-compact.zip' and source.stat().st_size <= MAX_STORED,
                'Precompressed input exceeds stored bound')
        storage = [write_bytes(root, name + '.gz', source.read_bytes())]
        encoding = 'gzip'
    elif name == 'raw/provider-compact.zip' and decoded['bytes'] > MAX_STORED:
        storage, copied, digest = [], 0, hashlib.sha256()
        with source.open('rb') as stream:
            while block := stream.read(PART_BYTES):
                require(len(storage) < 4104, 'Too many ZIP parts')
                storage.append(write_bytes(root, name + f'.part-{len(storage):05d}', block))
                copied += len(block)
                digest.update(block)
        require(copied == decoded['bytes'] and digest.hexdigest() == decoded['sha256'], 'ZIP changed while staged')
        encoding = 'identity'
    else:
        raw = source.read_bytes()
        require(len(raw) == decoded['bytes'] and hashlib.sha256(raw).hexdigest() == decoded['sha256'],
                'Source changed while staged: ' + name)
        if len(raw) <= MAX_STORED:
            storage, encoding = [write_bytes(root, name, raw)], 'identity'
        else:
            compressed = gzip.compress(raw, compresslevel=9, mtime=0)
            # The marker is a transport header; fixing it makes the encoding portable across Python/zlib builds.
            compressed = compressed[:9] + b'\xff' + compressed[10:]
            storage, encoding = [write_bytes(root, name + '.gz', compressed)], 'gzip'
    return {'state': 'ready', 'encoding': encoding, 'decoded': decoded, 'storage': storage}


def pending():
    return {'state': 'pending', 'encoding': None, 'decoded': None, 'storage': []}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, default=Path(__file__).with_name('static-inputs.json'))
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--index', type=Path)
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--primary', type=Path)
    parser.add_argument('--zip', type=Path)
    parser.add_argument('--verification', type=Path)
    args = parser.parse_args()
    created = False
    try:
        spec = read(args.inputs)
        require(spec['schema'] == 'jain-6c82-local-packet-inputs/v1', 'Unknown local staging specification')
        constants = literal_constants(spec['files']['replay.py']['path'], {'PROOF', 'CONTROLLER', 'PINNED', 'DYNAMIC', 'OTHER'})
        proof, controller, pinned = constants['PROOF'], constants['CONTROLLER'], constants['PINNED']
        dynamic, other = constants['DYNAMIC'], constants['OTHER']
        require(set(spec['files']) == set(pinned) | (other - {'verification.json'}), 'Static input selection differs from replay')
        require(spec['proof_commit'] == proof and spec['producer']['commit'] == controller, 'Staging release differs from replay')
        require(args.prepare_only or all(x is not None for x in [args.primary, args.zip, args.verification]),
                'Full staging requires actual primary files, original provider ZIP and verification report')
        output = args.output.resolve()
        index = (args.index or output.with_name(output.name + '.upload-index.json')).resolve()
        require(not output.exists() and not index.exists() and not index.is_relative_to(output), 'Output/index must be new and separate')
        files = {}
        artifact, verification = None, None
        producer = spec['producer']
        if not args.prepare_only:
            artifact = read(args.primary / 'artifact.json')
            verification = read(args.verification)
            require(artifact['name'] == producer['artifact_name'] and artifact['expired'] is False
                    and artifact['workflow_run']['id'] == producer['run']
                    and artifact['workflow_run']['head_sha'] == controller
                    and type(artifact['size_in_bytes']) is int and 0 < artifact['size_in_bytes'] <= limit('raw/provider-compact.zip')
                    and re.fullmatch(r'sha256:[0-9a-f]{64}', artifact['digest']), 'Actual artifact identity differs')
            require(verification['accepted'] is True
                    and verification['status'] == 'full-autonomous-coefficient-theorem-evidence-accepted'
                    and verification['source']['proof_head'] == proof and verification['producer'] == producer
                    and verification['reviewer_sha256'] == pinned['reviewers/direct-checkpoint-review-compact.py']
                    and verification['base_reviewer_sha256'] == pinned['reviewers/base-review-compact.py']
                    and verification['artifact'] == {'id': artifact['id'], 'bytes': artifact['size_in_bytes'], 'digest': artifact['digest']},
                    'Provided verification report is not the exact new artifact/reviewer result')
        output.mkdir(parents=True)
        created = True
        for name, entry in sorted(spec['files'].items()):
            files[name] = stage_one(output, name, entry['path'], entry.get('source_encoding', 'identity'), pinned.get(name))
            require(files[name]['decoded']['sha256'] == entry['sha256'], 'Staging input drifted after preparation: ' + name)
            if entry.get('source_encoding') == 'gzip':
                require(files[name]['storage'][0]['sha256'] == entry['stored_source_sha256'],
                        'Original compressed source bytes changed: ' + name)
        for name in sorted(dynamic | {'verification.json'}):
            if args.prepare_only:
                files[name] = pending()
            else:
                source = args.zip if name == 'raw/provider-compact.zip' else args.verification if name == 'verification.json' else args.primary / name.removeprefix('primary/')
                files[name] = stage_one(output, name, source, 'identity')
        if artifact is not None:
            actual = files['raw/provider-compact.zip']['decoded']
            require(actual == {'bytes': artifact['size_in_bytes'], 'sha256': artifact['digest'][7:]}, 'Staged provider ZIP differs from actual primary digest')
            for name, digest in verification['independent_primary_sha256'].items():
                require('primary/' + name in files and files['primary/' + name]['decoded']['sha256'] == digest,
                        'Staged primary bytes differ from accepted verification: ' + name)
        manifest = {'schema': 'jain-6c82-compact-publication/v3', 'accepted': False,
            'acceptance_scope': 'transport-only-no-proof-acceptance', 'blueprint_status': 'open',
            'state': 'pending-actual-inputs' if args.prepare_only else 'complete-actual-inputs',
            'proof_commit': proof, 'producer': producer,
            'artifact': {'id': artifact['id'], 'bytes': artifact['size_in_bytes'], 'digest': artifact['digest'], 'actual_original_zip_bytes_verified': True} if artifact else
                        {'id': None, 'bytes': None, 'digest': None, 'actual_original_zip_bytes_verified': False},
            'observed_compiler_and_audit_counts': verification['audit'] if verification else None,
            'files': files}
        write_bytes(output, 'packet-inventory.json', (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode())
        entries = []
        for path in sorted(p for p in output.rglob('*') if p.is_file()):
            raw = path.read_bytes()
            require(len(raw) <= MAX_STORED and not path.is_symlink(), 'Stored publication file exceeds bound')
            body_bytes = len(json.dumps({'content': base64.b64encode(raw).decode(), 'encoding': 'base64'}, separators=(',', ':')).encode())
            require(body_bytes + 1024 <= MAX_UPLOAD_JSON, 'Encoded blob request exceeds bounded envelope')
            entries.append({'path': path.relative_to(output).as_posix(), 'local_path': str(path), 'bytes': len(raw),
                'sha256': hashlib.sha256(raw).hexdigest(),
                'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
                'github_blob_body_bytes': body_bytes, 'upload_json_bytes_with_1024_byte_envelope': body_bytes + 1024})
        with index.open('x') as stream:
            json.dump({'schema':'jain-6c82-local-upload-index/v1','accepted':False,'remote_writes':False,
                       'state':manifest['state'],'files':entries},stream,indent=2,sort_keys=True)
            stream.write('\n')
        print(json.dumps({'accepted':False,'state':manifest['state'],'output':str(output),'index':str(index),
                          'stored_files':len(entries),'maximum_stored_bytes':max(x['bytes'] for x in entries),
                          'maximum_upload_json_bytes_with_envelope':max(x['upload_json_bytes_with_1024_byte_envelope'] for x in entries),
                          'remote_writes':False},sort_keys=True))
        return 0
    except Exception as error:
        if created:
            shutil.rmtree(output)
        print(json.dumps({'accepted':False,'status':'staging-failed','error':type(error).__name__+': '+str(error),'remote_writes':False}),file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
