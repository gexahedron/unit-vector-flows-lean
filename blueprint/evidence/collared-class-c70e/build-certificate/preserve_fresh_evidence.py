#!/usr/bin/env python3
"""Pack or verify the collared-class certificate without changing raw evidence.

The portable verify command checks byte integrity and optional extraction. It
does not rerun Lean, infer a mathematical verdict, or change action status.
"""
import argparse
import gzip
import hashlib
import io
import json
import re
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path, PurePosixPath

SCHEMA = 'jain-collared-class-byte-evidence/v1'
PART_BYTES = 1024 * 1024
BASE = Path('/workspace/scratch/c70ead4e90cf/lean-build')
REPO = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap')
SENSITIVE = [re.compile(rb'\bgh[pousr]_[A-Za-z0-9]{20,}\b'),
             re.compile(rb'\bgithub_pat_[A-Za-z0-9_]{20,}\b'),
             re.compile(rb'-----BEGIN (?:[A-Z]+ )*PRIVATE KEY-----'),
             re.compile(rb'(?i)https?://[^\s"<>]{0,8000}[?&](?:sig|x-amz-signature|x-goog-signature|access_token|auth_token)=[^&\s"<>]+')]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def pretty(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def safe_name(name):
    path = PurePosixPath(name)
    require(name and not path.is_absolute() and '..' not in path.parts
            and str(path) == name and '\\' not in name, 'Unsafe archive path')
    return name


class HashReader:
    def __init__(self, source):
        self.source, self.digest = source, hashlib.sha256()

    def read(self, size=-1):
        data = self.source.read(size)
        self.digest.update(data)
        return data


def pack(args):
    state, destination = args.state.resolve(), args.destination.resolve()
    completion, plan = read(state / 'completion.json'), read(state / 'plan.json')
    require(completion['status'] == 'fresh-executable-gates-passed', 'Fresh executable gates did not pass')
    review = read(args.executable_review)
    require(review['status'] == 'passed-executable-evidence-review'
            and review['source_commit'] == completion['source_commit'] == plan['source_commit'],
            'Independent exact-source executable review is missing')
    require(not destination.exists(), 'Refusing to overwrite an existing certificate')
    inputs = {}
    def add(name, source, role):
        safe_name(name)
        require(name not in inputs, 'Duplicate certificate entry: ' + name)
        source = Path(source)
        require(source.is_file(), 'Missing evidence file: ' + str(source))
        digest, size = sha(source), source.stat().st_size
        if source.suffix in {'.json', '.log', '.md', '.py', '.lean', '.toml', '.stdout', '.stderr', '.txt'} or source.name == 'lean-toolchain':
            tail = b''
            with source.open('rb') as stream:
                while chunk := stream.read(1024 * 1024):
                    window = tail + chunk
                    require(not any(p.search(window) for p in SENSITIVE), 'Sensitive download/credential material in ' + name)
                    tail = window[-16384:]
        inputs[name] = {'source': source, 'role': role, 'bytes': size, 'sha256': digest}
    for path in sorted(state.iterdir()):
        if path.is_file() and path.suffix in {'.json', '.lean', '.stdout', '.stderr'}:
            add('fresh/' + path.name, path, 'fresh-run-metadata')
    add('fresh/run/strict-results.json', state / 'run/strict-results.json', 'raw-common-receipts')
    results = read(state / 'run/strict-results.json')['records']
    owned_outputs = {}
    for row in results:
        require(row['status'] == 'passed' and row['exit_code'] == 0, 'Unsuccessful owned receipt')
        module = row['module']
        add('fresh/run/logs/' + module + '.log', state / 'run/logs' / (module + '.log'), 'raw-compiler-log')
        owned_outputs[module] = {}
        require(len(row['outputs_sha256']) == 6, 'Incomplete owned output body set')
        for relative, expected in row['outputs_sha256'].items():
            path = state / 'run' / relative
            require(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1
                    and sha(path) == expected, 'Original fresh output body changed')
            name = 'fresh/run/' + relative
            add(name, path, 'fresh-owned-output-body')
            owned_outputs[module][name] = expected
        source = REPO / (module.replace('.', '/') + '.lean')
        require(sha(source) == row['source_sha256'], 'Accepted source changed before preservation')
        add('source/' + module.replace('.', '/') + '.lean', source, 'accepted-owned-source')
    require(len(results) == 17 and sum(map(len, owned_outputs.values())) == 102, 'Unexpected accepted owned domain')
    for relative in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'tools/lean/ci.py',
                     'tools/lean/lean_gate.py', 'ci/lean/contributions/collared-class-20261208-c70e.json',
                     'paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex'):
        published = subprocess.check_output(['git', 'show', plan['source_commit'] + ':' + relative], cwd=REPO)
        require(sha(REPO / relative) == hashlib.sha256(published).hexdigest(),
                'Pinned source context differs from accepted Git commit: ' + relative)
        add('source/' + relative, REPO / relative, 'pinned-source-context')
    inherited = read(state / 'inherited.json')
    for module, item in inherited['receipts'].items():
        path = Path(item['path'])
        require(sha(path) == item['sha256'], 'Inherited raw receipt changed')
        row = read(path)
        kind = 'historical' if 'source_and_imports_before' in row else 'current-prerequisite'
        add('provenance/' + kind + '/receipts/' + module + '.json', path, kind + '-raw-receipt')
        log = path.parent.parent / 'logs' / (module + '.log') if kind == 'historical' else Path(row['log'])
        require(sha(log) == row['log_sha256'], 'Inherited raw log changed')
        add('provenance/' + kind + '/logs/' + module + '.log', log, kind + '-raw-log')
    provenance = ['historical-expanded-input-qualification.json', 'historical-expanded-extraction.json',
                  'historical-actual-input-qualification.json', 'historical-actual-extraction.json',
                  'endpoint-inventory.json', 'endpoint-archive.json', 'runtime-authentication.json',
                  'lean-official-release-v4.36.0.json', 'external-inventory-initial.json']
    for name in provenance:
        add('provenance/' + name, BASE / name, 'authenticated-provenance')
    add('provenance/external-artifacts.json', inherited['external_manifest'], 'accepted-predecessor-external-manifest')
    add('provenance/predecessor-certificate-extraction.json', BASE / 'area-certificate-metadata/extraction.json', 'predecessor-byte-verification')
    helpers = ['full_fresh_check.py', 'historical_diagnostic.py', 'verify_historical_actual_inputs.py',
               'verify_historical_expanded_inputs.py', 'verify_external_inventory.py',
               'qualify_historical_actual.py', 'extract_historical_high.py',
               'extract_area_certificate_metadata.py', 'authenticate_official_runtime.py',
               'independent_fresh_review.py', 'independent_certificate_review.py']
    for name in helpers:
        add('helpers/' + name, BASE / name, 'recorded-verification-helper')
    add('review/independent-executable-review.json', args.executable_review, 'independent-executable-verdict')
    for path in args.review:
        add('review/' + path.name, path, 'independent-review-or-preservation-record')
    total = sum(v['bytes'] for v in inputs.values())
    require(total < 1024 ** 3 and len(inputs) < 40000, 'Certificate exceeds its bounded publication budget')
    destination.mkdir(parents=True)
    parts_dir = destination / 'payload.parts'
    parts_dir.mkdir()
    with tempfile.TemporaryFile(dir=state) as compressed:
        with gzip.GzipFile(filename='', mode='wb', fileobj=compressed, mtime=0) as zipper:
            with tarfile.open(fileobj=zipper, mode='w|', format=tarfile.PAX_FORMAT) as archive:
                for name, row in sorted(inputs.items()):
                    header = tarfile.TarInfo(name)
                    header.size, header.mode, header.mtime = row['bytes'], 0o644, 0
                    with row['source'].open('rb') as stream:
                        reader = HashReader(stream)
                        archive.addfile(header, reader)
                    require(reader.digest.hexdigest() == row['sha256']
                            and row['source'].stat().st_size == row['bytes'], 'Evidence changed while streaming: ' + name)
        compressed.seek(0)
        payload_hash, parts, compressed_size = hashlib.sha256(), [], 0
        while chunk := compressed.read(PART_BYTES):
            require(compressed_size < 256 * 1024 ** 2, 'Compressed certificate exceeds the bounded publication budget')
            name = f'payload.parts/part-{len(parts):04d}'
            (destination / name).write_bytes(chunk)
            payload_hash.update(chunk)
            compressed_size += len(chunk)
            parts.append({'path': name, 'bytes': len(chunk), 'sha256': hashlib.sha256(chunk).hexdigest()})
    entries = {name: {k: row[k] for k in ('bytes', 'sha256', 'role')} for name, row in sorted(inputs.items())}
    index = {'schema': SCHEMA, 'context': {'source_commit': plan['source_commit'],
        'source_tree': subprocess.check_output(['git', 'rev-parse', plan['source_commit'] + '^{tree}'], cwd=REPO, text=True).strip(),
        'action': plan['action'], 'owned_roots': plan['roots'], 'audits': plan['audits'],
        'owned_output_files': 102, 'owned_output_map': owned_outputs,
        'scope': 'Exact byte preservation of reviewed executable evidence; mathematical verdicts are separate included reports.'},
        'entries': entries, 'uncompressed_file_bytes': total,
        'payload': {'bytes': compressed_size, 'sha256': payload_hash.hexdigest()}, 'parts': parts, 'part_bytes': PART_BYTES}
    (destination / 'index.json').write_bytes(pretty(index))
    verifier = destination / 'preserve_fresh_evidence.py'
    shutil.copyfile(__file__, verifier)
    manifest = {'schema': SCHEMA, 'files': len(entries),
        'index': {'path': 'index.json', 'bytes': (destination / 'index.json').stat().st_size, 'sha256': sha(destination / 'index.json')},
        'verifier': {'path': verifier.name, 'bytes': verifier.stat().st_size, 'sha256': sha(verifier)},
        'payload': index['payload'], 'parts': parts, 'part_bytes': PART_BYTES,
        'uncompressed_file_bytes': total, 'scope': 'Storage integrity; does not itself rerun Lean or grant a mathematical verdict.'}
    (destination / 'manifest.json').write_bytes(pretty(manifest))
    (destination / 'README.md').write_text(
        '# Actual collared class: portable build certificate\n\n'
        f'Frozen proof source: `{plan["source_commit"]}`.\n\n'
        f'The payload preserves {len(entries):,} regular files, including all 102 actual fresh owned output bodies, '
        'the unchanged common compiler receipts and raw logs, complete input/source/runtime provenance, '
        'and the independent reviews. Inherited binary caches are referenced by their authenticated inventories; '
        'they are not duplicated in this certificate.\n\n'
        f'Compressed payload: {compressed_size:,} bytes in {len(parts)} ordered raw parts of at most 1 MiB. '
        f'SHA-256: `{payload_hash.hexdigest()}`.\n\n'
        'From this directory, verify all part hashes, the whole compressed payload, and every regular archive entry:\n\n'
        '```bash\npython3 preserve_fresh_evidence.py verify .\n```\n\n'
        'To verify and extract into a new directory:\n\n'
        '```bash\npython3 preserve_fresh_evidence.py verify . --extract /absolute/new/extraction-directory\n```\n\n'
        'The byte verifier does not rerun Lean or decide mathematical acceptance. The outer verification record '
        'binds this manifest, index, and the separate mathematical and executable reviews without a circular archive hash.\n')
    print(json.dumps({'certificate': str(destination), 'files': len(entries), 'payload': index['payload'],
                      'parts': len(parts), 'owned_outputs': 102, 'index_sha256': sha(destination / 'index.json')}, indent=2))


def verify(args):
    directory = args.directory.resolve()
    manifest = read(directory / 'manifest.json')
    require(manifest['schema'] == SCHEMA, 'Unknown certificate schema')
    index_path = directory / safe_name(manifest['index']['path'])
    verifier_path = directory / safe_name(manifest['verifier']['path'])
    require(index_path.stat().st_size == manifest['index']['bytes']
            and sha(index_path) == manifest['index']['sha256'], 'Index digest mismatch')
    require(verifier_path.stat().st_size == manifest['verifier']['bytes']
            and sha(verifier_path) == manifest['verifier']['sha256'], 'Verifier digest mismatch')
    index = read(directory / manifest['index']['path'])
    require(index['schema'] == SCHEMA and index['parts'] == manifest['parts']
            and index['payload'] == manifest['payload']
            and index['part_bytes'] == manifest['part_bytes'] == PART_BYTES
            and index['uncompressed_file_bytes'] == manifest['uncompressed_file_bytes'], 'Manifest/index disagree')
    require(len(index['entries']) == manifest['files'] and len(index['entries']) < 40000, 'Incorrect entry domain')
    if args.extract:
        args.extract.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryFile() as compressed:
        h, count = hashlib.sha256(), 0
        for i, part in enumerate(manifest['parts']):
            require(part['path'] == f'payload.parts/part-{i:04d}', 'Nonconsecutive part ordering')
            path = directory / safe_name(part['path'])
            data = path.read_bytes()
            require(len(data) == part['bytes'] <= PART_BYTES
                    and hashlib.sha256(data).hexdigest() == part['sha256'], 'Part byte mismatch')
            h.update(data)
            count += len(data)
            compressed.write(data)
        require(count == manifest['payload']['bytes'] and h.hexdigest() == manifest['payload']['sha256'], 'Whole payload mismatch')
        compressed.seek(0)
        seen, total = set(), 0
        with tarfile.open(fileobj=compressed, mode='r|gz') as archive:
            for entry in archive:
                name = safe_name(entry.name)
                require(entry.isfile() and name not in seen and name in index['entries'], 'Unexpected archive entry')
                expected = index['entries'][name]
                require(entry.size == expected['bytes'], 'Entry length mismatch')
                total += entry.size
                require(total <= 1024 ** 3, 'Uncompressed byte bound exceeded')
                output = None
                if args.extract:
                    target = args.extract / name
                    target.parent.mkdir(parents=True, exist_ok=True)
                    output = target.open('xb')
                digest = hashlib.sha256()
                with archive.extractfile(entry) as stream:
                    while chunk := stream.read(1024 * 1024):
                        digest.update(chunk)
                        if output:
                            output.write(chunk)
                if output:
                    output.close()
                require(digest.hexdigest() == expected['sha256'], 'Entry body mismatch: ' + name)
                seen.add(name)
        require(seen == set(index['entries']) and total == index['uncompressed_file_bytes'], 'Incomplete archive')
    print(json.dumps({'schema': SCHEMA, 'verified_files': len(seen), 'uncompressed_file_bytes': total,
                      'payload': manifest['payload'], 'scope': 'Byte integrity only.'}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    p = commands.add_parser('pack')
    p.add_argument('--state', type=Path, required=True)
    p.add_argument('--destination', type=Path, required=True)
    p.add_argument('--executable-review', type=Path, required=True)
    p.add_argument('--review', type=Path, action='append', default=[])
    p = commands.add_parser('verify')
    p.add_argument('directory', type=Path)
    p.add_argument('--extract', type=Path)
    args = parser.parse_args()
    pack(args) if args.command == 'pack' else verify(args)
