#!/usr/bin/env python3
"""Plan or stream a raw evidence archive. This is not an acceptance certificate.

No compiler is started, no receipt is rewritten, and no hosted ZIP is fully
extracted. Gzip inventory/producer objects are exported as their original raw
JSON bytes, retaining their uncompressed content-addressed SHA256 identities.
"""
import argparse
import contextlib
import gzip
import hashlib
import io
import json
import lzma
import pathlib
import re
import struct
import subprocess
import tarfile
import time
import zipfile

BUILD = pathlib.Path('/workspace/scratch/8cfeab54e326/build')
REPO = BUILD.parent / 'unit-vector-flows-lean'
TEXT_SUFFIXES = {'.json', '.log', '.txt', '.md', '.lean', '.py', '.toml', '.yml', '.yaml'}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
    return digest.hexdigest()


def stamp(path):
    s = path.stat()
    return [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def safe_name(name):
    p = pathlib.PurePosixPath(name)
    if p.is_absolute() or '..' in p.parts:
        raise ValueError('Unsafe archive name: ' + name)
    return str(p)


def provider_artifacts(value):
    # Provider snapshots from earlier iterations used both a direct artifacts
    # list and the MCP structuredContent wrapper. Preserve both raw formats.
    if isinstance(value, dict):
        if all(key in value for key in ['id', 'digest', 'size_in_bytes', 'workflow_run']):
            yield value
        for child in value.values():
            yield from provider_artifacts(child)
    elif isinstance(value, list):
        for child in value:
            yield from provider_artifacts(child)


def collect(proof_commit, full_hosted_runs=None):
    entries, zip_records = {}, []

    def add(name, path, kind='file', expected=None, size=None, member=None, fingerprint=None):
        name = safe_name(name)
        if name in entries:
            raise ValueError('Duplicate archive name: ' + name)
        current = stamp(path)
        if fingerprint is not None and current != fingerprint:
            raise RuntimeError('Source changed while collecting export entries: ' + str(path))
        entries[name] = {'name': name, 'kind': kind, 'path': str(path),
            'storage_fingerprint': current if fingerprint is None else fingerprint,
            'bytes': current[2] if size is None else size,
            'expected_sha256': expected, 'member': member}

    for dirname in ['receipts', 'logs', 'setups', 'plans', 'successful-evidence', 'failed-evidence', 'probes']:
        folder = BUILD / dirname
        if folder.exists():
            for path in sorted(folder.rglob('*')):
                if path.is_file() and path.suffix in TEXT_SUFFIXES:
                    add('local/' + str(path.relative_to(BUILD)), path)
    for dirname in ['input-objects', 'producer-evidence-objects']:
        folder = BUILD / dirname
        if folder.exists():
            for path in sorted(folder.glob('*.json.gz')):
                expected = path.name.removesuffix('.json.gz')
                if not re.fullmatch('[0-9a-f]{64}', expected):
                    raise ValueError('Unexpected content-addressed object name: ' + str(path))
                with path.open('rb') as stream:
                    stream.seek(-4, 2)
                    size = struct.unpack('<I', stream.read(4))[0]
                add('local/' + dirname + '/' + expected + '.json', path, 'gzip', expected, size)
    # Superseded plans can be losslessly compressed to save workspace space.
    # Restore their original raw archive paths, with the original content digest.
    for path in sorted(BUILD.glob('compressed-plan-storage-*.json')):
        add('local/plan-storage/' + path.name, path)
        storage = json.loads(path.read_text())
        if storage.get('schema') != 'jain-8cfe-lossless-plan-storage/v1':
            raise RuntimeError('Unknown compressed-plan storage schema: ' + str(path))
        for row in storage['records']:
            relative = safe_name(row['original_relative_path'])
            if not relative.startswith('plans/plan-') or not relative.endswith('.json'):
                raise RuntimeError('Unexpected compressed-plan original path: ' + relative)
            expected = row['raw_sha256']
            if not isinstance(expected, str) or not re.fullmatch('[0-9a-f]{64}', expected):
                raise RuntimeError('Invalid compressed-plan raw digest: ' + relative)
            compressed = pathlib.Path(row['compressed_path'])
            if compressed != BUILD / 'plan-objects' / (expected + '.json.gz'):
                raise RuntimeError('Compressed-plan object is outside its content namespace')
            if type(row['raw_bytes']) is not int or row['raw_bytes'] < 0:
                raise RuntimeError('Invalid compressed-plan length: ' + relative)
            add('local/' + relative, compressed, 'gzip', expected, row['raw_bytes'])
    patterns = ['accepted-*.json', 'owned-local-acceptances-*.json', 'main-closure-diff-*.json',
        'main-merge-*.json', 'transport-storage-*.json', 'hosted-run-*-jobs.json',
        'private-resource-decision-*.json',
        '*review*.json', '*review*.md', '*referee*.json', '*referee*.md',
        'hosted-*-provider-metadata.json', 'hosted-*-download-verification.json',
        'hosted-job-*.log', 'producer-receipt-capture-*.json', 'old-hosted-extraction-cleanup.json',
        'old-base-extraction-cleanup.json',
        'local-plan-filename-collision-note.json', 'alternate-donor-e351-availability.json']
    selected = set()
    for pattern in patterns:
        selected.update(BUILD.glob(pattern))
    for path in sorted(selected):
        if path.is_file():
            add('reviews-and-history/' + path.name, path)
    for name in ['build_private.py', 'inspect_build.py', 'ImportHeaders.lean', 'compile_probe.py',
            'capture_producer_receipts.py', 'assemble_review_candidate.py',
            'assemble_hosted_review_candidate.py', 'hosted-candidate-assembly-recipe.md',
            'hosted-assembler-final-ei-repin.patch', 'hosted-assembler-aligned-annotations-repin.patch',
            'package_critical_text.py', 'critical-text-export-recipe.md',
            'stage_cylindrical_publication.py', 'cylindrical-publication-staging-recipe.md']:
        path = BUILD / name
        if path.is_file():
            add('recipes/' + name, path)
    for name in ['assemble_hosted_review_candidate-b08183da.py.txt',
            'hosted-candidate-assembly-recipe-4751deb7.md',
            'integrate_cylindrical_evidence-1b12f14d.py.txt',
            'assemble_hosted_review_candidate-8118e3c2.py.txt',
            'hosted-candidate-assembly-recipe-be986a9b.md',
            'integrate_cylindrical_evidence-c2d3b855.py.txt']:
        path = BUILD / 'review-snapshots' / name
        if path.is_file():
            add('review-snapshots/' + name, path)
    for name in ['integrate_cylindrical_evidence.py', 'evidence-integration-draft.md',
            'cylindrical-selected-packet-consumer-fit.md',
            'cylindrical-self-pair-limitation-check.md',
            'integration-aligned-type-annotation-repin.patch']:
        path = BUILD / name
        if path.is_file():
            add('integration-context/' + name, path)
    targets = [x.strip() for x in (REPO / '.github/scripts/cylindrical-native-zero/targets.txt').read_text().splitlines() if x.strip()]
    sources = [m.replace('.', '/') + '.lean' for m in targets]
    source_hashes = {}
    for relative in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', *sources]:
        path = REPO / relative
        committed = subprocess.check_output(['git', '-C', str(REPO), 'show', proof_commit + ':' + relative])
        expected = sha(committed)
        if file_sha(path) != expected:
            raise RuntimeError('Worktree does not match the requested proof source: ' + relative)
        source_hashes[relative] = expected
        add('proof-source/' + relative, path, expected=expected)
    for path in sorted((REPO / '.github/scripts/cylindrical-native-zero').iterdir()):
        if path.is_file():
            add('current-validation-helpers/' + path.name, path)
    workflow = REPO / '.github/workflows/cylindrical-native-zero-validation.yml'
    add('current-validation-helpers/' + workflow.name, workflow)
    # Keep complete text for explicitly selected final/current checkpoints. Older
    # failures retain their precise diagnostics and provenance, with omissions
    # listed explicitly; they are not represented as full acceptance packets.
    zip_paths = {re.fullmatch(r'hosted-evidence-(\d+)\.zip', p.name).group(1): p
        for p in BUILD.glob('hosted-evidence-*.zip')
        if re.fullmatch(r'hosted-evidence-(\d+)\.zip', p.name)}
    full_runs = set(map(str, full_hosted_runs or []))
    if not full_runs and zip_paths:
        full_runs = {max(zip_paths, key=int)}
    if full_runs - set(zip_paths):
        raise RuntimeError('Requested full hosted run lacks a retained ZIP: ' + str(sorted(full_runs - set(zip_paths))))
    for run, path in sorted(zip_paths.items(), key=lambda row: int(row[0])):
        metadata_path = BUILD / ('hosted-evidence-' + run + '-provider-metadata.json')
        provider = json.loads(metadata_path.read_text())
        artifacts = {a['id']: a for a in provider_artifacts(provider)
            if str(a['workflow_run']['id']) == run}
        if len(artifacts) != 1:
            raise RuntimeError('Expected exactly one provider artifact for run ' + run)
        artifact = next(iter(artifacts.values()))
        expected_zip = artifact['digest'].removeprefix('sha256:')
        if not re.fullmatch('[0-9a-f]{64}', expected_zip):
            raise RuntimeError('Invalid provider ZIP digest for run ' + run)
        zip_anchor = stamp(path)
        if zip_anchor[2] != artifact['size_in_bytes'] or file_sha(path) != expected_zip:
            raise RuntimeError('Retained ZIP does not match its provider digest: ' + str(path))
        if stamp(path) != zip_anchor:
            raise RuntimeError('Retained ZIP changed while verifying provider digest: ' + str(path))
        with zipfile.ZipFile(path) as archive:
            manifest_raw = archive.read('manifest.json')
            manifest = json.loads(manifest_raw)
            included, omitted = 0, []
            for info in archive.infolist():
                safe_name(info.filename)
                if info.is_dir() or pathlib.PurePosixPath(info.filename).suffix not in TEXT_SUFFIXES:
                    continue
                if info.filename == 'manifest.json':
                    expected, size = sha(manifest_raw), len(manifest_raw)
                else:
                    row = manifest['files'][info.filename]
                    expected, size = row['sha256'], row['bytes']
                if not isinstance(expected, str) or not re.fullmatch('[0-9a-f]{64}', expected):
                    raise RuntimeError('Invalid ZIP member SHA256: ' + info.filename)
                if type(size) is not int or size < 0:
                    raise RuntimeError('Invalid ZIP member size: ' + info.filename)
                if size != info.file_size:
                    raise RuntimeError('ZIP member length mismatch: ' + info.filename)
                keep = run in full_runs
                if not keep:
                    member = pathlib.PurePosixPath(info.filename)
                    keep = len(member.parts) == 1 or member.suffix in {'.log', '.lean', '.py', '.toml', '.yml', '.yaml'}
                    keep = keep or info.filename in {
                        'ci-bootstrap/provenance.json',
                        'ci-bootstrap/source-config-before.json',
                        'ci-bootstrap/source-config-after.json',
                        'ci-bootstrap/external-targets.json',
                        'ci-bootstrap/missing-external-parts.json'}
                    if info.filename.startswith('receipts/') and member.suffix == '.json':
                        receipt_raw = archive.read(info.filename)
                        if sha(receipt_raw) != expected or len(receipt_raw) != size:
                            raise RuntimeError('Historical receipt hash mismatch: ' + info.filename)
                        receipt = json.loads(receipt_raw)
                        keep = receipt.get('module') in targets or receipt.get('exit_code') != 0
                if not keep:
                    omitted.append({'path': info.filename, 'bytes': size, 'sha256': expected})
                    continue
                add('hosted/' + run + '/' + info.filename, path, 'zip', expected, size, info.filename, zip_anchor)
                included += 1
            zip_records.append({'run_id': run, 'artifact_id': artifact['id'], 'zip_sha256': expected_zip,
                'zip_bytes': artifact['size_in_bytes'], 'text_entries_included': included,
                'source_commit': manifest.get('source_commit'),
                'provider_candidate_complete': manifest.get('candidate_complete'),
                'text_selection': 'full-text' if run in full_runs else 'historical-diagnostics-and-provenance',
                'text_entries_omitted': omitted,
                'binary_entries_omitted_from_text_archive': True})
        if stamp(path) != zip_anchor:
            raise RuntimeError('Retained ZIP changed while reading its manifest: ' + str(path))
    return sorted(entries.values(), key=lambda e: e['name']), targets, source_hashes, zip_records


class HashingReader:
    def __init__(self, stream):
        self.stream, self.digest, self.count = stream, hashlib.sha256(), 0

    def read(self, size=-1):
        raw = self.stream.read(size)
        self.digest.update(raw)
        self.count += len(raw)
        return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-commit', required=True)
    parser.add_argument('--full-hosted-run', action='append', default=[],
        help='Keep complete text for this retained run; repeat for final/current/required producer runs. Default: latest retained run.')
    parser.add_argument('--write', action='store_true', help='Stream the archive; default writes only a recipe/manifest plan')
    args = parser.parse_args()
    commit = subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', args.proof_commit + '^{commit}'], text=True).strip()
    entries, targets, source_hashes, hosted = collect(commit, args.full_hosted_run)
    folder = BUILD / 'critical-text-exports'
    folder.mkdir(exist_ok=True)
    identity = commit[:12] + '-' + str(time.time_ns())
    plan = {'schema': 'jain-critical-text-export-plan/v1', 'record_kind': 'raw-evidence-export-not-an-acceptance-certificate',
        'proof_source_commit': commit, 'targets': targets, 'source_sha256': source_hashes,
        'raw_bytes': sum(e['bytes'] for e in entries), 'entries': entries, 'hosted_packages': hosted,
        'namespace_rule': 'Local and every hosted run remain separate; strictness/exit status are preserved raw, never inferred.',
        'audit_rule': 'Actual audit source/log bytes are preserved; no counts or axiom rows are invented by this exporter.'}
    plan_path = folder / ('plan-' + identity + '.json')
    plan_path.write_text(json.dumps(plan, indent=2) + '\n')
    if not args.write:
        print(json.dumps({'plan': str(plan_path), 'entry_count': len(entries), 'raw_bytes': plan['raw_bytes'],
            'archive_written': False, 'acceptance_claim_created': False}, indent=2))
        return
    partial = folder / ('critical-text-' + identity + '.tar.xz.incomplete')
    final = folder / ('critical-text-' + identity + '.tar.xz')
    index = dict(plan)
    index['schema'] = 'jain-critical-text-export/v1'
    index['entries'] = []
    with contextlib.ExitStack() as stack:
        zipped = {path: stack.enter_context(zipfile.ZipFile(path))
            for path in sorted({e['path'] for e in entries if e['kind'] == 'zip'})}
        compressed = stack.enter_context(lzma.LZMAFile(partial, 'xb', filters=[{'id': lzma.FILTER_LZMA2, 'preset': 6, 'dict_size': 64 << 20}]))
        archive = stack.enter_context(tarfile.open(fileobj=compressed, mode='w|'))
        for entry in entries:
            path = pathlib.Path(entry['path'])
            if stamp(path) != entry['storage_fingerprint']:
                raise RuntimeError('Source changed after export planning: ' + str(path))
            opener = gzip.open(path, 'rb') if entry['kind'] == 'gzip' else (zipped[str(path)].open(entry['member']) if entry['kind'] == 'zip' else path.open('rb'))
            with opener as stream:
                reader = HashingReader(stream)
                info = tarfile.TarInfo(entry['name'])
                info.size, info.mode, info.mtime = entry['bytes'], 0o644, 0
                archive.addfile(info, reader)
                if reader.read(1) or reader.count != entry['bytes']:
                    raise RuntimeError('Exported length mismatch: ' + entry['name'])
                digest = reader.digest.hexdigest()
            if entry['expected_sha256'] is not None and digest != entry['expected_sha256']:
                raise RuntimeError('Exported content hash mismatch: ' + entry['name'])
            if stamp(path) != entry['storage_fingerprint']:
                raise RuntimeError('Source changed during export: ' + str(path))
            index['entries'].append({'path': entry['name'], 'bytes': entry['bytes'], 'sha256': digest,
                'source_kind': entry['kind'], 'source_locator': entry['path'], 'zip_member': entry['member']})
        raw = (json.dumps(index, indent=2) + '\n').encode()
        info = tarfile.TarInfo('EXPORT-MANIFEST.json')
        info.size, info.mode, info.mtime = len(raw), 0o644, 0
        archive.addfile(info, io.BytesIO(raw))
    partial.rename(final)
    result = {'schema': 'jain-critical-text-export-file/v1', 'record_kind': plan['record_kind'],
        'archive': str(final), 'archive_sha256': file_sha(final), 'archive_bytes': final.stat().st_size,
        'export_manifest_sha256': sha(raw), 'proof_source_commit': commit,
        'entry_count': len(entries), 'raw_bytes': plan['raw_bytes'], 'plan': str(plan_path),
        'acceptance_claim_created': False}
    sidecar = final.with_suffix(final.suffix + '.json')
    sidecar.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
