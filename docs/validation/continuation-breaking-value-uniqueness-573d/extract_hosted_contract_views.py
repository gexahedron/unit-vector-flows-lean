#!/usr/bin/env python3
"""Extract complete readable contract views after hosted evidence verification.

The authenticated ZIP is read without modification. Full raw expressions and
all definition bodies remain in it. These views contain every public type,
the eleven contract bodies, the six data-field bodies and nine proof-field
bodies. They support an independent mathematical review; they do not confer
original-contract acceptance.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import tarfile
import zipfile

P = 'JainFirst.Unconditional.ContinuationBreakingValueUniqueness'
MARKER = b'CONTINUATION_VALUE_UNIQUENESS_'
LOG = 'run/logs/' + P + '.Audit.log'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha_bytes(value):
    return hashlib.sha256(value).hexdigest()


def sha_file(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def emit(stream, row, field, kind):
    value = row[field]
    fence = '`' * (1 + max([3] + [len(m.group()) for m in re.finditer(r'`+', value)]))
    stream.write('\n## ' + row['name'] + '\n\n')
    stream.write('Origin: ' + row['module'] + '. Kind: ' + kind + '.\n\n')
    stream.write(fence + 'lean\n' + value + '\n' + fence + '\n')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifact-zip', type=Path, required=True)
    p.add_argument('--verified-report', type=Path, required=True)
    p.add_argument('--output-dir', type=Path, required=True)
    args = p.parse_args()
    report = json.loads(args.verified_report.read_text())
    require(report['status'] == 'accepted-compiler-and-actual-audit-evidence', 'No accepted inventory/audit report')
    zip_sha = sha_file(args.artifact_zip)
    require(zip_sha == report['archive']['zip_sha256'], 'ZIP differs from the verified artifact')
    semantic = report['audit']['semantic_rows']
    expected = {
        'PUBLIC': {r['name']: r for r in semantic['public_types']},
        'DEFINITION': {r['name']: r for r in semantic['definition_bodies'] if r['contract'] or r['structure_field']},
        'PROJECTION_PROOF': {r['name']: r for r in semantic['projection_proofs']},
    }
    require(len(expected['DEFINITION']) == 17 and len(expected['PROJECTION_PROOF']) == 9,
            'Wrong reviewed contract/field inventory')
    args.output_dir.mkdir(parents=True, exist_ok=False)
    filenames = {'PUBLIC': 'readable-public-types.md', 'DEFINITION': 'readable-contract-bodies.md',
                 'PROJECTION_PROOF': 'readable-proof-field-bodies.md'}
    outputs = {key: (args.output_dir / value).open('w', encoding='utf-8') for key, value in filenames.items()}
    seen = {key: set() for key in expected}
    log_hash = hashlib.sha256()
    log_bytes = 0
    matched = 0
    source = report['provider']['integration_source_commit']
    try:
        for key, stream in outputs.items():
            stream.write('# Complete readable audit view: ' + key + '\n\n')
            stream.write('Checked integration commit: `' + source + '`.\n\n')
            stream.write('Authenticated input ZIP SHA-256: `' + zip_sha + '`.\n\n')
            stream.write('This view preserves the complete emitted readable expressions for this inventory. '
                         'The original ZIP retains the full raw expressions. '
                         'Original-contract acceptance requires a separate mathematical review.\n')
        with zipfile.ZipFile(args.artifact_zip) as zipped, zipped.open('evidence.tar.gz') as compressed:
            with tarfile.open(fileobj=compressed, mode='r|gz') as packed:
                for member in packed:
                    if member.name != LOG:
                        continue
                    require(member.isfile(), 'Audit payload is not a regular file')
                    matched += 1
                    stream = packed.extractfile(member)
                    require(stream is not None, 'Missing audit payload')
                    with stream:
                        for line in stream:
                            log_hash.update(line)
                            log_bytes += len(line)
                            if MARKER not in line:
                                continue
                            label, payload = line.split(MARKER, 1)[1].split(b' ', 1)
                            label = label.decode('ascii')
                            if label not in expected:
                                continue
                            row = json.loads(payload)
                            name = row['name']
                            if name not in expected[label]:
                                continue
                            require(name not in seen[label], 'Repeated readable inventory row')
                            ref = expected[label][name]
                            field = 'type' if label == 'PUBLIC' else 'body'
                            value = row[field].encode()
                            require(len(value) == ref[field + '_bytes']
                                    and sha_bytes(value) == ref[field + '_sha256'], 'Readable payload differs from verified row')
                            require(row['module'] == ref['module'], 'Row origin mismatch')
                            if label == 'PUBLIC':
                                require(row['kind'] == ref['kind'], 'Public row kind mismatch')
                                kind = row['kind']
                            else:
                                # The actual body-row schema omits a kind field.
                                # Its verified record tag determines this kind.
                                kind = 'definition' if label == 'DEFINITION' else 'theorem'
                            emit(outputs[label], row, field, kind)
                            seen[label].add(name)
    finally:
        for stream in outputs.values():
            stream.close()
    require(matched == 1, 'Missing/repeated complete audit log')
    require(log_hash.hexdigest() == report['complete_audit_log']['sha256']
            and log_bytes == report['complete_audit_log']['bytes'], 'Audit log differs from accepted evidence')
    require(all(seen[key] == set(expected[key]) for key in expected), 'Incomplete readable inventory')
    require(sha_file(args.artifact_zip) == zip_sha, 'Original ZIP changed during read-only extraction')
    receipt = {'status': 'complete-readable-extraction-only',
               'original_contract_accepted': False, 'source_commit': source,
               'verified_report_sha256': sha_file(args.verified_report), 'input_zip_sha256': zip_sha,
               'audit_log_sha256': log_hash.hexdigest(), 'audit_log_bytes': log_bytes,
               'inventories': {key: sorted(names) for key, names in seen.items()},
               'views': {name: {'sha256': sha_file(args.output_dir / name),
                                'bytes': (args.output_dir / name).stat().st_size} for name in filenames.values()},
               'raw_expression_retention': 'Complete original authenticated ZIP retained without modification.'}
    path = args.output_dir / 'extraction-receipt.json'
    path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': receipt['status'], 'counts': {k: len(v) for k, v in seen.items()},
                      'receipt': str(path)}, indent=2))


if __name__ == '__main__':
    main()
