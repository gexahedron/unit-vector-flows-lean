#!/usr/bin/env python3
"""Small real-byte fixtures; no baseline build and no accepted promotion."""
from pathlib import Path
import base64, hashlib, json, subprocess, tempfile
import refresh_baseline as refresh

HERE = Path(__file__).parent

def sha(b):
    return hashlib.sha256(b).hexdigest()

def git_blob(b):
    # Independent Git implementation, read-only (no --write).
    return subprocess.run(['git', 'hash-object', '--stdin'], input=b,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          check=True).stdout.decode('ascii').strip()

def main():
    protected = [
        Path('/tmp/trine_publication_mechanics_6e3577') / name
        for name in ['promote_one.py', 'actions.json', 'refresh_baseline.py']
    ] + [
        Path('/tmp/trine_blueprint_e097fe1_6e3577') / name
        for name in ['snapshot-provenance/materialization.json',
                     'snapshot-provenance/expected-git-blobs.json',
                     'blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
                     'blueprint/evidence/complete-source-audit.json',
                     'blueprint/frozen_layout.json']
    ] + [Path('/workspace/scratch/6e35771f3037/reviews/selection_review/publication-required-sources.json')]
    before = {str(p): sha(p.read_bytes()) for p in protected}
    cases = []
    fixture = b'header\r\n\x00\xff\xfe\x80binary\r\nlast\x00\r\n'
    expected = git_blob(fixture)
    transport = base64.b64encode(fixture).decode('ascii')
    with tempfile.TemporaryDirectory(prefix='trine-binary-payload-fixture-', dir='/tmp') as td:
        work = Path(td)
        for label, content in [('base64', transport),
                               ('github-wrapped-base64', '\r\n'.join(transport[i:i+8] for i in range(0, len(transport), 8)))]:
            row = dict(path='evidence/' + label + '.bin', encoding='base64', content=content)
            # This is the exact decoder and write_bytes path used by refresh.
            data = refresh.decode_verified_payload(row, expected)
            dest = refresh.path(work, row['path'])
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            assert dest.read_bytes() == fixture
            assert git_blob(dest.read_bytes()) == expected
            assert sha(dest.read_bytes()) == sha(fixture)
            cases.append(dict(case=label, result='PASS', bytes=len(fixture),
                              gitBlobSha=expected, sha256=sha(fixture)))
        legacy = 'Greek δ\r\nNUL \0 and final CRLF\r\n'
        legacy_bytes = legacy.encode('utf-8')
        row = dict(path='evidence/legacy.txt', content=legacy)
        data = refresh.decode_verified_payload(row, git_blob(legacy_bytes))
        dest = refresh.path(work, row['path'])
        dest.write_bytes(data)
        assert dest.read_bytes() == legacy_bytes
        cases.append(dict(case='legacy-default-utf8-unchanged', result='PASS',
                          bytes=len(legacy_bytes), sha256=sha(legacy_bytes)))
        dest = work / 'evidence/existing.bin'
        sentinel = b'preserve this original file\r\n\x00\xff'
        dest.write_bytes(sentinel)
        row = dict(path='evidence/existing.bin', encoding='base64', content=transport)
        rejected = False
        try:
            data = refresh.decode_verified_payload(row, git_blob(b''))
            dest.write_bytes(data)
        except ValueError as error:
            rejected = 'Git blob mismatch' in str(error)
        assert rejected and dest.read_bytes() == sentinel
        cases.append(dict(case='mismatched-blob-rejected-before-write', result='PASS',
                          existingDestinationPreserved=True))
    after = {str(p): sha(p.read_bytes()) for p in protected}
    assert before == after
    result = dict(schema='trine-binary-materializer-fixtures/v1', passed=len(cases),
                  scope='Binary/legacy payload bytes and mismatched-blob rejection only. No baseline build, action status change, or accepted promotion.',
                  cases=cases, protectedFilesUnchanged=after,
                  helperSha256=sha((HERE/'payload_bytes.py').read_bytes()),
                  refreshSha256=sha((HERE/'refresh_baseline.py').read_bytes()),
                  testSha256=sha(Path(__file__).read_bytes()))
    out = HERE / 'fixture-verification.json'
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps(dict(receipt=str(out), sha256=sha(out.read_bytes()),
                         passed=len(cases), scope=result['scope']), indent=2))

if __name__ == '__main__':
    main()
