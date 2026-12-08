"""Independent standard-tar packet integrity and native-record coherence check.

This never executes an archived helper or Lean. It verifies actual stored bytes
and their relation to the independently reviewed native results; mathematical
acceptance remains a separate judgment. --review-root binds the first review to
its live already-verified records; --repo also checks published source blobs.
"""
import argparse
import hashlib
import json
import os
import pathlib
import stat
import subprocess
import tarfile
import tempfile

PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
APPROVED = ('owned-root-review.json', 'audit-execution-review.json',
            'inherited-body-review.json', 'external-body-review.json',
            'final-dependency-continuity.json')


def parse(raw):
    def pairs(xs):
        out = {}
        for key, value in xs:
            assert key not in out, ('duplicate JSON key', key)
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=pairs)


def safe(name):
    p = pathlib.PurePosixPath(name)
    assert name and '\\' not in name and '\0' not in name
    assert not p.is_absolute() and '..' not in p.parts and str(p) == name
    return name


def identity(p):
    p = pathlib.Path(p)
    before = p.stat()
    h, g = hashlib.sha256(), hashlib.sha1(b'blob ' + str(before.st_size).encode() + b'\0')
    size = 0
    with p.open('rb') as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk); g.update(chunk); size += len(chunk)
    after = p.stat()
    assert (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
    assert size == before.st_size
    return {'bytes': size, 'sha256': h.hexdigest(), 'gitBlobSha1': g.hexdigest()}


p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--packet', type=pathlib.Path, required=True)
p.add_argument('--commit', required=True)
p.add_argument('--repo', type=pathlib.Path)
p.add_argument('--review-root', type=pathlib.Path)
p.add_argument('--output', type=pathlib.Path, required=True)
a = p.parse_args()
root = a.packet.resolve()
outer = {name: identity(root / name) for name in ('index.json', 'manifest.json', 'README.md', 'evidence_archive.py')}
index = parse((root / 'index.json').read_bytes())
manifest = parse((root / 'manifest.json').read_bytes())
assert index['schema'] == 'actual-continuation-endpoint-byte-evidence/v1'
assert manifest['schema'] == 'actual-continuation-endpoint-build-certificate/v1'
assert index['part_bytes'] == 4 * 1024 * 1024
assert manifest['proofSourceCommit'] == index['context']['proof_source_commit'] == a.commit
assert manifest['proofSourceTree'] == index['context']['proof_source_tree']
assert manifest['archive']['index'] == {'path': 'index.json', 'bytes': outer['index.json']['bytes'], 'sha256': outer['index.json']['sha256']}
assert manifest['archive']['compressedPayload'] == index['payload']
assert manifest['archive']['parts'] == index['parts']
assert manifest['storageVerifier'] == index['verifier']
assert index['verifier'] == {'path': 'evidence_archive.py', 'bytes': outer['evidence_archive.py']['bytes'], 'sha256': outer['evidence_archive.py']['sha256']}
entries = index['entries']
for name in entries:
    safe(name)
assert sum(row['bytes'] for row in entries.values()) == index['uncompressed_file_bytes'] <= 1024**3
assert manifest['archive']['files'] == len(entries)
assert manifest['archive']['uncompressedFileBytes'] == index['uncompressed_file_bytes']

kept = {}
observed = {}
small_reviews = {'review/owned-root-review.json', 'review/audit-execution-review.json',
                 'review/checkpoint-index.json', 'review/dependency-byte-review-index.json',
                 'review/caps-executable-review-index.json'}
with tempfile.TemporaryFile() as joined:
    combined, total = hashlib.sha256(), 0
    for i, part in enumerate(index['parts']):
        name = safe(part['path'])
        assert name == f'payload.parts/part-{i:04d}'
        path = root / name
        assert path.is_file() and not path.is_symlink()
        before = path.stat()
        assert stat.S_ISREG(before.st_mode)
        assert 0 < before.st_size == part['bytes'] <= index['part_bytes']
        if i < len(index['parts']) - 1:
            assert before.st_size == index['part_bytes']
        h, g, n = hashlib.sha256(), hashlib.sha1(b'blob ' + str(before.st_size).encode() + b'\0'), 0
        with path.open('rb') as f:
            while chunk := f.read(1024 * 1024):
                h.update(chunk); g.update(chunk); combined.update(chunk); joined.write(chunk)
                n += len(chunk); total += len(chunk)
        assert n == part['bytes'] and h.hexdigest() == part['sha256']
        after = path.stat()
        assert (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
        outer[name] = {'bytes': n, 'sha256': h.hexdigest(), 'gitBlobSha1': g.hexdigest()}
    assert {'bytes': total, 'sha256': combined.hexdigest()} == index['payload']
    joined.seek(0)
    with tarfile.open(fileobj=joined, mode='r|gz') as archive:
        for member in archive:
            name = safe(member.name)
            assert member.isfile() and name in entries and name not in observed
            want = entries[name]
            assert member.size == want['bytes']
            keep = (name.startswith(('fresh/receipts/', 'fresh/runs/', 'fresh/logs/', 'proof-source/', 'ci/lean/contributions/', 'audit/'))
                    or name in small_reviews or name == 'provenance/final-source-binding.json')
            chunks, h, count = [], hashlib.sha256(), 0
            with archive.extractfile(member) as f:
                while chunk := f.read(1024 * 1024):
                    h.update(chunk); count += len(chunk)
                    if keep:
                        chunks.append(chunk)
            actual = {'bytes': count, 'sha256': h.hexdigest()}
            assert actual == want, ('archive content mismatch', name)
            observed[name] = actual
            if keep:
                kept[name] = b''.join(chunks)
assert set(observed) == set(entries)
assert sum(row['bytes'] for row in observed.values()) == index['uncompressed_file_bytes']

owned = parse(kept['review/owned-root-review.json'])
audits = parse(kept['review/audit-execution-review.json'])
assert owned['status'] == 'passed-all-owned-roots' and owned['checked_roots'] == 13
assert not owned['errors'] and not owned['pending']
assert audits['status'] == 'passed-both-exhaustive-audits'
assert audits['required_public_heads'] == 78 and audits['actual_origin_declarations'] == 384
assert owned['source_commit'] == audits['source_commit'] == a.commit
assert owned['source_tree'] == audits['source_tree'] == manifest['proofSourceTree']
assert audits['owned_root_review_sha256'] == observed['review/owned-root-review.json']['sha256']
assert set(audits['allowed_axioms']) == ALLOWED
approved_bindings = {}
for name in APPROVED:
    archived = observed['review/' + name]
    if a.review_root:
        actual = identity(a.review_root / name)
        assert archived == {k: actual[k] for k in ('bytes', 'sha256')}, ('approved review changed in packet', name)
    approved_bindings[name] = archived
for name in ('checkpoint-index.json', 'dependency-byte-review-index.json', 'caps-executable-review-index.json'):
    recorded = parse(kept['review/' + name])
    for path, want in recorded['files'].items():
        got = observed['review/' + path]
        assert got['sha256'] == (want['sha256'] if isinstance(want, dict) else want), (name, path)
        if isinstance(want, dict) and 'bytes' in want:
            assert got['bytes'] == want['bytes']

context = index['context']
assert parse(kept['provenance/final-source-binding.json']) == context
roots = set(owned['roots'])
assert roots == set(manifest['freshRoots']) == set(context['owned_source_sha256'])
assert len(roots) == 13
assert context['fresh_scope'] == {'implementation_roots': 11, 'audit_roots': 2, 'output_parts': 78}
assert manifest['freshCounts'] == context['fresh_scope']
contribution_roots = set()
for action, spec in owned['manifests'].items():
    raw = kept[spec['path']]
    assert hashlib.sha256(raw).hexdigest() == spec['sha256']
    archived_spec = parse(raw)
    assert archived_spec == {k: spec[k] for k in ('action', 'roots', 'audits')}
    contribution_roots |= set(spec['roots'] + spec['audits'])
assert contribution_roots == roots
for module in sorted(roots):
    relative = module.replace('.', '/')
    source_name = 'proof-source/' + relative + '.lean'
    source_hash = observed[source_name]['sha256']
    pub = parse(kept['fresh/receipts/' + module + '.json'])
    native = pub['strict_record']
    run_prefix = 'fresh/runs/' + module + '/'
    strict = parse(kept[run_prefix + 'strict-results.json'])
    plan = parse(kept[run_prefix + 'plan.json'])
    snapshot = parse(kept[run_prefix + 'six-part-inputs.json'])
    before = parse(kept[run_prefix + 'six-part-inputs-before.json'])
    cert = manifest['freshRoots'][module]
    assert strict['records'] == [native]
    assert native['module'] == module and native['status'] == 'passed' and native['exit_code'] == 0
    assert native['inputs_stable'] is True and native['command'] == native['compiler_command']
    assert '-DwarningAsError=true' in native['command'] and '-j1' in native['command']
    assert source_hash == pub['source_sha256'] == native['source_sha256'] == owned['roots'][module]['source_sha256'] == context['owned_source_sha256'][module] == cert['sourceSha256']
    assert native['compiler_sha256'] == owned['compiler_sha256'] == cert['compilerSha256']
    assert cert['strictCommand'] == native['compiler_command'] and cert['exitCode'] == 0
    assert plan['roots'] == [module] and plan['source_sha256'] == {module: source_hash}
    assert cert['historicalPlanSourceCommit'] == plan['source_commit']
    assert snapshot['before'] == snapshot['after'] == before['before'] == cert['sourceAndConfigAndSixPartDirectInputs']
    assert snapshot['stable'] and snapshot['captured_before_native_strict'] and snapshot['native_driver_exit_code'] == 0
    assert cert['inputsStable'] is True
    assert observed[run_prefix + 'strict-results.json']['sha256'] == pub['strict_result_sha256'] == owned['roots'][module]['strict_result_sha256']
    assert observed['fresh/logs/' + module + '.log']['sha256'] == native['log_sha256'] == owned['roots'][module]['log_sha256']
    for suffix in PARTS:
        output = 'fresh/artifacts/' + relative + suffix
        digest = native['outputs_sha256']['strict/' + relative + suffix]
        assert observed[output]['sha256'] == digest
        assert cert['outputs'][suffix] == dict(observed[output], archive_path=output)
        published = [h for p, h in pub['artifacts'].items() if p.endswith('/' + relative + suffix)]
        assert published == [digest]
    for key in ('rawStrictReceipt', 'rawPlan', 'rawCompilerLog', 'rawInputSnapshot'):
        item = cert[key]
        assert {k: item[k] for k in ('bytes', 'sha256')} == observed[item['archive_path']]
    if a.repo:
        raw = subprocess.check_output(['git', 'show', a.commit + ':' + relative + '.lean'], cwd=a.repo)
        assert hashlib.sha256(raw).hexdigest() == source_hash

for action, expected in audits['actions'].items():
    module = expected['audit_module']
    marker = 'ACTUAL_CONTINUATION_ENDPOINT_' + action.upper() + '_'
    rows = {kind: [] for kind in ('PUBLIC', 'AXIOMS', 'ORIGIN', 'TOTAL')}
    for line in kept['fresh/logs/' + module + '.log'].decode().splitlines():
        if marker in line:
            tail = line[line.index(marker) + len(marker):]
            kind, raw = tail.split(' ', 1)
            assert kind in rows
            rows[kind].append(parse(raw))
    assert len(rows['PUBLIC']) == expected['required_public_heads']
    assert len(rows['AXIOMS']) == expected['actual_origin_declarations']
    assert {row['name']: row for row in rows['PUBLIC']} == expected['public_rows']
    assert {row['name']: row for row in rows['AXIOMS']} == expected['actual_origin_recursive_axiom_rows']
    assert {row['module']: row for row in rows['ORIGIN']} == expected['origins']
    assert rows['TOTAL'] == [expected['summary']]
    for kind in rows:
        assert parse(kept['audit/' + action + '/' + kind.lower() + '.json']) == rows[kind]
    assert all(set(row['axioms']) <= ALLOWED for row in rows['AXIOMS'])
assert manifest['auditSummary']['requiredPublicHeads'] == audits['required_public_heads']
assert manifest['auditSummary']['actualOriginDeclarations'] == audits['actual_origin_declarations']
assert manifest['auditSummary']['actions'] == {k: v['summary'] for k, v in audits['actions'].items()}
assert set(manifest['auditSummary']['allowedAxioms']) == ALLOWED

result = {
    'scope': 'Independent actual-byte verification of every stored part and tar entry, readable certificate/source/receipt/output coherence, exact preserved approved-review bytes, and exact raw executed-audit transcript/readback equality. No archived helper or Lean was executed.',
    'status': 'passed', 'proofSourceCommit': a.commit, 'proofSourceTree': manifest['proofSourceTree'],
    'observedStagingPath': str(root), 'outerFiles': outer,
    'payload': index['payload'], 'partCount': len(index['parts']),
    'verifiedArchiveFiles': len(observed), 'uncompressedFileBytes': index['uncompressed_file_bytes'],
    'freshRoots': 13, 'freshOutputParts': 78, 'requiredPublicHeads': 78,
    'actualOriginDeclarations': 384, 'approvedReviewBindings': approved_bindings,
    'allArchivedSourceHashesMatchedPublishedGitBlobs': bool(a.repo),
    'historicalReviewIndicesCompleteAndUnchanged': True,
    'rawAuditRowsEqualIndependentReviewAndReadbacks': True,
    'reviewerScriptSha256': identity(__file__)['sha256'],
}
a.output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'outerFiles'}, indent=2))
