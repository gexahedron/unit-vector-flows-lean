from pathlib import Path
import base64, contextlib, copy, hashlib, importlib.util, io, json, random, tarfile, tempfile, zipfile

root = Path('/home/agent/jain-ea06/gap-scout-drafts')
source = root / 'continuation_injectivity_ea06_export.py'
spec = importlib.util.spec_from_file_location('exporter_under_test', source)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
results = []
def passed(name): results.append({'check': name, 'result': 'passed'})
def reject(name, fn):
    try: fn()
    except (ValueError, UnicodeDecodeError): passed(name)
    else: raise AssertionError('Expected rejection: ' + name)

real_check = m.subprocess.check_output
def forbidden(*args, **kwargs): raise AssertionError('Unexpected subprocess/API execution')
m.subprocess.check_output = forbidden
reject('incomplete artifact pins fail before any subprocess or API call', m.exporter_identity)
reject('arbitrary read API route rejected before subprocess', lambda: m.gh_get('repos/x/y/git/refs'))
m.subprocess.check_output = real_check

calls = []
def fake_post(command, input):
    assert command == ['gh', 'api', '--method', 'POST', m.API + '/git/blobs', '--input', '-']
    data = base64.b64decode(json.loads(input)['content'], validate=True)
    calls.append(data)
    return json.dumps({'sha': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}).encode()
m.subprocess.check_output = fake_post
m.time.sleep = lambda _: None
row = m.put_git_blob(b'fixture bytes')
assert row['sha256'] == m.sha(b'fixture bytes') and row['bytes'] == len(b'fixture bytes')
passed('only the fixed Git blob POST route and exact content digest are used')
m.subprocess.check_output = lambda *args, **kwargs: b'{"sha":"0000000000000000000000000000000000000000"}'
reject('Git server blob ID mismatch rejected', lambda: m.put_git_blob(b'fixture bytes'))
m.subprocess.check_output = real_check

payloads = {
    'control/fixture.json': m.json_bytes({'fixture': True, 'unicode': 'alpha beta'}),
    'run/logs/fixture.log': ('ab∂😀\n' * 140000).encode('utf-8'),
    'run/strict/JainFirst/Fixture.olean': random.Random(73).randbytes(900000),
}
manifest = {'schema': 'continuation-injectivity-hosted-raw-evidence-ea06/v1',
    'proof_commit': m.PROOF, 'controller_commit': m.SOURCE_CONTROLLER,
    'action': m.ACTION, 'owned_roots': m.OWNED, 'audit_roots': [m.PREFIX + 'Audit'],
    'allowed_prerequisites': m.EXTRA, 'borrowed_dependency_bodies_included': False,
    'files': {name: {'bytes': len(data), 'sha256': m.sha(data)} for name, data in payloads.items()}}
manifest_raw = m.json_bytes(manifest)

def write_tar(path, rows):
    with tarfile.open(path, 'w:gz') as tar:
        for name, data, kind in rows:
            info = tarfile.TarInfo(name)
            if kind == 'file':
                info.size = len(data)
                tar.addfile(info, io.BytesIO(data))
            else:
                info.type = tarfile.SYMTYPE
                info.linkname = 'irrelevant'
                tar.addfile(info)

with tempfile.TemporaryDirectory(prefix='ea06-exporter-fixture-') as temp:
    temp = Path(temp)
    archive, outer = temp/'source.tar.gz', temp/'outer.zip'
    normal_rows = [('manifest.json', manifest_raw, 'file')] + [(n, d, 'file') for n,d in payloads.items()]
    write_tar(archive, normal_rows)
    with zipfile.ZipFile(outer, 'w') as zipped:
        zipped.writestr('packet/evidence.tar.gz', archive.read_bytes())
        zipped.writestr('packet/evidence.sha256', m.file_sha(archive) + '  evidence.tar.gz\n')
        zipped.writestr('packet/manifest.json', manifest_raw)
    copied = temp/'copied.tar.gz'
    actual_manifest, transport = m.extract_packet(outer, copied)
    members, size = m.verify_packet(copied, actual_manifest)
    assert actual_manifest == manifest_raw and copied.read_bytes() == archive.read_bytes()
    assert set(members) == set(payloads) | {'manifest.json'}
    passed('complete valid ZIP and manifest-first raw tar accepted byte-for-byte')

    bad = temp/'bad-checksum.zip'
    with zipfile.ZipFile(bad, 'w') as zipped:
        zipped.writestr('packet/evidence.tar.gz', archive.read_bytes())
        zipped.writestr('packet/evidence.sha256', '0'*64 + '  evidence.tar.gz\n')
        zipped.writestr('packet/manifest.json', manifest_raw)
    reject('outer checksum mismatch rejected', lambda: m.extract_packet(bad, temp/'bad-copy.tar.gz'))

    bad = temp/'too-many.zip'
    with zipfile.ZipFile(bad, 'w') as zipped:
        for i in range(20001): zipped.writestr('entries/' + str(i), b'')
    reject('outer ZIP entry count bound enforced', lambda: m.extract_packet(bad, temp/'excess-copy.tar.gz'))

    for label, rows in [
        ('missing raw member rejected', normal_rows[:-1]),
        ('duplicate raw member rejected', normal_rows + [normal_rows[1]]),
        ('nonregular raw member rejected', normal_rows + [('symbolic', b'', 'symlink')]),
        ('traversal member rejected', normal_rows + [('../escape', b'no', 'file')]),
        ('changed raw member bytes rejected', [('manifest.json', manifest_raw, 'file')] + [(n, d+b'changed' if n.endswith('.log') else d, 'file') for n,d in payloads.items()]),
    ]:
        path = temp/(str(len(results)) + '.tar.gz')
        write_tar(path, rows)
        reject(label, lambda path=path: m.verify_packet(path, manifest_raw))
    reject('duplicate JSON manifest key rejected', lambda: m.parse(b'{"same":1,"same":2}'))

    captured = {}
    def fake_blob(data):
        git_sha = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        captured[git_sha] = data
        return {'git_blob': git_sha, 'sha256': m.sha(data), 'bytes': len(data)}
    m.put_git_blob = fake_blob
    out = temp/'export'; out.mkdir()
    with contextlib.redirect_stdout(io.StringIO()):
        m.export_blobs(copied, manifest_raw, members, transport, {'fixture.json': b'{"fixture":true}\n'}, {'fixture': True}, out)
    index = json.loads((out/'export-index.json').read_bytes())
    final = json.loads((out/'export-final.json').read_bytes())
    assert captured[final['git_blob']] == (out/'export-index.json').read_bytes()
    rebuilt = b''
    for part in index['archive']['parts']:
        stored = captured[part['git_blob']]
        decoded = base64.b64decode(b''.join(stored.splitlines()), validate=True)
        assert part['decoded_offset'] == len(rebuilt)
        assert len(decoded) == part['decoded_bytes'] <= m.BINARY_PART_BYTES
        assert m.sha(decoded) == part['decoded_sha256'] and m.sha(stored) == part['sha256']
        assert len(stored) < 1024**2
        rebuilt += decoded
    assert rebuilt == archive.read_bytes() and len(index['archive']['parts']) >= 3
    passed('multiple bounded archive parts reassemble exact original authenticated bytes')
    all_payloads = {**payloads, 'manifest.json': manifest_raw}
    for name, record in index['members'].items():
        if record['text_parts'] is None: continue
        rebuilt = b''
        for part in record['text_parts']:
            raw = captured[part['git_blob']]
            raw.decode('utf-8')
            assert len(raw) <= m.TEXT_PART_BYTES and part['offset'] == len(rebuilt)
            assert m.sha(raw) == part['sha256'] and len(raw) == part['bytes']
            rebuilt += raw
        assert rebuilt == all_payloads[name]
    assert len(index['members']['run/logs/fixture.log']['text_parts']) >= 3
    passed('multibyte UTF-8 parts preserve every byte across multiple codepoint boundaries')
    assert set(index['members']) == set(members)
    assert all(p.startswith(m.DESTINATION) for p in index['files'])
    assert index['acceptance'] == 'none' and not index['index_self_included']
    passed('final index covers all members and only fixed intended publication paths')
    wrong_transport = copy.deepcopy(transport)
    wrong_transport['packet/evidence.tar.gz']['sha256'] = '0'*64
    badout = temp/'bad-export'; badout.mkdir()
    with contextlib.redirect_stdout(io.StringIO()):
        reject('final partition rejects mismatch to original authenticated ZIP-member digest',
            lambda: m.export_blobs(copied, manifest_raw, members, wrong_transport, {}, {'fixture':True}, badout))
    assert not (badout/'export-final.json').exists()

report = {'schema': 'jain-ea06-exporter-pure-boundary-tests/v1',
    'helper_git_blob': '282afc4c97805e32fd52c097b65bf428fe4139de',
    'helper_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'workflow_git_blob': '73c2b041694db22819fb108784d72aea604da009',
    'workflow_sha256': hashlib.sha256((root/'continuation-injectivity-ea06-export.yml').read_bytes()).hexdigest(),
    'checks': results, 'external_api_calls': 0, 'lean_processes': 0,
    'acceptance': 'Python syntax and pure synthetic transport checks only; artifact pins remain incomplete'}
(root/'exporter-pure-checks.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
