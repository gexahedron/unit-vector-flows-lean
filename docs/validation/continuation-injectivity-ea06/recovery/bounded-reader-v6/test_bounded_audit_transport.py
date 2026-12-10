"""Transport/parser tests only: no proof receipts or acceptance fixtures."""
from pathlib import Path
import gzip
import hashlib
import importlib.util
import io
import json
import tempfile
import time

ROOT = Path(__file__).parent
SOURCE = ROOT / 'verify_hosted_packet_v6.py'
EXPECTED = '4ecd4b4ae669c9070bc3690b25f05e924b2232dd9b066f1451c84bb047505e11'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == EXPECTED
spec = importlib.util.spec_from_file_location('ea06_v6_transport', SOURCE)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
checks = []


def check(name, action):
    action()
    checks.append(name)


class ShortReader(io.BytesIO):
    def __init__(self, data, step):
        super().__init__(data)
        self.step = step
        self.maximum_request = 0

    def read(self, size=-1):
        assert 0 <= size <= m.CHUNK
        self.maximum_request = max(self.maximum_request, size)
        return super().read(min(size, self.step))


class Sink:
    def __enter__(self):
        self.stream = io.BytesIO()
        return self

    def write(self, value):
        self.stream.write(value)

    def __exit__(self, typ, value, trace):
        self.result = self.stream.getvalue().decode('utf-8')


def parse(raw, step=65536):
    return m.parse_audit_object(ShortReader(raw, step), lambda key: Sink())


def rejects(raw, step=7):
    try:
        parse(raw, step)
    except (ValueError, UnicodeError):
        return
    raise AssertionError('invalid input was accepted: ' + repr(raw[:100]))


sample = 'Lean.Expr.forallE\n`x\\λ\t"雪" / 𝒫 😀\b\f\r\x00 ' + chr(0x10FFFF)
obj = {'full_type': sample, 'required_type': sample, 'definition_body': sample[::-1],
       'flag': True, 'metadata': [None, False, {'name': 'α', 'count': 3}], 'empty': ''}


def boundaries():
    count = 0
    for ascii_only in (True, False):
        raw = json.dumps(obj, ensure_ascii=ascii_only).encode()
        for step in range(1, 80):
            assert parse(raw, step) == json.loads(raw.decode())
            count += 1
    assert count == 158


check('158 short-read boundaries match standard json.loads including UTF-8 and surrogate pairs', boundaries)


def escapes():
    raw = b'{"full_type":"\\\"\\\\\\/\\b\\f\\n\\r\\t\\u0000\\u00e9\\ud83d\\ude00","required_type":null,"definition_body":""}'
    for step in range(1, 40):
        assert parse(raw, step) == json.loads(raw.decode())


check('all JSON escapes and empty/null fields match standard decoding at 39 boundaries', escapes)


for label, raw in [
    ('invalid escape', b'{"full_type":"\\x"}'),
    ('raw control byte', b'{"full_type":"a\x01b"}'),
    ('invalid UTF-8', b'{"full_type":"a\xff"}'),
    ('truncated UTF-8 before quote', b'{"full_type":"\xc3"}'),
    ('truncated UTF-8 before escape', b'{"full_type":"\xc3\\u00e9"}'),
    ('lone high surrogate', b'{"full_type":"\\ud800"}'),
    ('lone low surrogate', b'{"full_type":"\\udfff"}'),
    ('wrong surrogate pair', b'{"full_type":"\\ud800\\u0041"}'),
    ('invalid unicode hex', b'{"full_type":"\\u0x00"}'),
    ('unterminated string', b'{"full_type":"abc}'),
    ('missing member delimiter', b'{"full_type":"abc" "x":1}'),
    ('trailing data', b'{"full_type":"abc"} x'),
    ('duplicate key', b'{"full_type":"a","full_type":"b"}'),
    ('descriptor object spoof', b'{"full_type":{"gzip_path":"evil","bytes":1,"sha256":"x"}}'),
    ('non-string field number', b'{"definition_body":3}'),
    ('non-string field array', b'{"required_type":[]}'),
]:
    check(label + ' rejected', lambda raw=raw: rejects(raw))


def aggregate():
    raw = json.dumps({'first': 'x' * 600000, 'second': 'y' * 600000}).encode()
    rejects(raw, 65536)


check('aggregate small metadata exceeds 1 MiB and is rejected', aggregate)


def large_span():
    text = ('Lean.Expr.app α β\n' * 150000)
    raw = json.dumps({'full_type': text}, ensure_ascii=False).encode()
    assert parse(raw)['full_type'] == text


check('multi-megabyte field decodes through bounded read requests', large_span)


with tempfile.TemporaryDirectory(prefix='ea06-v6-transport-') as temp:
    files = m.PacketMembers(Path(temp) / 'spool')
    (files.root / 'audit-fields').mkdir()
    for label, text in [('left', sample.encode()), ('equal', sample.encode()), ('other', b'changed')]:
        with m.AuditByteSink(files, 'audit-fields/' + label + '.gz') as sink:
            for offset in range(0, len(text), 3):
                sink.write(text[offset:offset + 3])
        setattr(files, label, sink.result)
    check('decoded gzip stream equality is byte-exact', lambda: (
        (m.streamed_fields_equal(files, files.left, files.equal) is True) or (_ for _ in ()).throw(AssertionError())))
    check('different decoded streams reject equality', lambda: (
        (m.streamed_fields_equal(files, files.left, files.other) is False) or (_ for _ in ()).throw(AssertionError())))
    check('ordinary JSON object cannot spoof streamed descriptor', lambda: (
        (m.streamed_fields_equal(files, {'bytes': 1}, files.left) is False) or (_ for _ in ()).throw(AssertionError())))
    markers = (b'CONTINUATION_INJECTIVITY_AXIOMS ', b'CONTINUATION_INJECTIVITY_ORIGIN ', b'CONTINUATION_INJECTIVITY_SUMMARY ')
    payload = b'plain UTF-8 ' + 'α'.encode() + b'\n' + b'x' * (m.CHUNK - 10) + markers[0] + b'{"x":1}\n' + markers[1] + b'{"count":2}'
    files.add('test.log', len(payload), io.BytesIO(payload))
    rows = list(m.audit_raw_rows(files, 'test.log', markers))
    assert [r[0] for r in rows] == [2, 3]
    for (_, marker, descriptor), expected in zip(rows, [b'{"x":1}\n', b'{"count":2}']):
        with gzip.open(files.root / descriptor.gzip_path, 'rb') as inp:
            assert inp.read() == expected
        assert descriptor.sha256 == hashlib.sha256(expected).hexdigest()
    checks.append('marker split across read boundary and final unterminated line retain exact JSON suffixes')


def raw_scan_rejects(label, payload, cap=None):
    with tempfile.TemporaryDirectory(prefix='ea06-v6-negative-') as temp:
        files = m.PacketMembers(Path(temp) / 'spool')
        files.add(label, len(payload), io.BytesIO(payload))
        old = m.MAX_AUDIT_ROW_BYTES
        if cap is not None:
            m.MAX_AUDIT_ROW_BYTES = cap
        try:
            try:
                list(m.audit_raw_rows(files, label, markers))
            except (ValueError, UnicodeError):
                return
            raise AssertionError('invalid raw log admitted')
        finally:
            m.MAX_AUDIT_ROW_BYTES = old


check('ambiguous distinct markers reject', lambda: raw_scan_rejects('ambiguous', markers[0] + b'{} ' + markers[1] + b'{}\n'))
check('invalid UTF-8 in non-record line rejects', lambda: raw_scan_rejects('badutf', b'not a row\xff\n'))
check('finite raw row cap enforced during scan', lambda: raw_scan_rejects('cap', b'x' * 1000 + b'\n', 128))

report = {'schema': 'ea06-bounded-audit-reader-transport-tests/v1',
          'source_sha256': EXPECTED, 'checks': checks, 'passed': len(checks),
          'proof_or_packet_acceptance': False,
          'scope': 'Small transport and JSON decoding fixtures only; no compiler or fabricated proof receipts'}
(ROOT / 'bounded-audit-transport-test-report.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'passed': len(checks), 'source_sha256': EXPECTED, 'acceptance': False}))
