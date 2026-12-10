#!/usr/bin/env python3
"""Independent complete raw-packet reconciliation (v6, bounded decoded Audit fields).

Derived from immutable reviewed v4 SHA256
e27868371c6cffa665b18ab2629dae3181b112d99c4270884c132364c24e49df.
All source, runtime, donor, native, fresh, import and exhaustive Audit predicates
are retained. Actual raw bytes are hashed and compressed locally while streaming;
each actual Audit JSON row is checked before its large type/body text is replaced
by small counting metadata. Every original raw row is retained losslessly.
The finite transport bounds match reviewed controller6c8aa9a, run48474703915,
attempt2, proof464. Independent GitHub authority and actual bytes are required.
No mathematical acceptance is granted by this verifier.
"""
from __future__ import annotations

import argparse
import codecs
import contextlib
import hashlib
import gzip
from collections.abc import Mapping
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import zipfile

PROOF = "464dd537240853d278e3bb76c383ebbff0ecc14e"
CONTROLLER = "6c8aa9aa9fa9ab6875ca314c1234461663f23892"
RUN = 48474703915  # Exact independently observed packaging retry.
ATTEMPT = 2
PREFIX = "JainFirst.Unconditional.ContinuationInjectivity."
ACTION = "continuation-maps--breaking-injectivity"
OWNED = sorted(PREFIX + n for n in (
    "Alignment", "RetainedAlignment", "PhysicalMaps", "Injectivity",
    "ManifoldShiftIntegral", "PhaseKernel", "ReferenceDerivative", "KernelPhase",
    "SameReference", "RetainedInjectivity", "RetainedFamilies", "Paper", "Audit"))
EXTRA = sorted((
    "JainFirst.Analysis.SmoothBoundedObservationIntegral",
    "JainFirst.Floer.StripFiniteWindowSeparation",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesAmbient",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesGraph",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical",
    "JainFirst.Unconditional.ContinuationJets.Displacement",
    "JainFirst.Unconditional.Gluing.StripTranslationContinuity"))
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
BASELINE_ROOT = "JainFirst.Unconditional.ContinuationBreakingFrames.Paper"
EXTERNAL_ROOTS = sorted((
    "Mathlib.Analysis.Calculus.ContDiff.Operations",
    "Mathlib.MeasureTheory.Function.Holder",
    "Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving",
    "Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions",
    "Mathlib.MeasureTheory.Integral.Bochner.Basic",
    "Mathlib.MeasureTheory.Integral.Bochner.L1",
    "Mathlib.Topology.ContinuousMap.Bounded.Normed",
    "TauCeti.Geometry.Manifold.ContMDiff.MFDeriv",
    "TauCeti.Geometry.Manifold.ContMDiffMap.Extension",
    "TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective"))
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
RUNTIME = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
ABI = "46bc52e7df9951794fac271d46a5013a"
HELPER = "tools/lean/continuation_injectivity_ea06_hosted.py"
BASE_WORKFLOW = ".github/workflows/continuation-injectivity-ea06.yml"
STAGED_HELPER = "tools/lean/continuation_injectivity_ea06_staged.py"
WORKFLOW = ".github/workflows/continuation-injectivity-ea06-staged.yml"
# The frozen base records exactly these two controller files.
CONTROLLER_HASHES = {
    HELPER: "61281c98fe162e45b83f6851d911f28994a76acff3501f7bc2af39c66a427810",
    BASE_WORKFLOW: "1239ecdfadbe6a74aceb1c271eea007901e370b5850189ee95bf1ad9b9405392"}
# Bind independently reviewed, actually activated source bytes; never infer pins
# from the packet under examination. Until then this draft refuses every packet.
STAGED_CONTROLLER_HASHES = {
    STAGED_HELPER: "4f6ae5b3d97b0cc9a6b5e23e12e067a0cebd396b7b9f021ca3afdc19906f0159",
    WORKFLOW: "c8483341e7fe5f5440c423df095f0631506076289454d4dd3e140577315854cd"}
ALL_CONTROLLER_HASHES = {**CONTROLLER_HASHES, **STAGED_CONTROLLER_HASHES}
CONTROLS = {
    "AGENTS.md": "403ef4f2862ac2d094e7c4c25f04362bfad9e77d5cf5fd17ffbbfd17b814defc",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28"}
MANIFEST = "ci/lean/contributions/continuation-injectivity-ea06.json"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_path(module):
    require(MODULE.fullmatch(module), "Invalid project module " + module)
    return module.replace(".", "/") + ".lean"


def literal_imports(text):
    """Read only Lean's module/prelude/import header; one module per import.

    The optional public/meta/import-all grammar was independently checked
    against Lean v4.36.0 src/Lean/Parser/Module.lean. Header whitespace can
    include nested block comments and line comments.
    """
    pos = 0

    def token():
        nonlocal pos
        while True:
            while pos < len(text) and text[pos].isspace():
                pos += 1
            if text.startswith("--", pos):
                end = text.find("\n", pos)
                pos = len(text) if end < 0 else end + 1
                continue
            if text.startswith("/-", pos):
                pos += 2
                depth = 1
                while depth:
                    require(pos < len(text), "Unterminated Lean header comment")
                    if text.startswith("/-", pos):
                        depth += 1
                        pos += 2
                    elif text.startswith("-/", pos):
                        depth -= 1
                        pos += 2
                    else:
                        pos += 1
                continue
            match = re.match(r"[A-Za-z_][A-Za-z_0-9'.]*", text[pos:])
            if match is None:
                return None
            pos += len(match.group())
            return match.group()

    current = token()
    if current == "module":
        current = token()
    if current == "prelude":
        current = token()
    result = []
    while current is not None:
        if current == "public":
            current = token()
        if current == "meta":
            current = token()
        if current != "import":
            break
        current = token()
        if current == "all":
            current = token()
        require(current is not None, "Missing Lean import module")
        result.append(current)
        current = token()
    return sorted(set(result))


def git_blobs(repo, paths):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1")
    process = subprocess.Popen(
        ["git", "--no-optional-locks", "-C", str(repo), "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    result = {}
    try:
        for path in sorted(set(paths)):
            process.stdin.write((PROOF + ":" + path + "\n").encode())
            process.stdin.flush()
            header = process.stdout.readline().decode().split()
            require(len(header) == 3 and header[1] == "blob", "Missing pinned Git blob " + path)
            size = int(header[2])
            require(size <= 16 * 1024**2, "Unexpectedly large pinned source")
            data = process.stdout.read(size)
            require(len(data) == size and process.stdout.read(1) == b"\n", "Truncated Git blob")
            require(hashlib.sha1(b"blob " + str(size).encode() + b"\0" + data).hexdigest() == header[0],
                    "Git object hash mismatch")
            result[path] = {"sha256": digest(data), "git_blob": header[0]}
            if path.startswith("JainFirst") and path.endswith(".lean"):
                result[path]["literal_imports"] = literal_imports(data.decode())
    finally:
        process.stdin.close()
        process.stdout.close()
        error = process.stderr.read()
        code = process.wait()
    require(code == 0, "Read-only Git source lookup failed: " + error.decode(errors="replace"))
    return result


MAX_RAW_BYTES = 8 * 1024**3
MAX_MANIFEST_BYTES = 16 * 1024**2
MAX_ARCHIVE_BYTES = 2 * 1024**3
MAX_OUTER_BYTES = MAX_ARCHIVE_BYTES + MAX_MANIFEST_BYTES + 1024**2
MAX_MATERIALIZED_MEMBER_BYTES = 1024**3
MAX_AUDIT_ROW_BYTES = 512 * 1024**2
MAX_LOCAL_SPOOL_BYTES = 3 * 1024**3


def stream_digest(stream):
    h = hashlib.sha256()
    count = 0
    while True:
        block = stream.read(1024 * 1024)
        if not block:
            break
        h.update(block)
        count += len(block)
    return h.hexdigest(), count


def file_digest(path):
    with path.open("rb") as stream:
        return stream_digest(stream)[0]


class SpoolBudgetWriter:
    """Bound actual local compressed writes; does not change packet scope."""
    def __init__(self, stream, owner):
        self.stream, self.owner = stream, owner
        self.name = stream.name

    def write(self, data):
        require(self.owner.compressed_bytes + len(data) <= MAX_LOCAL_SPOOL_BYTES,
                "Local compressed review spool exceeds its finite bound")
        written = self.stream.write(data)
        self.owner.compressed_bytes += written
        return written

    def tell(self):
        return self.stream.tell()

    def flush(self):
        return self.stream.flush()


class PacketMembers(Mapping):
    """Hash every actual member while retaining lossless compressed local bytes."""
    def __init__(self, root):
        self.root = root
        root.mkdir(mode=0o700, parents=True, exist_ok=False)
        (root / "members").mkdir()
        (root / "audit-records").mkdir()
        self.records = {}
        self.compressed_bytes = 0
        self.audit_records = []

    def __len__(self):
        return len(self.records)

    def __iter__(self):
        return iter(self.records)

    def __contains__(self, name):
        return name in self.records

    def __getitem__(self, name):
        row = self.records[name]
        require(row["bytes"] <= MAX_MATERIALIZED_MEMBER_BYTES,
                "Member requires a dedicated streaming reader: " + name)
        with self.open(name) as stream:
            raw = stream.read()
        require(len(raw) == row["bytes"] and digest(raw) == row["sha256"],
                "Lossless local member spool changed: " + name)
        return raw

    def open(self, name):
        return gzip.open(self.root / self.records[name]["gzip_path"], "rb")

    def sha(self, name):
        return self.records[name]["sha256"]

    def byte_count(self, name):
        return self.records[name]["bytes"]

    def inventory(self, name):
        return {key: self.records[name][key] for key in ("bytes", "sha256")}

    def add(self, name, size, source):
        require(name not in self.records, "Duplicate raw member")
        relative = "members/" + str(len(self.records)).zfill(6) + ".gz"
        path = self.root / relative
        h = hashlib.sha256()
        count = 0
        with path.open("xb") as raw_output:
            bounded = SpoolBudgetWriter(raw_output, self)
            with gzip.GzipFile(fileobj=bounded, mode="wb", compresslevel=1, mtime=0) as output:
                while count < size:
                    block = source.read(min(1024 * 1024, size - count))
                    require(bool(block), "Truncated raw tar member: " + name)
                    h.update(block)
                    count += len(block)
                    output.write(block)
                require(source.read(1) == b"", "Raw member length differs: " + name)
        self.records[name] = {"bytes": count, "sha256": h.hexdigest(),
                              "gzip_path": relative}

    def save_audit_record(self, raw, row, line_number):
        record = {"name": row["name"], "module": row["module"],
                  "kind": row["kind"], "line": line_number,
                  "required_public": row["required_public"],
                  "raw_json_bytes": raw.bytes, "raw_json_sha256": raw.sha256,
                  "gzip_path": raw.gzip_path}
        for key in ("full_type", "required_type", "definition_body"):
            field = row.get(key)
            record[key + "_bytes"] = field.bytes if isinstance(field, StreamedAuditField) else None
            record[key + "_sha256"] = field.sha256 if isinstance(field, StreamedAuditField) else None
            record[key + "_gzip_path"] = field.gzip_path if isinstance(field, StreamedAuditField) else None
        self.audit_records.append(record)


CHUNK = 65536
SMALL_LIMIT = 1024 * 1024
SPECIAL = re.compile(rb'["\\\x00-\x1f]')
ESCAPES = {ord('"'): b'"', ord('\\'): b'\\', ord('/'): b'/',
           ord('b'): b'\b', ord('f'): b'\f', ord('n'): b'\n',
           ord('r'): b'\r', ord('t'): b'\t'}
HEX = frozenset(b'0123456789abcdefABCDEF')


class BoundedJSONReader:
    def __init__(self, stream):
        self.stream = stream
        self.buffer = b''
        self.position = 0
        self.small_bytes = 0

    def fill(self):
        if self.position == len(self.buffer):
            self.buffer = self.stream.read(CHUNK)
            self.position = 0
        return self.position < len(self.buffer)

    def peek(self):
        return self.buffer[self.position] if self.fill() else None

    def take(self, count):
        out = bytearray()
        while count:
            if not self.fill():
                raise ValueError('truncated Audit JSON')
            n = min(count, len(self.buffer) - self.position)
            out.extend(self.buffer[self.position:self.position + n])
            self.position += n
            count -= n
        return bytes(out)

    def expect(self, expected):
        if self.take(len(expected)) != expected:
            raise ValueError('unexpected Audit JSON token')

    def whitespace(self):
        while self.peek() in (9, 10, 13, 32):
            self.position += 1

    def string(self, sink):
        self.expect(b'"')
        decoder = codecs.getincrementaldecoder('utf-8')('strict')

        def emit(data):
            decoder.decode(data, final=False)
            sink.write(data)

        while True:
            if not self.fill():
                raise ValueError('unterminated Audit JSON string')
            match = SPECIAL.search(self.buffer, self.position)
            end = match.start() if match else len(self.buffer)
            if end > self.position:
                emit(self.buffer[self.position:end])
                self.position = end
            if match is None:
                continue
            special = self.take(1)[0]
            if special == ord('"'):
                decoder.decode(b'', final=True)
                return
            if special != ord('\\'):
                raise ValueError('unescaped control byte in Audit JSON string')
            escape = self.take(1)[0]
            if escape in ESCAPES:
                emit(ESCAPES[escape])
                continue
            if escape != ord('u'):
                raise ValueError('invalid Audit JSON escape')
            digits = self.take(4)
            if any(x not in HEX for x in digits):
                raise ValueError('invalid Audit JSON Unicode escape')
            codepoint = int(digits, 16)
            if 0xD800 <= codepoint <= 0xDBFF:
                self.expect(b'\\u')
                low_digits = self.take(4)
                if any(x not in HEX for x in low_digits):
                    raise ValueError('invalid Audit JSON low-surrogate escape')
                low = int(low_digits, 16)
                if not 0xDC00 <= low <= 0xDFFF:
                    raise ValueError('unpaired Audit JSON high surrogate')
                codepoint = 0x10000 + ((codepoint - 0xD800) << 10) + low - 0xDC00
            elif 0xDC00 <= codepoint <= 0xDFFF:
                raise ValueError('unpaired Audit JSON low surrogate')
            emit(chr(codepoint).encode('utf-8'))

    def small(self):
        self.whitespace()
        result = bytearray()
        depth = 0
        quoted = False
        escaped = False
        while self.peek() is not None:
            c = self.peek()
            if not quoted and depth == 0 and c in (ord(','), ord('}')):
                break
            self.position += 1
            result.append(c)
            if self.small_bytes + len(result) > SMALL_LIMIT:
                raise ValueError('Audit metadata exceeds fixed small-value bound')
            if quoted:
                if escaped:
                    escaped = False
                elif c == ord('\\'):
                    escaped = True
                elif c == ord('"'):
                    quoted = False
            elif c == ord('"'):
                quoted = True
            elif c in (ord('{'), ord('[')):
                depth += 1
            elif c in (ord('}'), ord(']')):
                depth -= 1
                if depth < 0:
                    raise ValueError('unbalanced Audit metadata')
        if quoted or depth:
            raise ValueError('unterminated Audit metadata')
        self.small_bytes += len(result)
        return json.loads(bytes(result).decode('utf-8', errors='strict'))


class SmallSink:
    def __init__(self):
        self.data = bytearray()

    def write(self, value):
        if len(self.data) + len(value) > SMALL_LIMIT:
            raise ValueError('Audit key exceeds fixed small-value bound')
        self.data.extend(value)


def parse_audit_object(stream, field_sink):
    """Parse one complete JSON object; stream designated field values.

    field_sink(key) returns a context manager whose entered sink accepts bytes
    and whose completed descriptor is available as sink.result.  Descriptors
    are values in the returned object; other values retain json.loads types.
    """
    reader = BoundedJSONReader(stream)
    reader.whitespace()
    reader.expect(b'{')
    result = {}
    reader.whitespace()
    if reader.peek() != ord('}'):
        while True:
            key_sink = SmallSink()
            reader.string(key_sink)
            key = bytes(key_sink.data).decode('utf-8', errors='strict')
            reader.small_bytes += len(key_sink.data)
            if reader.small_bytes > SMALL_LIMIT:
                raise ValueError('Aggregate Audit metadata exceeds its finite bound')
            if key in result:
                raise ValueError('duplicate key in fixed Audit schema')
            reader.whitespace()
            reader.expect(b':')
            reader.whitespace()
            if key in ('full_type', 'required_type', 'definition_body') and reader.peek() == ord('"'):
                with field_sink(key) as sink:
                    reader.string(sink)
                result[key] = sink.result
            else:
                result[key] = reader.small()
                if key in ('full_type', 'required_type', 'definition_body') and result[key] is not None:
                    raise ValueError('Audit Expr field must be a JSON string or null')
            reader.whitespace()
            token = reader.take(1)
            if token == b'}':
                break
            if token != b',':
                raise ValueError('missing Audit JSON member delimiter')
            reader.whitespace()
    else:
        reader.take(1)
    reader.whitespace()
    if reader.peek() is not None:
        raise ValueError('trailing data after Audit JSON object')
    return result


class StreamedAuditField:
    """A decoded JSON string, retained losslessly outside Python's heap."""
    def __init__(self, relative, count, sha256):
        self.gzip_path = relative
        self.bytes = count
        self.sha256 = sha256


class AuditReadHasher:
    def __init__(self, stream):
        self.stream = stream
        self.hasher = hashlib.sha256()
        self.count = 0

    def read(self, size):
        require(0 <= size <= CHUNK, 'Audit JSON reader requested an unbounded read')
        data = self.stream.read(size)
        self.hasher.update(data)
        self.count += len(data)
        return data


class AuditByteSink:
    def __init__(self, files, relative):
        self.files, self.relative = files, relative
        self.buffer = bytearray()
        self.count = 0
        self.hasher = hashlib.sha256()

    def __enter__(self):
        self.raw = (self.files.root / self.relative).open('xb')
        self.bounded = SpoolBudgetWriter(self.raw, self.files)
        self.output = gzip.GzipFile(fileobj=self.bounded, mode='wb', compresslevel=1, mtime=0)
        return self

    def flush(self):
        if self.buffer:
            self.output.write(self.buffer)
            self.hasher.update(self.buffer)
            self.count += len(self.buffer)
            self.buffer.clear()

    def write(self, data):
        require(self.count + len(self.buffer) + len(data) <= MAX_AUDIT_ROW_BYTES,
                'Decoded Audit string or raw row exceeds the finite row bound')
        self.buffer.extend(data)
        if len(self.buffer) >= CHUNK:
            self.flush()

    def __exit__(self, kind, value, traceback):
        try:
            if kind is None:
                self.flush()
            self.output.close()
        finally:
            self.raw.close()
        if kind is None:
            self.result = StreamedAuditField(self.relative, self.count, self.hasher.hexdigest())


def streamed_fields_equal(files, left, right):
    """Exact decoded-byte comparison; digests are checked, never substituted."""
    if not isinstance(left, StreamedAuditField) or not isinstance(right, StreamedAuditField):
        return False
    if left.bytes != right.bytes:
        return False
    left_hash, right_hash = hashlib.sha256(), hashlib.sha256()
    count = 0
    with gzip.open(files.root / left.gzip_path, 'rb') as a, gzip.open(files.root / right.gzip_path, 'rb') as b:
        while True:
            aa, bb = a.read(CHUNK), b.read(CHUNK)
            if aa != bb:
                return False
            if not aa:
                break
            left_hash.update(aa)
            right_hash.update(bb)
            count += len(aa)
    require(count == left.bytes and left_hash.hexdigest() == left.sha256
            and right_hash.hexdigest() == right.sha256,
            'Lossless decoded Audit type spool changed during exact comparison')
    return True


def audit_raw_rows(files, name, markers):
    """Bounded physical-line scan, preserving each exact JSON suffix losslessly.

    Marker selection is the original rule: one distinct marker anywhere on the
    line, followed by the bytes after its first occurrence. Full raw-log UTF-8,
    byte count and SHA are validated, including all non-record lines.
    """
    h = hashlib.sha256()
    decoder = codecs.getincrementaldecoder('utf-8')('strict')
    count = 0
    line_number = 0
    tail_size = max(map(len, markers)) - 1
    with files.open(name) as stream:
        while True:
            block = stream.readline(CHUNK)
            if not block:
                break
            line_number += 1
            line_bytes = 0
            tail = b''
            matches = {}
            sink = None
            with contextlib.ExitStack() as stack:
                while True:
                    decoder.decode(block, final=False)
                    h.update(block)
                    count += len(block)
                    before = line_bytes
                    line_bytes += len(block)
                    require(line_bytes <= MAX_AUDIT_ROW_BYTES,
                            'Audit line exceeds the separately reviewed finite streaming bound')
                    window = tail + block
                    for marker in markers:
                        found = window.find(marker)
                        if found >= 0 and marker not in matches:
                            matches[marker] = before - len(tail) + found
                    if sink is None and matches:
                        marker = min(matches, key=matches.get)
                        start = matches[marker] + len(marker) - before
                        require(0 <= start <= len(block), 'Audit marker boundary accounting differs')
                        relative = 'audit-records/' + str(line_number).zfill(6) + '.json.gz'
                        sink = stack.enter_context(AuditByteSink(files, relative))
                        sink.write(block[start:])
                    elif sink is not None:
                        sink.write(block)
                    tail = window[-tail_size:]
                    if block.endswith(b'\n'):
                        break
                    block = stream.readline(CHUNK)
                    if not block:
                        break
            if matches:
                require(len(matches) == 1, 'Ambiguous Audit record marker')
                yield line_number, next(iter(matches)), sink.result
    decoder.decode(b'', final=True)
    require(count == files.byte_count(name) and h.hexdigest() == files.sha(name),
            'Actual Audit log changed during streaming review')


def stream_audit(files, name, required_heads):
    """Preserve all original checks while streaming complete Expr strings."""
    declarations, origins, summaries = [], [], []
    markers = (b'CONTINUATION_INJECTIVITY_AXIOMS ',
               b'CONTINUATION_INJECTIVITY_ORIGIN ',
               b'CONTINUATION_INJECTIVITY_SUMMARY ')
    (files.root / 'audit-fields').mkdir()
    for line_number, marker, raw in audit_raw_rows(files, name, markers):
        def field_sink(key):
            relative = 'audit-fields/' + str(line_number).zfill(6) + '-' + key + '.utf8.gz'
            return AuditByteSink(files, relative)
        with gzip.open(files.root / raw.gzip_path, 'rb') as stream:
            checked = AuditReadHasher(stream)
            row = parse_audit_object(checked, field_sink)
        require(checked.count == raw.bytes and checked.hasher.hexdigest() == raw.sha256,
                'Lossless raw Audit JSON row changed during parsing')
        if marker == markers[1]:
            origins.append(row)
            continue
        if marker == markers[2]:
            summaries.append(row)
            continue
        require(all(isinstance(row[k], bool) for k in
                    ('public', 'private', 'required_public', 'unsafe', 'partial')),
                'Audit Boolean declaration flags have invalid types')
        require(row['module'] in set(OWNED) - {PREFIX + 'Audit'}
                and row['kind'] in {'definition', 'theorem', 'opaque', 'quotient',
                                    'inductive', 'constructor', 'recursor'}
                and not row['unsafe'] and not row['partial']
                and set(row['axioms']).issubset(STANDARD)
                and isinstance(row['full_type'], StreamedAuditField) and bool(row['full_type'].bytes),
                'Actual-origin audit row violates standard-axiom/type boundary')
        if row['required_public']:
            require(row['public'] and not row['private']
                    and streamed_fields_equal(files, row['required_type'], row['full_type']),
                    'Required public declaration type/visibility mismatch')
            require(row['name'] in required_heads
                    and required_heads[row['name']] ==
                        {'module': row['module'], 'kind': row['kind']},
                    'Actual required head differs from pinned source inventory')
        require((row['definition_body'] is not None) ==
                (row['kind'] in ('definition', 'opaque')),
                'Semantic definition/opaque body absent')
        require(row['definition_body'] is None
                or isinstance(row['definition_body'], StreamedAuditField),
                'Semantic definition/opaque body is not its actual emitted text')
        files.save_audit_record(raw, row, line_number)
        thin = {key: value for key, value in row.items()
                if key not in {'full_type', 'required_type', 'definition_body'}}
        thin['definition_body_present'] = row['definition_body'] is not None
        declarations.append(thin)
    return declarations, origins, summaries



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--authority-json", type=Path, required=True)
    parser.add_argument("--outer-zip", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--checksum-file", type=Path, required=True)
    parser.add_argument("--outside-manifest", type=Path, required=True)
    parser.add_argument("--git-repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    require(isinstance(RUN, int) and not isinstance(RUN, bool) and RUN > 0
            and isinstance(ATTEMPT, int) and not isinstance(ATTEMPT, bool) and ATTEMPT > 0
            and re.fullmatch(r"[0-9a-f]{40}", CONTROLLER)
            and all(re.fullmatch(r"[0-9a-f]{64}", value)
                    for value in STAGED_CONTROLLER_HASHES.values()),
            "Unbound staged producer: this draft cannot reconcile any packet")
    require(not args.output.exists(), "Use a new immutable report destination")
    require(0 < args.archive.stat().st_size <= MAX_ARCHIVE_BYTES, "Raw archive exceeds compressed bound")
    archive_sha = file_digest(args.archive)
    # This file must be acquired separately through the authenticated GitHub
    # connector. Its API snapshots are the caller's explicit trust input.
    authority_bytes = args.authority_json.read_bytes()
    authority = json.loads(authority_bytes)
    require(authority["schema"] == "jain-ea06-authenticated-github-acquisition/v1",
            "Missing independent GitHub acquisition authority")
    api_root = "https://api.github.com/repos/gexahedron/unit-vector-flows-lean"
    require(authority["source_urls"]["run"] == api_root + "/actions/runs/" + str(RUN) + "/attempts/" + str(ATTEMPT)
            and authority["source_urls"]["artifacts"] == api_root + "/actions/runs/" + str(RUN) + "/artifacts?per_page=100",
            "Acquisition source URLs do not name the pinned run/attempt")
    live_run, live_artifact = authority["run"], authority["artifact"]
    require(live_run["id"] == RUN and live_run["run_attempt"] == ATTEMPT
            and live_run["head_sha"] == CONTROLLER and live_run["status"] == "completed"
            and live_run["event"] == "push" and live_run["head_branch"] == "codex/continuation-injectivity-ea06"
            and live_run["path"] == WORKFLOW
            and live_run["repository"]["full_name"] == "gexahedron/unit-vector-flows-lean"
            and live_run["head_repository"]["full_name"] == "gexahedron/unit-vector-flows-lean",
            "Independent live producer metadata does not bind the expected controller")
    require(live_artifact["name"] == "continuation-injectivity-ea06-staged-raw-" + str(RUN) + "-" + str(ATTEMPT)
            and live_artifact["expired"] is False and live_artifact["workflow_run"]["id"] == RUN
            and live_artifact["workflow_run"]["head_sha"] == CONTROLLER
            and live_artifact["workflow_run"]["repository_id"] == 1477884363
            and live_artifact["workflow_run"]["head_repository_id"] == 1477884363
            and authority["download"]["artifact_id"] == live_artifact["id"]
            and authority["download"]["method"] == "github_download_workflow_artifact",
            "Independent artifact acquisition metadata differs")
    require(0 < args.outer_zip.stat().st_size == live_artifact["size_in_bytes"] <= MAX_OUTER_BYTES,
            "Outer artifact byte size differs or exceeds review bound")
    outer_sha = file_digest(args.outer_zip)
    require(live_artifact["digest"] == "sha256:" + outer_sha,
            "Outer artifact digest differs from independently fetched GitHub metadata")
    with zipfile.ZipFile(args.outer_zip) as zipped:
        infos = zipped.infolist()
        names = [i.filename for i in infos]
        require(len(names) == len(set(names)), "Duplicate outer ZIP entry")
        for info in infos:
            path = PurePosixPath(info.filename.rstrip("/"))
            require(not path.is_absolute() and ".." not in path.parts
                    and path.as_posix() == info.filename.rstrip("/") and not info.flag_bits & 1,
                    "Unsafe or encrypted outer ZIP entry")
        require(sum(i.file_size for i in infos) <= MAX_ARCHIVE_BYTES + MAX_MANIFEST_BYTES + 1024,
                "Outer artifact expands beyond review bound")

        require(set(names) == {"evidence.tar.gz", "manifest.json", "evidence.sha256"}
                and len(names) == 3, "Final staged artifact must contain exactly three root packet files")

        def exact_small_packet_member(leaf, maximum):
            info = zipped.getinfo(leaf)
            require(not info.is_dir() and info.file_size <= maximum, "Unexpected packet ZIP member")
            return zipped.read(leaf)

        archive_info = zipped.getinfo("evidence.tar.gz")
        require(not archive_info.is_dir() and archive_info.file_size == args.archive.stat().st_size
                and archive_info.file_size <= MAX_ARCHIVE_BYTES, "Unexpected raw archive ZIP member")
        with zipped.open("evidence.tar.gz") as member_stream:
            zipped_archive_sha, zipped_archive_bytes = stream_digest(member_stream)
        require(zipped_archive_sha == archive_sha and zipped_archive_bytes == archive_info.file_size
                and exact_small_packet_member("manifest.json", MAX_MANIFEST_BYTES) == args.outside_manifest.read_bytes()
                and exact_small_packet_member("evidence.sha256", 1024) == args.checksum_file.read_bytes(),
                "Raw packet files are not the authenticated outer ZIP members")
    require(args.checksum_file.read_text().split() == [archive_sha, "evidence.tar.gz"],
            "Raw archive checksum differs")
    files = PacketMembers(args.output.with_name(args.output.name + ".streamed"))
    total = 0
    with tarfile.open(args.archive, "r|gz") as tar:
        for member in tar:
            p = PurePosixPath(member.name)
            require(member.isfile() and not p.is_absolute() and ".." not in p.parts
                    and p.as_posix() == member.name and member.name not in files
                    and member.size >= 0,
                    "Unsafe, duplicate, or nonregular archive member")
            total += member.size
            require(total <= MAX_RAW_BYTES + MAX_MANIFEST_BYTES, "Raw archive exceeds reviewed bound")
            if member.name == "manifest.json":
                require(member.size <= MAX_MANIFEST_BYTES, "Raw manifest exceeds reviewed bound")
            else:
                require(member.size <= MAX_RAW_BYTES, "Raw member exceeds reviewed bound")
            with tar.extractfile(member) as member_stream:
                files.add(member.name, member.size, member_stream)
    require("manifest.json" in files and total - files.byte_count("manifest.json") <= MAX_RAW_BYTES,
            "Raw non-manifest member total exceeds reviewed bound")
    require(files.get("manifest.json") == args.outside_manifest.read_bytes(),
            "Internal and external packet manifests differ")
    manifest = json.loads(files["manifest.json"])
    require(set(files) == set(manifest["files"]) | {"manifest.json"}, "Packet inventory differs")
    for name, row in manifest["files"].items():
        require(row == files.inventory(name),
                "Packet member byte inventory differs: " + name)
    require(manifest["schema"] == "continuation-injectivity-hosted-raw-evidence-ea06/v1"
            and manifest["proof_commit"] == PROOF and manifest["controller_commit"] == CONTROLLER
            and manifest["action"] == ACTION and manifest["owned_roots"] == OWNED
            and manifest["audit_roots"] == [PREFIX + "Audit"]
            and manifest["allowed_prerequisites"] == EXTRA
            and manifest["borrowed_dependency_bodies_included"] is False,
            "Raw packet scope or producer pin differs")

    def read(name):
        require(name in files, "Required packet record absent: " + name)
        return json.loads(files[name])

    checkpoint = read("control/staged-checkpoint.json")
    require(checkpoint["schema"] == "ea06-staged-checkpoint/v1"
            and checkpoint["label"] == "final" and checkpoint["proof_commit"] == PROOF
            and checkpoint["controller_commit"] == CONTROLLER
            and checkpoint["run_id"] == str(RUN) and checkpoint["run_attempt"] == str(ATTEMPT)
            and checkpoint["acceptance"] == "diagnostic-and-dependency-progress-only-no-action-acceptance",
            "Not the exact final staged checkpoint from the independently bound run")
    for path, expected in CONTROLLER_HASHES.items():
        require(files.sha("controller/" + path) == expected, "Reviewed controller byte mismatch")
    staged_sources = read("control/staged-controller-source.json")
    require(staged_sources["schema"] == "ea06-staged-controller-source/v1"
            and staged_sources["acceptance"] == "raw-source-only"
            and set(staged_sources["files"]) == set(STAGED_CONTROLLER_HASHES),
            "Staged controller source scope differs")
    embedded_members = set()
    for path, expected in STAGED_CONTROLLER_HASHES.items():
        row = staged_sources["files"][path]
        require(isinstance(row["text"], str), "Staged controller source must be literal UTF-8 text")
        raw = row["text"].encode("utf-8")
        member = "control/controller-source/" + path + ".log"
        require(row["packet_member"] == member and row["bytes"] == len(raw)
                and row["sha256"] == expected and digest(raw) == expected
                and files.get(member) == raw, "Exact embedded staged controller bytes differ")
        embedded_members.add(member)
    require({name for name in files if name.startswith("control/controller-source/")} == embedded_members,
            "Unexpected staged controller source member")
    for path, expected in CONTROLS.items():
        require(files.sha("source/" + path) == expected, "Pinned common control mismatch")
    contribution = read("source/" + MANIFEST)
    require(contribution["action"] == ACTION and contribution["audits"] == [PREFIX + "Audit"]
            and sorted(contribution["roots"] + contribution["audits"]) == OWNED,
            "Contribution scope mismatch")
    provenance = read("control/runner-provenance.json")
    require(provenance["proof_commit"] == PROOF and provenance["controller_commit"] == CONTROLLER
            and provenance["controller_files"] == CONTROLLER_HASHES
            and provenance["common_controls"] == CONTROLS
            and provenance["compiler_sha256"] == COMPILER
            and provenance["owned_roots"] == OWNED
            and provenance["allowed_new_prerequisites"] == EXTRA,
            "Runner provenance differs from reviewed identities")
    workflow = provenance["workflow"]
    require(workflow["GITHUB_REPOSITORY"] == "gexahedron/unit-vector-flows-lean"
            and workflow["GITHUB_SHA"] == CONTROLLER and workflow["GITHUB_WORKFLOW_SHA"] == CONTROLLER
            and workflow["GITHUB_RUN_ID"] == str(RUN) and workflow["GITHUB_RUN_ATTEMPT"] == str(ATTEMPT)
            and workflow["GITHUB_EVENT_NAME"] == "push", "Actual hosted run binding differs")

    runtime = read("control/runtime-qualification.json")
    require(files.sha("control/runtime-qualification.json") == provenance["runtime_qualification_sha256"]
            and runtime["official_archive_sha256"] == RUNTIME
            and runtime["official_archive_bytes"] == 607649028 and runtime["release_asset"] == 755416458,
            "Authenticated runtime qualification binding differs")
    runtime_root = PurePosixPath(runtime["root"])
    require(runtime_root.is_absolute() and runtime_root.name == "lean-4.36.0-linux", "Unexpected runtime root")
    entries = runtime["entries"]
    for name, row in entries.items():
        path = PurePosixPath(name)
        require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
                "Invalid runtime inventory path")
        require(row["kind"] in ("file", "symlink"), "Unknown runtime entry kind")
        if row["kind"] == "file":
            require(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) and 0 <= row["mode"] <= 0o777,
                    "Invalid runtime file identity")
    require(entries["bin/lean"]["kind"] == "file" and entries["bin/lean"]["sha256"] == COMPILER
            and "bin/lake" in entries, "Executed runtime binary inventory incomplete")

    def runtime_digest(relative, seen=()):
        require(relative not in seen and relative in entries, "Missing or cyclic runtime file alias")
        row = entries[relative]
        if row["kind"] == "file":
            return row["sha256"]
        target = PurePosixPath(row["target"])
        if target.is_absolute():
            require(target.is_relative_to(runtime_root), "Runtime alias escapes authenticated installation")
            parts = list(target.relative_to(runtime_root).parts)
        else:
            parts = list(PurePosixPath(relative).parent.parts)
            for component in target.parts:
                if component == "..":
                    require(bool(parts), "Runtime alias escapes authenticated installation")
                    parts.pop()
                elif component != ".":
                    parts.append(component)
        return runtime_digest(PurePosixPath(*parts).as_posix(), (*seen, relative))

    locked_packages = read("source/lake-manifest.json")["packages"]
    locked_names = {p["name"] for p in locked_packages}
    require(len(locked_names) == len(locked_packages)
            and all(p["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", p["rev"]) for p in locked_packages),
            "Pinned package manifest is not an exact Git revision inventory")
    identity = read("control/identity.json")
    require(identity["compiler_sha256"] == COMPILER and identity["platform"] == "Linux"
            and identity["architecture"] == "x86_64"
            and identity["configuration"] == {p: CONTROLS[p] for p in
                ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
            and digest(json.dumps(identity, sort_keys=True).encode())[:32] == ABI,
            "Official runtime/configuration ABI mismatch")
    donor_run = read("control/donor-run.json")
    donor_artifact = read("control/donor-artifact.json")
    donor_marker = read("control/donor-checkpoint.json")
    donor_sha = "8dff0128950400292d98f16e584be93e058ac31e"
    require(donor_run["id"] == 48169698680 and donor_run["run_attempt"] == 1
            and donor_run["head_sha"] == donor_sha and donor_run["conclusion"] == "success"
            and donor_run["status"] == "completed" and donor_run["event"] == "push"
            and donor_run["head_branch"] == "main" and donor_run["path"] == ".github/workflows/lean-ci.yml"
            and donor_run["repository"]["full_name"] == "gexahedron/unit-vector-flows-lean"
            and donor_run["head_repository"]["full_name"] == "gexahedron/unit-vector-flows-lean",
            "Authenticated donor run mismatch")
    require(donor_artifact["id"] == 16223281123 and donor_artifact["expired"] is False
            and donor_artifact["name"] == "lean-checkpoint-1"
            and donor_artifact["workflow_run"]["repository_id"] == 1477884363
            and donor_artifact["workflow_run"]["head_repository_id"] == 1477884363
            and donor_artifact["size_in_bytes"] == 3599096777
            and donor_artifact["digest"] == "sha256:c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
            and donor_artifact["workflow_run"]["id"] == 48169698680
            and donor_artifact["workflow_run"]["head_sha"] == donor_sha, "Authenticated donor artifact mismatch")
    require(donor_marker["schema"] == "jain-lean-checkpoint-v1"
            and donor_marker["identity"] == identity and donor_marker["source_commit"] == donor_sha
            and donor_marker["producer"] == {
                "GITHUB_REPOSITORY": "gexahedron/unit-vector-flows-lean",
                "GITHUB_RUN_ID": "48169698680", "GITHUB_RUN_ATTEMPT": "1",
                "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": donor_sha,
                "GITHUB_WORKFLOW_SHA": donor_sha}
            and len(donor_marker["files_sha256"]) == 101476
            and donor_marker["acceptance"] == "cache-and-progress-only", "Donor marker binding mismatch")
    restore = read("control/donor-restore.json")
    require(restore["exit_code"] == 0
            and restore["archive_sha256"] == "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
            and restore["zip_sha256"] == donor_artifact["digest"].split(":")[1], "Donor restoration failed")

    del donor_marker, donor_run, donor_artifact, restore

    graph = read("control/source-graph.json")
    nodes = graph["modules"]
    baseline = set(graph["baseline_modules"])
    require(graph["proof_commit"] == PROOF and graph["owned"] == OWNED and graph["extra"] == EXTRA
            and len(baseline) == 3082 and not baseline.intersection(OWNED + EXTRA)
            and set(nodes) == baseline | set(OWNED) | set(EXTRA), "Closed source graph scope mismatch")
    paths = [source_path(m) for m in nodes] + list(CONTROLS) + [MANIFEST]
    git = git_blobs(args.git_repo, paths)
    for module, row in nodes.items():
        require(row["source"] == source_path(module)
                and row["source_sha256"] == git[row["source"]]["sha256"]
                and set(row["project_imports"]).issubset(nodes), "Pinned transitive source graph differs")
        literal = git[row["source"]]["literal_imports"]
        project = sorted(n for n in literal if n == "JainFirst" or n.startswith("JainFirst."))
        packages_direct = sorted(n for n in literal
            if n.split(".")[0] not in {"JainFirst", "Init", "Lean", "Std", "Lake"})
        require(row["project_imports"] == project and row["package_imports"] == packages_direct,
                "Compiler source graph differs from pinned literal import header")

    def reachable(roots):
        reached, pending = set(), list(roots)
        while pending:
            module = pending.pop()
            require(module in nodes, "Source graph contains missing dependency")
            if module not in reached:
                reached.add(module)
                pending.extend(nodes[module]["project_imports"])
        return reached

    require(reachable([BASELINE_ROOT]) == baseline and reachable(OWNED) == set(nodes),
            "Source graph baseline/owned reachability does not reconcile")
    query_record = read("control/dependency-graph-queries.json")
    queries = query_record["queries"]
    require(query_record["compiler_sha256"] == COMPILER
            and query_record["parser"] == "unchanged frozen hosted graph"
            and query_record["acceptance"] == "compiler-source-query-observation-only"
            and len(queries) == len(nodes), "Compiler source-query observation scope differs")
    source_nodes = {row["source"]: row for row in nodes.values()}
    require(len(source_nodes) == len(nodes)
            and {row["source"] for row in queries} == set(source_nodes),
            "Source-query observations do not cover the exact source graph")
    for index, row in enumerate(queries, 1):
        require(row["query"] == index and row["source_sha256"] == source_nodes[row["source"]]["source_sha256"]
                and row["acceptance"] == "compiler-source-query-observation-only"
                and re.fullmatch(r"[0-9a-f]{64}", row["compiler_returned_text_sha256"])
                and isinstance(row["elapsed_seconds"], (int, float))
                and math.isfinite(row["elapsed_seconds"]) and row["elapsed_seconds"] >= 0,
                "Invalid or mismatched compiler source-query observation")
    progress_rows = [json.loads(line) for line in
                     files["control/dependency-graph-progress.log"].decode("utf-8").splitlines()]
    require(progress_rows == queries, "Source-query progress log and complete observation record differ")
    source_query_observations = len(queries)
    del progress_rows, queries, query_record, source_nodes
    # Returned-text hashes are observations. Literal imports and pinned Git bytes
    # above independently establish the actual source graph; raw compiler text
    # is not present, so this script does not claim to reconstruct those hashes.
    require(sorted({n for m in OWNED + EXTRA for n in nodes[m]["package_imports"]}) == EXTERNAL_ROOTS,
            "Source graph package target scope differs")
    for module in OWNED + EXTRA:
        path = source_path(module)
        require(files.sha("source/" + path) == git[path]["sha256"], "Archived proof source differs from pinned Git")
    for path in list(CONTROLS) + [MANIFEST]:
        require(files.sha("source/" + path) == git[path]["sha256"], "Archived control differs from pinned Git")
    hydration = read("control/native-hydration.json")
    require(hydration["exit_code"] == 0 and hydration["project_compilation_permitted"] is False
            and hydration["command"] == ["lake", "--no-build", "--rehash", "--no-ansi", "--wfail", "build",
                *["+" + m + ":olean" for m in [BASELINE_ROOT, *EXTERNAL_ROOTS]]],
            "Native source-qualified hydration failed or permits cold compilation")

    plan = read("run/plan.json")
    summary = read("run/summary.json")
    require(plan["schema"] == "jain-lean-checkpoint-v1" and summary["schema"] == "jain-lean-checkpoint-v1"
            and plan["roots"] == OWNED and plan["audits"] == [PREFIX + "Audit"]
            and plan["action"] == ACTION and plan["source_commit"] == PROOF
            and plan["whole_project"] is False
            and plan["source_sha256"] == {m: nodes[m]["source_sha256"] for m in OWNED}, "Fresh plan differs")
    require(summary["plan"] == plan and summary["identity"] == identity
            and summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0,
            "Final full-boundary common strict run is not successful")
    strict_result = read("run/strict-results.json")
    require(strict_result["audits"] == [PREFIX + "Audit"], "Common strict audit scope differs")
    strict = strict_result["records"]
    prerequisites = read("control/prerequisite-results.json")
    require(len(strict) == 13 and {r["module"] for r in strict} == set(OWNED), "Fresh root result inventory differs")
    require(prerequisites["exact_allowlist"] == EXTRA and len(prerequisites["records"]) == 7
            and {r["module"] for r in prerequisites["records"]} == set(EXTRA), "Prerequisite result inventory differs")
    first = strict[0]
    actual_source = PurePosixPath(first["compiler_command"][-1])
    proof_repo = actual_source
    for _ in PurePosixPath(source_path(first["module"])).parts:
        proof_repo = proof_repo.parent
    require(proof_repo.is_absolute() and proof_repo.name == "proof", "Unexpected proof checkout path")
    run_path = proof_repo / ".lean-ci/runs" / ("continuation-injectivity-ea06-" + PROOF)
    gate = proof_repo / ".lean-ci/toolchains" / ABI / "bin/lean"
    compiler = runtime_root / "bin/lean"
    require(read("control/active-run.json") == {"run": str(run_path), "proof_commit": PROOF}, "Active run path binding differs")

    admission = read("control/staged-binding.json")
    require(admission["schema"] == "ea06-staged-admission/v1"
            and admission["proof_commit"] == PROOF
            and admission["controller_files"] == ALL_CONTROLLER_HASHES
            and admission["run_id"] == str(RUN) and admission["run_attempt"] == str(ATTEMPT)
            and admission["repo"] == str(proof_repo)
            and admission["output"] == str(proof_repo.parent / "export")
            and admission["jobs"] == 1 and admission["memory_mib"] == 10000
            and admission["owned_roots"] == OWNED and admission["prerequisites"] == EXTRA
            and admission["runtime_qualification_sha256"] == files.sha("control/runtime-qualification.json")
            and admission["source_graph_sha256"] == files.sha("control/source-graph.json")
            and admission["plan_sha256"] == files.sha("run/plan.json")
            and admission["acceptance"] == "admission-progress-only",
            "Staged admission identity or immutable input binding differs")
    environment = admission["stage_environment"]
    require(set(environment) == {
        "LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS", "LAKE_CACHE_DIR",
        "LEAN", "LEAN_SYSROOT", "LEAN_PATH", "LAKE_OVERRIDE_LEAN", "JAIN_REAL_LEAN",
        "JAIN_LEAN_SLOTS", "JAIN_LEAN_JOBS", "JAIN_LEAN_MEMORY_MIB",
        "JAIN_INJECTIVITY_RUNTIME_ROOT", "JAIN_INJECTIVITY_RUNTIME_QUAL_SHA256"},
        "Staged compiler/cache environment scope differs")
    fixed_environment = {
        "LAKE_ARTIFACT_CACHE": "true", "LAKE_RESTORE_ARTIFACTS": "true",
        "LAKE_OVERRIDE_LEAN": "true", "LEAN": str(gate),
        "LEAN_SYSROOT": str(gate.parent.parent), "JAIN_REAL_LEAN": str(compiler),
        "JAIN_LEAN_JOBS": "1", "JAIN_LEAN_MEMORY_MIB": "10000",
        "JAIN_INJECTIVITY_RUNTIME_ROOT": str(runtime_root),
        "JAIN_INJECTIVITY_RUNTIME_QUAL_SHA256": files.sha("control/runtime-qualification.json")}
    require(all(environment[k] == v for k, v in fixed_environment.items()),
            "Staged execution environment differs from authenticated compiler/recipe")
    cache_root = PurePosixPath(environment["LAKE_CACHE_DIR"])
    require(cache_root.is_absolute() and cache_root.name == ABI
            and cache_root.as_posix() == environment["LAKE_CACHE_DIR"] and ".." not in cache_root.parts
            and environment["JAIN_LEAN_SLOTS"] == str(cache_root / "worker-slots")
            and isinstance(environment["LEAN_PATH"], str) and bool(environment["LEAN_PATH"]),
            "Staged cache/worker/import environment binding is incomplete")

    hydration_binding = read("control/staged-hydration-binding.json")
    require(hydration_binding["acceptance"] == "qualified-dependency-progress-only",
            "Unexpected native hydration binding disposition")
    for key, member in (("admission_sha256", "control/staged-binding.json"),
                        ("native_hydration_sha256", "control/native-hydration.json"),
                        ("inherited_sha256", "control/inherited-artifacts.json"),
                        ("external_sha256", "control/external-library-artifacts.json")):
        require(hydration_binding[key] == files.sha(member),
                "Staged hydration input identity chain differs: " + member)

    prerequisite_order, visiting = [], set()
    def visit_prerequisite(module):
        require(module not in visiting, "Cyclic admitted prerequisite order")
        if module in prerequisite_order:
            return
        visiting.add(module)
        for dependency in nodes[module]["project_imports"]:
            require(dependency not in OWNED, "Prerequisite depends on an owned proof")
            if dependency in EXTRA:
                visit_prerequisite(dependency)
        visiting.remove(module)
        prerequisite_order.append(module)
    for module in EXTRA:
        visit_prerequisite(module)
    require(admission["prerequisite_order"] == prerequisite_order
            and [row["module"] for row in prerequisites["records"]] == prerequisite_order,
            "Actual prerequisite receipts differ from the admitted topological order")
    individual_receipts = set()
    for row in prerequisites["records"]:
        member = "control/prerequisite-receipts/" + row["module"] + ".json"
        require(read(member) == row, "Individual prerequisite receipt differs from aggregate")
        individual_receipts.add(member)
    require({name for name in files if name.startswith("control/prerequisite-receipts/")} == individual_receipts,
            "Unexpected prerequisite receipt scope")

    stages = ["admit", "hydrate", *["prerequisite-" + str(i) for i in range(1, 8)], "strict"]
    stage_members = {"control/staged-" + kind + "/" + stage + ".json"
                     for kind in ("starts", "finishes") for stage in stages}
    require({name for name in files if name.startswith(("control/staged-starts/", "control/staged-finishes/"))}
            == stage_members, "Incomplete or unexpected recorded stage sequence")
    for stage in stages:
        started = read("control/staged-starts/" + stage + ".json")
        finished = read("control/staged-finishes/" + stage + ".json")
        require(started["stage"] == stage and started["acceptance"] == "observation-only"
                and isinstance(started["started_unix"], (int, float))
                and math.isfinite(started["started_unix"])
                and finished["stage"] == stage and finished["exit_code"] == 0
                and finished["acceptance"] == "recorded-stage-result-only"
                and isinstance(finished["elapsed_seconds"], (int, float))
                and math.isfinite(finished["elapsed_seconds"]) and finished["elapsed_seconds"] >= 0,
                "Required staged invocation did not finish successfully: " + stage)
        for resource in (started["resources"], finished["resources"]):
            require(resource["lean_jobs"] == 1 and resource["lean_memory_mib"] == 10000,
                    "Stage resource declaration differs from exact compiler recipe")
    swap = read("control/runner-resources.json")
    require(isinstance(swap["available_bytes"], int) and swap["available_bytes"] >= 0
            and swap["reserved_for_build_gib"] == 6
            and swap["swap_gib"] == min(4, max(0, swap["available_bytes"] // 1024**3 - 6))
            and isinstance(swap["meminfo_before"], str),
            "Bounded disposable swap resource observation differs from frozen workflow")

    for module, row in nodes.items():
        for input_path, input_sha in row["source_inputs"].items():
            path = PurePosixPath(input_path)
            require(path.is_absolute() and path.as_posix() == input_path and ".." not in path.parts,
                    "Noncanonical compiler source input path")
            if path.is_relative_to(proof_repo):
                relative = path.relative_to(proof_repo)
                if relative.parts[0] == "JainFirst" or relative.as_posix() == "JainFirst.lean":
                    require(relative.as_posix() in git
                            and input_sha == git[relative.as_posix()]["sha256"],
                            "Direct project source input differs from pinned Git bytes")
                elif relative.parts[:2] == (".lake", "packages"):
                    require(len(relative.parts) >= 4 and relative.parts[2] in locked_names,
                            "Direct package source input is outside the pinned package names")
            elif path.is_relative_to(runtime_root):
                require(input_sha == runtime_digest(path.relative_to(runtime_root).as_posix()),
                        "Direct stock source input differs from authenticated runtime bytes")
        for dependency in row["project_imports"]:
            require(row["source_inputs"].get(str(proof_repo / source_path(dependency)))
                    == git[source_path(dependency)]["sha256"],
                    "Direct project source input inventory is incomplete")

    inherited = read("run/strict-inherited.json")
    require(inherited["owned_roots"] == OWNED and inherited["inputs_stable"] is True, "Borrowed fresh inputs unstable")
    expected_outputs = set()
    output_map = {}
    for rows, fresh in ((prerequisites["records"], False), (strict, True)):
        for row in rows:
            m = row["module"]
            stem = (run_path / "strict" if fresh else proof_repo / ".lake/build/lib/lean") / m.replace(".", "/")
            full_outputs = {str(stem) + s for s in PARTS}
            recorded_outputs = {str(run_path / p): h for p, h in row["outputs_sha256"].items()} if fresh else row["outputs_sha256"]
            recipe = [str(compiler), "-DwarningAsError=true", "-j1", "-M10000", "-o", str(stem) + ".olean",
                      "-i", str(stem) + ".ilean", str(proof_repo / source_path(m))]
            require(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True
                    and row["source_sha256"] == nodes[m]["source_sha256"]
                    and row["compiler_sha256"] == COMPILER and set(recorded_outputs) == full_outputs
                    and row["command"] == [str(gate), *recipe[1:]], "Strict recipe/source/facet binding differs: " + m)
            if fresh:
                require(row["compiler_command"] == recipe, "Actual fresh compiler differs")
            log = ("run/logs/" if fresh else "control/prerequisite-logs/") + m + ".log"
            require(files.sha(log) == row["log_sha256"], "Compiler log binding differs")
            for suffix in PARTS:
                name = ("run/strict/" if fresh else "prerequisites/") + m.replace(".", "/") + suffix
                require(files.sha(name) == recorded_outputs[str(stem) + suffix], "Exact compiled facet bytes differ")
                expected_outputs.add(name)
                output_map[str(stem) + suffix] = recorded_outputs[str(stem) + suffix]
    require({p for p in files if p.startswith(("run/strict/", "prerequisites/"))} == expected_outputs,
            "Unexpected borrowed bodies or missing private output facets")

    inherited_artifacts = read("control/inherited-artifacts.json")
    require(set(inherited_artifacts) == baseline, "Inherited project inventory differs")
    known = dict(output_map)
    for m, artifacts in inherited_artifacts.items():
        stem = proof_repo / ".lake/build/lib/lean" / m.replace(".", "/")
        require(set(artifacts) == {str(stem) + s for s in PARTS}, "Inherited six-facet scope differs")
        known.update(artifacts)
    del inherited_artifacts, artifacts
    packages = read("control/external-library-artifacts.json")
    for relative, row in packages.items():
        path = PurePosixPath(relative)
        require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == relative
                and len(path.parts) >= 7 and path.parts[:2] == (".lake", "packages")
                and path.parts[2] in locked_names and path.parts[3:6] == (".lake", "build", "lib"),
                "External library path escapes the pinned package library directories")
        known[str(proof_repo / path)] = row["sha256"]
    external_library_entries = len(packages)
    del packages
    for relative, row in entries.items():
        if row["kind"] == "file":
            known[str(runtime_root / relative)] = row["sha256"]
    borrowed = inherited["borrowed"]
    metadata_facets = {".trace", *[suffix + ".hash" for suffix in PARTS]}
    metadata_borrowed = {}
    for destination, row in borrowed.items():
        absolute = PurePosixPath(destination)
        require(absolute.is_absolute() and absolute.as_posix() == destination and ".." not in absolute.parts,
                "Noncanonical borrowed destination")
        relative = absolute.relative_to(run_path / "strict")
        owner = ".".join((*relative.parts[:-1], relative.name.split(".", 1)[0]))
        require(owner not in OWNED, "Owned root artifact was borrowed")
        require(row["source"] == str(proof_repo / ".lake/build/lib/lean" / relative),
                "Borrowed source and destination namespace mapping differs")
        if row["source"] in known:
            require(known[row["source"]] == row["sha256"], "Borrowed original artifact digest differs")
        facet = relative.name[len(relative.name.split(".", 1)[0]):]
        if row["source"] in known:
            known[destination] = row["sha256"]
        elif owner in nodes and facet in metadata_facets:
            # Explicit native metadata only; never invent a semantic proof-facet
            # identity from the borrowed receipt itself.
            known[row["source"]] = row["sha256"]
            known[destination] = row["sha256"]
            metadata_borrowed[destination] = row
        elif owner in nodes and facet in PARTS:
            raise ValueError("Borrowed semantic facet lacks independent qualified identity")
    del inherited, borrowed
    unresolved = []
    fresh_modules = {r["module"] for r in strict}
    for row in prerequisites["records"] + strict:
        imports = row["imports_sha256"]
        require(bool(imports), "Compiler receipt has an empty dependency artifact map")
        project_namespace = run_path / "strict" if row["module"] in fresh_modules else proof_repo / ".lake/build/lib/lean"
        for dependency in nodes[row["module"]]["project_imports"]:
            for suffix in PARTS:
                required_path = str(project_namespace / (dependency.replace(".", "/") + suffix))
                require(required_path in imports and required_path in known
                        and imports[required_path] == known[required_path],
                        "Complete direct project dependency facets are missing")
        overlay = proof_repo / ".lean-ci/toolchains" / ABI
        runtime_direct = {"Init"} | {
            m for m in git[source_path(row["module"])]["literal_imports"]
            if m.split(".")[0] in {"Init", "Lean", "Std", "Lake"}}
        for dependency in runtime_direct:
            stem = PurePosixPath("lib/lean") / dependency.replace(".", "/")
            companions = [name for name in entries if PurePosixPath(name).parent == stem.parent
                          and PurePosixPath(name).name.startswith(stem.name + ".")]
            require(str(stem) + ".olean" in companions, "Authenticated direct runtime module is absent")
            for relative in companions:
                runtime_path = str(runtime_root / relative)
                overlay_path = str(overlay / relative)
                present = [p for p in (runtime_path, overlay_path) if p in imports]
                expected_runtime_sha = runtime_digest(relative)
                known[runtime_path] = expected_runtime_sha
                require(present and all(imports[p] == expected_runtime_sha for p in present),
                        "Direct runtime module or authenticated companion is missing from compiler imports")
        for dependency in nodes[row["module"]]["package_imports"]:
            candidates = []
            for input_path in nodes[row["module"]]["source_inputs"]:
                source = PurePosixPath(input_path)
                package_base = proof_repo / ".lake/packages"
                if source.is_relative_to(package_base):
                    relative = source.relative_to(package_base)
                    require(len(relative.parts) >= 2 and relative.parts[0] in locked_names,
                            "Direct package module uses an unpinned package name")
                    if PurePosixPath(*relative.parts[1:]).as_posix() == dependency.replace(".", "/") + ".lean":
                        candidates.append(package_base / relative.parts[0] / ".lake/build/lib/lean" / dependency.replace(".", "/"))
            require(len(candidates) == 1, "Direct package source identity is missing or ambiguous")
            for suffix in PARTS:
                required_path = str(candidates[0]) + suffix
                require(required_path in imports and required_path in known
                        and imports[required_path] == known[required_path],
                        "Complete direct package dependency facets are missing")
        for path, expected in imports.items():
            canonical = PurePosixPath(path)
            require(canonical.is_absolute() and canonical.as_posix() == path and ".." not in canonical.parts,
                    "Noncanonical compiler import artifact path")
            for project_root in (proof_repo / ".lake/build/lib/lean", run_path / "strict"):
                if PurePosixPath(path).is_relative_to(project_root):
                    relative = PurePosixPath(path).relative_to(project_root)
                    owner = ".".join((*relative.parts[:-1], relative.name.split(".", 1)[0]))
                    require(owner in nodes, "Imported project artifact lies outside the qualified source graph")
            candidates = [path]
            # The common toolchain overlay points back to the authenticated runtime.
            overlay = proof_repo / ".lean-ci/toolchains" / ABI
            if PurePosixPath(path).is_relative_to(overlay):
                candidates.append(str(runtime_root / PurePosixPath(path).relative_to(overlay)))
            matches = [known[p] for p in candidates if p in known]
            if not matches:
                unresolved.append({"module": row["module"], "path": path, "sha256": expected})
            else:
                require(all(h == expected for h in matches), "Imported artifact digest conflicts with authority map")
    require(not unresolved, "Unresolved compiler import artifact identities: " + json.dumps(unresolved[:8]))

    runtime_entries = len(entries)
    project_source_graph_modules = len(nodes)
    inherited_project_modules = len(baseline)
    del known, runtime, entries, graph, nodes, baseline, strict_result, strict, prerequisites, first, rows, row, imports, output_map

    audit_source = files["source/" + source_path(PREFIX + "Audit")].decode()
    scope_text = audit_source.split("let scopes :", 1)[1].split("unless scopes.size", 1)[0]
    required_heads, owner = {}, None
    for match in re.finditer(r"\x60(JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*)(?:,\s*\"([a-z]+)\")?", scope_text):
        name, kind = match.groups()
        if kind is None:
            owner = name
            require(owner in set(OWNED) - {PREFIX + "Audit"}, "Unexpected pinned Audit owner")
        else:
            require(owner is not None and name not in required_heads, "Duplicate or ownerless pinned Audit head")
            required_heads[name] = {"module": owner, "kind": kind}
    require(len(required_heads) == 66, "Pinned Audit required-head inventory is not exactly 66")
    declarations, origins, audit_summaries = stream_audit(
        files, "run/logs/" + PREFIX + "Audit.log", required_heads)
    require(len(audit_summaries) == 1 and len(origins) == 12, "Exhaustive audit summary inventory differs")
    audit = audit_summaries[0]
    require(len({r["name"] for r in declarations}) == len(declarations), "Duplicate actual-origin audit declaration")
    require({r["module"] for r in origins} == set(OWNED) - {PREFIX + "Audit"}, "Audit implementation origins differ")
    actual_required = {r["name"]: {"module": r["module"], "kind": r["kind"]}
                       for r in declarations if r["required_public"]}
    require(actual_required == required_heads and sum(r["required_public"] for r in declarations) == 66,
            "Actual required public names/modules/kinds/count differ from pinned Audit")
    # All complete actual-row predicates above were checked inside stream_audit.
    for origin in origins:
        members = [r for r in declarations if r["module"] == origin["module"]]
        require(origin["declarations"] == len(members)
                and origin["private"] == sum(r["private"] for r in members)
                and origin["required_public"] == sum(r["required_public"] for r in members)
                and origin["definition_bodies"] == sum(r["definition_body_present"] for r in members),
                "Audit origin counts do not reconcile")
    require(audit["origins"] == 12 and audit["required_public"] == 66
            and audit["required_public"] == sum(r["required_public"] for r in declarations)
            and audit["declarations"] == len(declarations)
            and audit["private"] == sum(r["private"] for r in declarations)
            and audit["definition_bodies"] == sum(r["definition_body_present"] for r in declarations)
            and all(audit[p] is True for p in ("no_owned_axioms", "no_unsafe", "no_partial", "no_sorry"))
            and set(audit["distinct_axioms"]) == {a for r in declarations for a in r["axioms"]},
            "Exhaustive audit final counts and rejection flags do not reconcile")

    member_index = {
        "schema": "ea06-lossless-streamed-member-index/v1",
        "archive_sha256": archive_sha, "manifest_sha256": files.sha("manifest.json"),
        "members": files.records, "audit_records": files.audit_records,
        "compressed_local_bytes": files.compressed_bytes,
        "scope": "Every authenticated raw member and every actual Audit declaration retained losslessly",
        "acceptance": "raw-byte-index-only"}
    index_path = files.root / "index.json"
    index_path.write_text(json.dumps(member_index, indent=2, sort_keys=True) + "\n")
    report = {
        "schema": "jain-ea06-independent-staged-packet-reconciliation/v1",
        "streamed_member_index_sha256": file_digest(index_path),
        "streamed_actual_audit_records": len(files.audit_records),
        "transport_limits": {"raw_excluding_manifest": MAX_RAW_BYTES,
                             "manifest": MAX_MANIFEST_BYTES,
                             "compressed_archive": MAX_ARCHIVE_BYTES,
                             "outer_zip": MAX_OUTER_BYTES},
        "all_original_v4_actual_audit_row_checks_preserved": True,
        "disposition": "Compiler and provenance reconciliation only; independent semantic review remains required and no mathematical acceptance is granted",
        "external_authority_sha256": digest(authority_bytes),
        "external_authority_assumption": "Live run/artifact API snapshots separately acquired through authenticated GitHub connector",
        "outer_zip_sha256": outer_sha,
        "github_artifact_id": live_artifact["id"],
        "github_run_conclusion": live_run["conclusion"],
        "archive_sha256": archive_sha,
        "archive_bytes": args.archive.stat().st_size,
        "manifest_sha256": files.sha("manifest.json"),
        "member_count": len(files),
        "uncompressed_member_bytes": total,
        "proof_commit": PROOF,
        "controller_commit": CONTROLLER,
        "controller_files": ALL_CONTROLLER_HASHES,
        "staged_final_checkpoint": checkpoint,
        "complete_stages": stages,
        "source_query_observations": source_query_observations,
        "source_query_text_hashes_are_observations_only": True,
        "staged_admission_sha256": files.sha("control/staged-binding.json"),
        "staged_hydration_binding_sha256": files.sha("control/staged-hydration-binding.json"),
        "hosted_run": RUN,
        "attempt": ATTEMPT,
        "runtime_entries": runtime_entries,
        "project_source_graph_modules": project_source_graph_modules,
        "inherited_project_modules": inherited_project_modules,
        "external_library_entries": external_library_entries,
        "seven_prerequisites_passed": True,
        "thirteen_owned_fresh_roots_passed": True,
        "exact_output_facets": len(expected_outputs),
        "all_compiler_import_artifacts_reconciled": True,
        "complete_direct_project_package_and_stock_runtime_companions_checked": True,
        "borrowed_metadata_companions": metadata_borrowed,
        "exact_pinned_audit_required_heads": required_heads,
        "audit_summary": audit,
        "pinned_git_sources": git,
        "review_script_sha256": digest(Path(__file__).read_bytes()),
        "acceptance": "none; independent original-contract and final integration reviews remain required"}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    require(not args.output.exists(), "Use a new immutable report destination")
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "pinned_git_sources"}, indent=2))


if __name__ == "__main__":
    main()
