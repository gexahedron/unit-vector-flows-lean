#!/usr/bin/env python3
"""Bounded readers for this task's pinned, canonical JSON acceleration state.

No compiler artifact is admitted by this module. Callers still compare each
current source/output digest and each stat-bound memo stamp exactly.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import time

QUALIFICATION_SHA = '570f2cb42118ba3078ab1c72b850625baefdbc2b84ea31b22d548b6abcc28bf6'
COMPILER_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
MODULE_COUNT = 11320
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
HEX = re.compile(r'[0-9a-f]{64}')


def file_digest(path):
    result = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(65536), b''):
            result.update(block)
    return result.hexdigest()


def object_members(path, field, kind, statistics, scalar_fields=(), max_member_bytes=2*1024*1024,
                   strict_root_fields=False):
    """Read one canonical indent=2 top-level object's members at a time.

    Each value must be the requested object/array kind. Both line and member
    sizes are bounded. The full-file hash is available only after exhaustion;
    callers must validate it before activating a result or starting a compiler.
    """
    if kind not in ('{', '['):
        raise ValueError('Unsupported member kind')
    decoder = json.JSONDecoder()
    digest, sections, count = hashlib.sha256(), 0, 0
    inside = False
    root_opened, root_closed = False, False
    root_fields, root_comma, member_comma = 0, False, False
    scalars = {}
    marker = ('  ' + json.dumps(field) + ': {\n').encode()
    empty_markers = {(marker[:-2] + b'{},\n'), (marker[:-2] + b'{}\n')}
    close = '}' if kind == '{' else ']'
    with Path(path).open('rb') as stream:
        def read_line():
            line = stream.readline(65537)
            if len(line) > 65536:
                raise ValueError('Canonical JSON line exceeds 64KiB')
            digest.update(line)
            return line
        while True:
            line = read_line()
            if not line:
                break
            if not root_opened:
                if line != b'{\n':
                    raise ValueError('Missing canonical JSON root opening')
                root_opened = True
                continue
            if root_closed:
                raise ValueError('Trailing bytes after canonical JSON root')
            if line in (b'}\n', b'}'):
                if inside:
                    raise ValueError('Root closed before target object')
                if strict_root_fields and root_comma:
                    raise ValueError('Trailing comma in canonical memo root')
                root_closed = True
                continue
            if line == marker or line in empty_markers:
                if strict_root_fields:
                    if root_fields and not root_comma:
                        raise ValueError('Missing comma between memo root fields')
                    root_fields += 1
                    root_comma = line in empty_markers and line.endswith(b',\n')
                sections += 1
                if sections != 1 or inside:
                    raise ValueError('Duplicate target object')
                inside = line == marker
                continue
            if not inside:
                matched_scalar = False
                for name in scalar_fields:
                    prefix = ('  ' + json.dumps(name) + ': ').encode()
                    if line.startswith(prefix):
                        if strict_root_fields:
                            if root_fields and not root_comma:
                                raise ValueError('Missing comma between memo root fields')
                            root_fields += 1
                            root_comma = line.endswith(b',\n')
                        if name in scalars:
                            raise ValueError('Duplicate scalar field')
                        scalar = json.loads('{' + line.decode().strip().removesuffix(',') + '}')
                        if set(scalar) != {name}:
                            raise ValueError('Multiple scalar root fields on one line')
                        scalars[name] = scalar[name]
                        matched_scalar = True
                if strict_root_fields and not matched_scalar:
                    raise ValueError('Unexpected canonical memo root field or syntax')
                continue
            if line in (b'  },\n', b'  }\n'):
                if count and member_comma:
                    raise ValueError('Trailing comma in canonical target object')
                inside = False
                if strict_root_fields:
                    root_comma = line.endswith(b',\n')
                continue
            if count and not member_comma:
                raise ValueError('Missing comma between canonical object members')
            if not line.startswith(b'    "') or line.startswith(b'     '):
                raise ValueError('Unexpected canonical object member header')
            header = line[4:].decode('utf-8')
            key, end = decoder.raw_decode(header)
            if not isinstance(key, str) or header[end:] != ': ' + kind + '\n':
                raise ValueError('Unexpected canonical object member shape')
            parts, size = [kind + '\n'], 2
            while True:
                body = read_line()
                if not body:
                    raise ValueError('Truncated object member')
                size += len(body)
                if size > max_member_bytes:
                    raise ValueError('Canonical JSON member exceeds bounded buffer')
                if body in (('    ' + close + ',\n').encode(), ('    ' + close + '\n').encode()):
                    member_comma = body.endswith(b',\n')
                    parts.append(close)
                    break
                parts.append(body.decode('utf-8'))
            value = json.loads(''.join(parts))
            if not isinstance(value, dict if kind == '{' else list):
                raise ValueError('Unexpected member value type')
            count += 1
            yield key, value
    if inside or sections != 1 or not root_opened or not root_closed:
        raise ValueError('Missing or unterminated target object')
    statistics.update(file_sha256=digest.hexdigest(), member_count=count,
                      target_sections=sections, scalar_fields=scalars)


def qualification(path, progress=None):
    result, statistics = {}, {}
    for module, row in object_members(path, 'modules', '{', statistics,
                                      ('compiler_sha256', 'external_missing', 'schema')):
        if module in result or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", module):
            raise ValueError('Duplicate or invalid qualified module')
        if set(row['outputs']) != set(SUFFIXES) or not HEX.fullmatch(row['source_sha256']):
            raise ValueError('Invalid source/six-output qualification shape')
        outputs = tuple(row['outputs'][suffix]['sha256'] for suffix in SUFFIXES)
        if any(not isinstance(value, str) or not HEX.fullmatch(value) for value in outputs):
            raise ValueError('Invalid output digest')
        result[module] = (row['source_sha256'], outputs)
        if progress and len(result) % 2000 == 0:
            progress('qualification-stream', modules=len(result))
    expected = {'compiler_sha256': COMPILER_SHA, 'external_missing': [],
                'schema': 'jain-1d3d-private-dependency-qualification/v1'}
    if statistics['file_sha256'] != QUALIFICATION_SHA or statistics['scalar_fields'] != expected:
        raise ValueError('Pinned qualification identity mismatch')
    if statistics['member_count'] != MODULE_COUNT or len(result) != MODULE_COUNT:
        raise ValueError('Pinned qualification coverage mismatch')
    return result, statistics


def _connection(path):
    connection = sqlite3.connect(path)
    connection.execute('PRAGMA cache_size=-2048')
    connection.execute('PRAGMA mmap_size=0')
    connection.execute('PRAGMA temp_store=FILE')
    return connection


class StatHashIndex:
    """A two-MiB-page-cache index preserving the existing five-field stamp rule."""
    def __init__(self, path, memo_paths, progress=None):
        self.path = Path(path)
        inputs = {str(p): file_digest(p) for p in memo_paths if Path(p).is_file()}
        identity = json.dumps(inputs, sort_keys=True, separators=(',', ':'))
        reused = False
        if self.path.exists():
            connection = _connection(self.path)
            meta = dict(connection.execute('SELECT key,value FROM metadata'))
            if meta.get('schema') == 'jain-stat-hash-index/v1' and meta.get('inputs') == identity and meta.get('complete') == 'true':
                self.connection = connection
                reused = True
            else:
                connection.close()
        if not reused:
            temporary = self.path.with_name(self.path.name + '.building-' + str(time.time_ns()))
            connection = _connection(temporary)
            connection.execute('CREATE TABLE measurements(path TEXT PRIMARY KEY, stamp TEXT NOT NULL, digest TEXT NOT NULL, seed_file INTEGER NOT NULL) WITHOUT ROWID')
            connection.execute('CREATE TABLE metadata(key TEXT PRIMARY KEY, value TEXT NOT NULL) WITHOUT ROWID')
            total = 0
            try:
                for number, (memo, expected) in enumerate(inputs.items()):
                    statistics = {}
                    for name, row in object_members(memo, 'files', '[', statistics, ('schema', 'scope'),
                                                    strict_root_fields=True):
                        if not Path(name).is_absolute() or len(row) != 2 or len(row[0]) != 5:
                            raise ValueError('Invalid measured-hash entry shape')
                        if any(type(value) is not int or value < 0 for value in row[0]):
                            raise ValueError('Invalid measured-hash stamp')
                        if not isinstance(row[1], str) or not HEX.fullmatch(row[1]):
                            raise ValueError('Invalid measured-hash digest')
                        previous = connection.execute('SELECT seed_file FROM measurements WHERE path=?', (name,)).fetchone()
                        if previous is not None and previous[0] == number:
                            raise ValueError('Duplicate measured-hash entry within one input')
                        stamp = json.dumps(row[0], separators=(',', ':'))
                        connection.execute('INSERT OR REPLACE INTO measurements VALUES(?,?,?,?)', (name, stamp, row[1], number))
                        total += 1
                        if progress and total % 20000 == 0:
                            progress('memo-stream-index', entries=total)
                    scalar_values = statistics['scalar_fields']
                    if (statistics['file_sha256'] != expected
                        or scalar_values.get('schema') != 'jain-1d3d-measured-file-hashes/v1'
                        or ('scope' in scalar_values and not isinstance(scalar_values['scope'], str))):
                        raise ValueError('Measured-hash input changed or has unsupported schema')
                connection.executemany('INSERT INTO metadata VALUES(?,?)',
                                       [('schema', 'jain-stat-hash-index/v1'), ('inputs', identity), ('complete', 'true')])
                connection.commit()
                connection.close()
                os.replace(temporary, self.path)
            except BaseException:
                connection.close()
                temporary.unlink(missing_ok=True)
                Path(str(temporary) + '-journal').unlink(missing_ok=True)
                raise
            self.connection = _connection(self.path)
        self.summary = {'scope': 'stat-bound acceleration only; not acceptance evidence',
                        'index': str(self.path), 'reused_existing_index': reused,
                        'seed_input_sha256': inputs, 'page_cache_kib': 2048,
                        'indexed_rows': self.connection.execute('SELECT COUNT(*) FROM measurements').fetchone()[0]}

    def get(self, name, stamp):
        row = self.connection.execute('SELECT stamp,digest FROM measurements WHERE path=?', (name,)).fetchone()
        if row is not None and row[0] == json.dumps(stamp, separators=(',', ':')):
            return row[1]
        return None

    def put(self, name, stamp, digest):
        self.connection.execute('INSERT OR REPLACE INTO measurements VALUES(?,?,?,-1)',
                                (name, json.dumps(stamp, separators=(',', ':')), digest))

    def commit(self):
        self.connection.commit()
