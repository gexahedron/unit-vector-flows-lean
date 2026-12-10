"""Bounded canonical JSON reader copied unchanged from the existing checked build reader.
Original source SHA256: 578b69700d04d250b35e8748d0fc9eb5b2b2386846eb187f6532cfd20c94eac8
"""
import hashlib
import json
from pathlib import Path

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
