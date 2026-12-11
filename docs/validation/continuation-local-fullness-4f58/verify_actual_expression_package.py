#!/usr/bin/env python3
"""Read-only, lossless display check. This program grants no proof acceptance.

Usage: python verify_actual_expression_package.py PATH_TO_COMPLETE_AUDIT_LOG
Run beside the two JSON packages. No code from the Audit or packages is executed.
"""
import functools
import hashlib
import json
from pathlib import Path
import re
import sys


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def loads(text):
    return json.loads(text, object_pairs_hook=unique_object)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def decoder(rows, letter):
    aliases = {}
    for row in rows:
        if row['alias'] in aliases:
            raise ValueError('Duplicate display alias')
        aliases[row['alias']] = row['text']
    marker = re.compile(r'\[\[!(' + letter + r'[0-9]+)!\]\]')
    active = set()

    @functools.lru_cache(maxsize=None)
    def expand_alias(name):
        if name in active:
            raise ValueError('Cyclic display alias')
        active.add(name)
        value = marker.sub(lambda m: expand_alias(m[1]), aliases[name])
        active.remove(name)
        return value

    return lambda text: marker.sub(lambda m: expand_alias(m[1]), text)


def main():
    if len(sys.argv) != 2:
        raise ValueError('Supply exactly one complete raw Audit log path')
    base = Path(__file__).resolve().parent
    canonical_bytes = (base / 'actual-expression-package.json').read_bytes()
    canonical = loads(canonical_bytes.decode('utf-8'))
    readable = loads((base / 'actual-expression-readable.json').read_text())
    raw = Path(sys.argv[1]).read_bytes()
    if sha(raw) != canonical['auditLogSha256']:
        raise ValueError('Raw Audit digest does not match canonical package')
    if readable['canonicalPackageSha256'] != sha(canonical_bytes):
        raise ValueError('Readable display has wrong canonical package digest')
    if readable['auditLogSha256'] != sha(raw):
        raise ValueError('Readable display has wrong Audit digest')
    public = {}
    bodies = {}
    axioms = []
    for line in raw.decode('utf-8').splitlines():
        match = re.search(r'CONTINUATION_LOCAL_FULLNESS_(PUBLIC|CONTRACT|AXIOMS|ORIGIN) (\{.*\})$', line)
        if not match:
            if 'CONTINUATION_LOCAL_FULLNESS_' in line:
                raise ValueError('Malformed structured Audit record')
            continue
        row = loads(match[2])
        if match[1] == 'AXIOMS':
            axioms.append(row)
        if match[1] not in ('PUBLIC', 'CONTRACT'):
            continue
        target = public if match[1] == 'PUBLIC' else bodies
        field = 'type' if match[1] == 'PUBLIC' else 'body'
        if row['name'] in target:
            raise ValueError('Duplicate actual expression')
        target[row['name']] = row[field]
    if (len(public), len(bodies)) != (34, 16):
        raise ValueError('Incomplete actual expression inventory')
    if canonical['actualOriginAxiomRows'] != axioms:
        raise ValueError('Actual-origin rows differ from raw Audit')
    expand = decoder(canonical['aliases'], 'S')
    readable_s = decoder(readable['aliases'], 'S')
    readable_p = decoder(readable['prefixes'], 'P')
    readable_rows = {}
    for row in readable['expressions']:
        key = (row['name'], row['field'])
        if key in readable_rows:
            raise ValueError('Duplicate readable expression')
        readable_rows[key] = row['text']
    seen = set()
    for row in canonical['expressions']:
        key = (row['name'], row['field'])
        if key in seen:
            raise ValueError('Duplicate canonical expression')
        seen.add(key)
        if row['field'] not in ('type', 'body'):
            raise ValueError('Unknown expression field')
        expected = (public if row['field'] == 'type' else bodies)[row['name']]
        if len(expected) != row['full_chars']:
            raise ValueError('Actual character count mismatch')
        if sha((row['text'] + '\n').encode()) != row['display_sha256']:
            raise ValueError('Original view digest mismatch')
        if expand(row['text']) != expected:
            raise ValueError('Canonical display is not lossless')
        text = readable_s(readable_p(readable_rows[key]))
        for full_name, abbreviation in readable['namespaces'].items():
            text = text.replace(abbreviation, full_name)
        if text != expected + '\n':
            raise ValueError('Readable display is not lossless')
    if len(seen) != 50 or set(readable_rows) != seen:
        raise ValueError('Display expression census mismatch')
    print(json.dumps({
        'result': 'PASS: byte reconstruction only; no mathematical acceptance',
        'auditSha256': sha(raw),
        'canonicalPackageSha256': sha(canonical_bytes),
        'actualTypes': len(public), 'actualBodies': len(bodies),
        'canonicalReconstructions': len(seen),
        'readableReconstructions': len(seen),
        'actualOriginRows': len(axioms),
    }, indent=2))


if __name__ == '__main__':
    main()
