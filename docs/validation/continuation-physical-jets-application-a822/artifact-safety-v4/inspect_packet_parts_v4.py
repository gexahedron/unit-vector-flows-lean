#!/usr/bin/env python3
"""Read-only full-content and exact 512-KiB-part inventory; no upload authority."""
import ast
import collections
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import struct
import subprocess
import tomllib
import zipfile

BASE = Path('/home/agent/jain-a822')
OUT = BASE / 'review/artifact-safety-v4'
REPO = BASE / 'repo'
ARTIFACT = BASE / 'hosted-fourth.zip'
PROOF = 'e5c73b8dd1ce617983554552d2610fa97e990345'
EXPECTED_ZIP = 'f41d525f6d27472a4cf856fa3a93ab5331bfa4e1615cc6bc83dc64bffc200d02'
PART_SIZE = 512 * 1024
BASE_SCANNER = BASE / 'review/artifact-safety-v2/inspect_text_and_container_v2.py'
baseline = json.loads((BASE / 'review/artifact-safety-v2/text-container-review-v2.json').read_text())
assert hashlib.sha256(BASE_SCANNER.read_bytes()).hexdigest() == baseline['scanner_sha256']
# Reuse only the reviewed pattern declarations and pure inspection functions;
# never execute the prior scanner's top-level artifact/file operations.
constants = {'WORKSPACE', 'NAMESPACE', 'FACETS', 'SECRET_PATTERNS', 'COMPILED', 'EMAIL',
             'PHONE', 'ABS_PATH', 'WINDOWS_PRIVATE', 'SENSITIVE_KEY', 'MODULE', 'ART_PATH'}
functions = {'classify', 'scan_string', 'path_class', 'walk_json'}
nodes = []
for node in ast.parse(BASE_SCANNER.read_text()).body:
    if isinstance(node, ast.Assign) and all(isinstance(t, ast.Name) for t in node.targets):
        if {t.id for t in node.targets} <= constants:
            nodes.append(node)
    elif isinstance(node, ast.FunctionDef) and node.name in functions:
        nodes.append(node)
exec(compile(ast.Module(body=nodes, type_ignores=[]), '<reviewed-inspection-functions>', 'exec'), globals())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(['git', '-C', str(REPO), *args])


ESC = re.compile(rb'\\(x[0-9A-Fa-f]+|[0-7]{1,3}|u[0-9A-Fa-f]{4}|U[0-9A-Fa-f]{8}|\r?\n|.)', re.S)


def decode_c_literal(body):
    def replace(match):
        value = match.group(1)
        if value[:1] == b'x':
            return bytes([int(value[1:], 16) % 256])
        if value[:1] in (b'u', b'U'):
            return chr(int(value[1:], 16)).encode()
        if value[:1] in b'01234567':
            return bytes([int(value, 8) % 256])
        if value in (b'\n', b'\r\n'):
            return b''
        return {b'a': b'\a', b'b': b'\b', b'f': b'\f', b'n': b'\n', b'r': b'\r',
                b't': b'\t', b'v': b'\v'}.get(value, value)
    return ESC.sub(replace, body.encode()).decode('utf-8')


raw = ARTIFACT.read_bytes()
assert len(raw) == 9933423 and sha(raw) == EXPECTED_ZIP
tree = git('rev-parse', PROOF + '^{tree}').decode().strip()
assert tree == '3265e65c6b0e1fd2b00ee6911ec033ccd0e27f2a'
tracked = set(git('ls-tree', '-r', '--name-only', '-z', PROOF).decode().split('\0')) - {''}
package = tomllib.loads(git('show', PROOF + ':lakefile.toml').decode())['name']
packages = {p['name'] for p in json.loads(git('show', PROOF + ':lake-manifest.json'))['packages']}
records, extents = [], []
counts, categories = collections.Counter(), collections.Counter()
with zipfile.ZipFile(ARTIFACT) as archive:
    entries = sorted(archive.infolist(), key=lambda e: e.header_offset)
    assert len(entries) == len({e.filename for e in entries}) == 325
    assert not archive.comment
    inv = json.loads(archive.read('file-inventory.json'))
    assert inv['proof_commit'] == PROOF
    assert set(inv['files_sha256']) == {e.filename for e in entries} - {'file-inventory.json'}
    expected_offset = 0
    for index, entry in enumerate(entries):
        name = entry.filename
        path = PurePosixPath(name)
        assert not path.is_absolute() and '..' not in path.parts and '\\' not in name
        assert stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG)
        assert not entry.is_dir() and not entry.comment and not entry.extra
        assert not entry.flag_bits & 1 and entry.compress_type == zipfile.ZIP_DEFLATED
        assert entry.header_offset == expected_offset
        header = struct.unpack_from('<4s5H3I2H', raw, entry.header_offset)
        assert header[0] == b'PK\x03\x04' and header[-1] == 0
        payload_start = entry.header_offset + 30 + header[-2]
        assert raw[entry.header_offset + 30:payload_start].decode() == name
        payload_end = payload_start + entry.compress_size
        next_start = entries[index + 1].header_offset if index + 1 < len(entries) else archive.start_dir
        assert entry.flag_bits & 8 and next_start - payload_end == 16
        assert struct.unpack_from('<4sIII', raw, payload_end) == (b'PK\x07\x08', entry.CRC, entry.compress_size, entry.file_size)
        expected_offset = next_start
        extent = {'member': name, 'header_start': entry.header_offset, 'payload_start': payload_start,
                  'payload_end_exclusive': payload_end, 'member_end_exclusive': next_start,
                  'compressed_bytes': entry.compress_size, 'category': classify(name)}
        extents.append(extent)
        data = archive.read(entry)
        digest = sha(data)
        assert name == 'file-inventory.json' or inv['files_sha256'][name] == digest
        record = {'member': name, 'category': classify(name), 'bytes': len(data), 'sha256': digest}
        categories[record['category']] += 1
        counts['uncompressed_bytes'] += len(data)
        if record['category'] == 'lean-binary-facet':
            record['review'] = 'independent binary-facet-review-v4.json'
            records.append(record)
            continue
        text = data.decode('utf-8')
        findings, string_counts, paths = [], collections.Counter(), collections.Counter()
        scan_string(text, findings)
        for match in ABS_PATH.finditer(text):
            kind = path_class(match.group())
            paths[kind] += 1
            if kind == 'unclassified-absolute-path':
                findings.append({'kind': kind, 'context': 'raw', 'offset': match.start(), 'length': len(match.group())})
        if record['category'] == 'exact-public-source':
            source = name.split('/bound-sources/', 1)[1]
            assert source in tracked and git('show', PROOF + ':' + source) == data
            record['public_git_path'] = source
            record['exact_public_git_bytes'] = True
        if name.endswith(('.json', '.trace', '.ilean')):
            parsed = json.loads(text)
            record['json_top_level_keys'] = sorted(parsed) if isinstance(parsed, dict) else None
            if name.endswith('.setup.json'):
                assert set(parsed) == {'plugins', 'package', 'options', 'name', 'isModule', 'importArts', 'dynlibs'}
                assert parsed['plugins'] == parsed['dynlibs'] == [] and parsed['options'] == {}
                assert parsed['package'] == package and parsed['isModule'] is True
                assert parsed['name'].replace('.', '/') + '.setup.json' == name.split('/', 1)[1]
                validated = 0
                for module, groups in parsed['importArts'].items():
                    assert MODULE.fullmatch(module) and len(groups) == 2
                    for group in groups:
                        assert isinstance(group, list)
                        for item in group:
                            match = ART_PATH.fullmatch(item)
                            assert match and match.group(3) == module.replace('.', '/')
                            if match.group(2) is None:
                                assert module.replace('.', '/') + '.lean' in tracked
                            else:
                                assert match.group(2) in packages
                            validated += 1
                record['setup_schema_review'] = {'strict_schema': True, 'empty_plugins_dynlibs_options': True,
                    'module_entries': len(parsed['importArts']), 'validated_artifact_paths': validated}
                counts['validated_setup_artifact_paths'] += validated
            else:
                walk_json(parsed, findings, string_counts)
            if name == 'verification-provenance/source.json':
                assert parsed['inputs_unchanged'] and parsed['source_sha256_before'] == parsed['source_sha256_after']
                assert set(parsed['source_sha256_before']) == tracked
                assert all(re.fullmatch('[0-9a-f]{64}', value) for value in parsed['source_sha256_before'].values())
                record['source_inventory_paths_all_public_git_tracked'] = True
        if name.endswith('.hash'):
            assert re.fullmatch('[0-9a-f]{16}', text)
        if name.endswith('meminfo.txt'):
            assert all(re.fullmatch(r'[A-Za-z0-9_()]+:\s+\d+(?:\s+kB)?', line) for line in text.splitlines())
        if name.endswith('memory-mib.txt'):
            assert re.fullmatch(r'\d+\n?', text)
        if name.endswith('.c'):
            module = name.split('/', 1)[1][:-2].replace('/', '.')
            assert module.startswith(NAMESPACE) and module in text[:4000] and '#include <lean/lean.h>' in text[:4000]
            literals = 0
            for match in re.finditer(r'"((?:\\.|[^"\\])*)"', text, re.S):
                scan_string(decode_c_literal(match.group(1)), findings, 'decoded-c-literal')
                literals += 1
            record['decoded_c_literals_scanned'] = literals
            counts['decoded_c_literals_scanned'] += literals
        record['absolute_path_classes'] = dict(paths)
        record['redacted_findings'] = findings
        record['decoded_string_counts'] = dict(string_counts)
        counts['nonbinary_utf8_files_scanned'] += 1
        counts['redacted_pattern_findings'] += len(findings)
        records.append(record)
    assert expected_offset == archive.start_dir
    end = struct.unpack_from('<4s4H2IH', raw, len(raw) - 22)
    assert end[0] == b'PK\x05\x06' and end[1:3] == (0, 0) and end[3:5] == (325, 325)
    assert end[5] + end[6] == len(raw) - 22 and end[6] == archive.start_dir and end[7] == 0
    central_start = archive.start_dir

parts = []
for number, start in enumerate(range(0, len(raw), PART_SIZE)):
    stop = min(start + PART_SIZE, len(raw))
    members, payload_bytes, role_bytes = [], 0, collections.Counter()
    for extent in extents:
        if extent['header_start'] < stop and extent['member_end_exclusive'] > start:
            count = max(0, min(stop, extent['payload_end_exclusive']) - max(start, extent['payload_start']))
            members.append({**extent, 'overlapping_compressed_payload_bytes': count})
            payload_bytes += count
            role_bytes[extent['category']] += count
    parts.append({'part': number, 'suggested_name': f'proof-artifact.part-{number:03d}.bin',
        'start_inclusive': start, 'end_exclusive': stop, 'bytes': stop - start,
        'sha256': sha(raw[start:stop]), 'compressed_payload_bytes': payload_bytes,
        'zip_framing_bytes': stop - start - payload_bytes,
        'central_directory_or_end_record_overlap': stop > central_start,
        'payload_role_byte_counts': dict(role_bytes), 'intersecting_members': members})
assert len(parts) == 19 and sum(p['bytes'] for p in parts) == len(raw)
assert sha(ARTIFACT.read_bytes()) == EXPECTED_ZIP
report = {'schema': 'jain-a822-fourth-packet-content-and-part-review-v4',
    'artifact': {'name': ARTIFACT.name, 'bytes': len(raw), 'sha256': EXPECTED_ZIP},
    'proof_commit': PROOF, 'proof_tree': tree, 'member_count': 325, 'inventory_hashes_checked': 324,
    'counts': dict(counts), 'category_counts': dict(categories),
    'zip_framing_review': {'safe_unique_regular_members': True, 'all_headers_descriptors_and_crc_checked': True,
        'encrypted_entries': 0, 'extra_fields_or_comments': 0, 'unexplained_gaps_or_trailing_bytes': 0},
    'members': sorted(records, key=lambda x: x['member']), 'parts': parts,
    'scanner_sha256': sha(Path(__file__).read_bytes()), 'reviewed_pattern_source_sha256': sha(BASE_SCANNER.read_bytes()),
    'inputs_unchanged': True, 'extraction_import_execution_or_upload': False,
    'scope': 'Bounded source/content/provenance inspection, not authorization or a proof of absent arbitrary encoded data.',
    'limitations': ['Pattern scans do not prove absence of all private or encoded information.',
        'Binary facet semantics are not fully decoded; independent bounded binary review is separate.',
        'Generated outputs are authenticated and source-bound; no independent deterministic-build reproduction is claimed.',
        'A compressed byte slice maps to member payloads, not one-to-one to individual uncompressed source fields.',
        'Part names describe the original authorized archive sequence; no upload, alternate route or re-encoding is performed.']}
OUT.mkdir(parents=True, exist_ok=True)
target = OUT / 'text-container-and-parts-review-v4.json'
target.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'artifact': report['artifact'], 'category_counts': dict(categories), 'counts': dict(counts),
    'parts': len(parts), 'findings': [{'member': r['member'], 'kinds': dict(collections.Counter(f['kind'] for f in r.get('redacted_findings', [])))} for r in records if r.get('redacted_findings')],
    'report_sha256': sha(target.read_bytes())}, indent=2))
