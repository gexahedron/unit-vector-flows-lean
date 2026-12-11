#!/usr/bin/env python3
"""Read-only safety inventory of the exact second hosted artifact.

No compiled data is imported or executed. Pattern findings contain locations
and counts only; their contents are never printed or copied into the report.
This is bounded content review, not a proof of absence of hidden data and not
permission to publish an artifact blocked by another approval mechanism.
"""
from __future__ import annotations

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
OUT = BASE / 'review/artifact-safety-v2'
REPO = BASE / 'repo'
ARTIFACT = BASE / 'hosted-second.zip'
PROOF = 'a1113b5bde6e6669eb5b136d78dc00b29b17b7c5'
EXPECTED_ZIP = '740ea42b3e28dfdaf8934537fa6835c4463107fd897f1504c5de55201eae9673'
EXPECTED_PART = '18ab17b807c427700317b16681cec05eb644ca2d2520828108c576aad1ec71ba'
LO, HI = 2097152, 2621440
WORKSPACE = '/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean/'
NAMESPACE = 'JainFirst.Unconditional.ContinuationJets.'
FACETS = ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')
SECRET_PATTERNS = {
    'private-key': r'-----BEGIN (?:RSA |EC |DSA |OPENSSH |ENCRYPTED )?PRIVATE KEY-----',
    'github-token': r'\b(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,})\b',
    'aws-access-key': r'\b(?:AKIA|ASIA)[A-Z0-9]{16}\b',
    'slack-token': r'\bxox[baprs]-[A-Za-z0-9-]{15,}\b',
    'api-secret-key': r'\bsk-(?:proj-|svcacct-)?[A-Za-z0-9_-]{20,}\b',
    'google-api-key': r'\bAIza[A-Za-z0-9_-]{35}\b',
    'jwt': r'\beyJ[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}\b',
    'authentication-header': r'(?i)\bauthorization\s*[:=]\s*[\"\x27]?(?:Bearer|Basic)\s+[A-Za-z0-9+/_.=-]{16,}',
    'url-user-password': r'https?://[^/\s\"\x27<>:]{1,80}:[^/\s\"\x27<>@]{1,160}@',
    'signed-or-secret-url': r'(?i)[?&](?:sig|signature|access_token|api_key|password|secret|x-amz-signature|x-goog-signature)=[A-Za-z0-9%_+/=-]{12,}',
    'credential-assignment': r'(?i)\b(?:GH_TOKEN|GITHUB_TOKEN|AWS_SECRET_ACCESS_KEY|OPENAI_API_KEY|AZURE_CLIENT_SECRET|ACCESS_TOKEN|PASSWORD)\s*[:=]\s*[\"\x27][A-Za-z0-9+/_.=-]{16,}[\"\x27]',
    'credential-file': r'(?i)(?:^|[\s\"\x27/\\])(?:id_rsa|id_ed25519|credentials\.json|service[-_]account\.json|\.netrc|\.npmrc)(?:$|[\s\"\x27])',
}
COMPILED = {k: re.compile(v) for k, v in SECRET_PATTERNS.items()}
EMAIL = re.compile(r'(?<![A-Za-z0-9_.+-])[A-Za-z0-9_.+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}(?![A-Za-z0-9_.-])')
PHONE = re.compile(r'(?<![A-Za-z0-9_])\+[1-9]\d(?:[ -]?\d){7,14}(?![A-Za-z0-9_])')
ABS_PATH = re.compile(r'(?<![A-Za-z0-9_])/(?:home|Users|root|workspace|mnt|tmp|opt|usr|var|etc|private|run|proc|sys)(?:/[^\s\x00\"\x27<>\\]*)?')
WINDOWS_PRIVATE = re.compile(r'(?i)\b[A-Z]:[\\/](?:Users|Documents and Settings)[\\/][^\s\x00\"\x27<>]+')
SENSITIVE_KEY = re.compile(r'(?i)^(?:password|passwd|secret|private_key|api_key|access_token|refresh_token|authorization|credentials|environment|env|environ)$')
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*\Z")
ART_PATH = re.compile(re.escape(WORKSPACE) + r"\.lake/(build/lib/lean|packages/([A-Za-z0-9_-]+)/\.lake/build/lib/lean)/([A-Za-z0-9_/'-]+)\.(olean(?:\.private|\.server)?|ir(?:\.sig)?)\Z")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(['git', '-C', str(REPO), *args])


def classify(name):
    if '/bound-sources/' in name:
        return 'exact-public-source'
    if name.endswith('.setup.json'):
        return 'lake-setup-metadata'
    if name.endswith('.ilean'):
        return 'lean-reference-json'
    if name.endswith(FACETS):
        return 'lean-binary-facet'
    if name.endswith('.trace'):
        return 'lake-trace-json'
    if name.endswith('.hash'):
        return 'lake-output-hash'
    if name.endswith('.c'):
        return 'generated-c'
    if name.endswith('.json'):
        return 'build-provenance-json'
    if name.endswith('.log'):
        return 'compiler-diagnostic-log'
    if name.endswith('.txt'):
        return 'compiler-version-or-runner-memory-metadata'
    raise AssertionError('Unexpected archive member category: ' + name)


def scan_string(text, findings, context='raw'):
    for kind, pattern in COMPILED.items():
        for match in pattern.finditer(text):
            findings.append({'kind': kind, 'context': context,
                             'offset': match.start(), 'length': len(match.group())})
    for kind, pattern in [('email-like', EMAIL), ('international-phone-like', PHONE),
                          ('windows-user-path', WINDOWS_PRIVATE)]:
        for match in pattern.finditer(text):
            findings.append({'kind': kind, 'context': context,
                             'offset': match.start(), 'length': len(match.group())})


def path_class(path):
    if path.startswith(WORKSPACE):
        return 'expected-public-repository-github-runner-workspace'
    if path.startswith('/home/runner/.elan/'):
        return 'github-runner-lean-toolchain'
    if path.startswith(('/proc/', '/sys/', '/usr/', '/lib/', '/etc/', '/tmp/')):
        return 'generic-system-or-temporary-path'
    if path.startswith('/opt/hostedtoolcache/'):
        return 'github-runner-toolcache'
    return 'unclassified-absolute-path'


def walk_json(value, findings, counts):
    if isinstance(value, dict):
        for key, child in value.items():
            if SENSITIVE_KEY.fullmatch(key) and child not in (None, '', [], {}):
                findings.append({'kind': 'sensitive-json-key', 'context': 'decoded-json',
                                 'key_sha256': sha(key.encode()), 'value_type': type(child).__name__})
            scan_string(key, findings, 'decoded-json-key')
            walk_json(child, findings, counts)
    elif isinstance(value, list):
        for child in value:
            walk_json(child, findings, counts)
    elif isinstance(value, str):
        counts['decoded_json_strings'] += 1
        scan_string(value, findings, 'decoded-json-value')


raw_zip = ARTIFACT.read_bytes()
assert len(raw_zip) == 4401584 and sha(raw_zip) == EXPECTED_ZIP
part = raw_zip[LO:HI]
assert len(part) == 524288 and sha(part) == EXPECTED_PART
staged = REPO / 'docs/validation/continuation-physical-jets-application-a822/hosted-attempt-02/proof-artifact.part-004.bin'
assert staged.read_bytes() == part
public = json.loads((OUT / 'public-provenance.json').read_text())
assert public['repository']['private'] is False and public['repository']['visibility'] == 'public'
assert public['proof_commit'] == PROOF
tree = git('rev-parse', PROOF + '^{tree}').decode().strip()
assert tree == public['proof_tree'] == '9ef513b9b119d05c339f8c7ebc9b4872f7f09d71'
tracked = set(git('ls-tree', '-r', '--name-only', '-z', PROOF).decode().split('\0')) - {''}
package = tomllib.loads(git('show', PROOF + ':lakefile.toml').decode())['name']
lock = json.loads(git('show', PROOF + ':lake-manifest.json'))
packages = {p['name'] for p in lock['packages']}
inventory, categories, global_counts, framing, overlaps, records = {}, collections.Counter(), collections.Counter(), [], [], []

with zipfile.ZipFile(ARTIFACT) as archive:
    entries = sorted(archive.infolist(), key=lambda e: e.header_offset)
    names = {e.filename for e in entries}
    assert len(entries) == len(names) == 144 and archive.comment == b''
    supplied = json.loads(archive.read('file-inventory.json'))
    assert supplied['proof_commit'] == PROOF
    assert set(supplied['files_sha256']) == names - {'file-inventory.json'}
    expected_offset = 0
    for index, entry in enumerate(entries):
        name = entry.filename
        path = PurePosixPath(name)
        assert not path.is_absolute() and '..' not in path.parts and '\\' not in name
        assert not entry.is_dir() and not stat.S_ISLNK(entry.external_attr >> 16)
        assert not entry.flag_bits & 1 and entry.compress_type == zipfile.ZIP_DEFLATED
        assert entry.comment == b'' and entry.extra == b''
        assert entry.header_offset == expected_offset
        header = struct.unpack_from('<4s5H3I2H', raw_zip, entry.header_offset)
        assert header[0] == b'PK\x03\x04' and header[-1] == 0
        name_start = entry.header_offset + 30
        payload_start = name_start + header[-2]
        assert raw_zip[name_start:payload_start].decode() == name
        payload_end = payload_start + entry.compress_size
        next_start = entries[index + 1].header_offset if index + 1 < len(entries) else archive.start_dir
        descriptor = raw_zip[payload_end:next_start]
        assert entry.flag_bits & 8 and len(descriptor) == 16
        assert struct.unpack('<4sIII', descriptor) == (b'PK\x07\x08', entry.CRC, entry.compress_size, entry.file_size)
        expected_offset = next_start
        extent = {'name': name, 'local_header_start': entry.header_offset,
                  'payload_start': payload_start, 'payload_end_exclusive': payload_end,
                  'member_end_exclusive': next_start, 'compressed_bytes': entry.compress_size,
                  'uncompressed_bytes': entry.file_size, 'category': classify(name)}
        framing.append(extent)
        if entry.header_offset < HI and next_start > LO:
            overlap = dict(extent)
            overlap['blocked_payload_overlap_start'] = max(LO, payload_start)
            overlap['blocked_payload_overlap_end_exclusive'] = min(HI, payload_end)
            overlap['blocked_payload_bytes'] = max(0, min(HI, payload_end) - max(LO, payload_start))
            overlap['blocked_member_bytes'] = min(HI, next_start) - max(LO, entry.header_offset)
            overlaps.append(overlap)
        data = archive.read(entry)  # CRC checked; never written, imported or executed.
        digest = sha(data)
        if name != 'file-inventory.json':
            assert supplied['files_sha256'][name] == digest
        record = {'name': name, 'category': classify(name), 'size': len(data), 'sha256': digest}
        categories[record['category']] += 1
        global_counts['uncompressed_bytes'] += len(data)
        findings, counts, paths = [], collections.Counter(), collections.Counter()
        if record['category'] == 'lean-binary-facet':
            record['content_review'] = 'separate independent binary-facet-review-v1.json'
            records.append(record)
            continue
        text = data.decode('utf-8', errors='strict')
        scan_string(text, findings)
        for match in ABS_PATH.finditer(text):
            kind = path_class(match.group())
            paths[kind] += 1
            if kind == 'unclassified-absolute-path':
                findings.append({'kind': kind, 'context': 'raw', 'offset': match.start(), 'length': len(match.group())})
        if record['category'] == 'exact-public-source':
            relative = name.split('/bound-sources/', 1)[1]
            assert relative in tracked and git('show', PROOF + ':' + relative) == data
            record['public_git_path'] = relative
            record['exact_public_git_bytes'] = True
        if name.endswith(('.json', '.trace', '.ilean')):
            parsed = json.loads(text)
            record['json_top_level_keys'] = sorted(parsed) if isinstance(parsed, dict) else None
            if name.endswith('.setup.json'):
                assert set(parsed) == {'plugins', 'package', 'options', 'name', 'isModule', 'importArts', 'dynlibs'}
                assert parsed['plugins'] == parsed['dynlibs'] == [] and parsed['options'] == {}
                assert parsed['package'] == package and parsed['isModule'] is True
                assert parsed['name'].replace('.', '/') + '.setup.json' == name.split('/', 1)[1]
                module_counts, artifact_paths = collections.Counter(), 0
                for module, groups in parsed['importArts'].items():
                    assert MODULE.fullmatch(module) and len(groups) == 2
                    assert isinstance(groups[0], list) and isinstance(groups[1], list)
                    for group in groups:
                        for artifact_path in group:
                            match = ART_PATH.fullmatch(artifact_path)
                            assert match and match.group(3) == module.replace('.', '/')
                            dep_package = match.group(2)
                            if dep_package is None:
                                assert module.replace('.', '/') + '.lean' in tracked
                                module_counts['public-project-artifact-paths'] += 1
                            else:
                                assert dep_package in packages
                                module_counts['locked-package:' + dep_package] += 1
                            artifact_paths += 1
                record['setup_schema_review'] = {'name_and_package_match_public_source': True,
                    'plugins_dynlibs_options_empty': True, 'module_entries': len(parsed['importArts']),
                    'validated_artifact_paths': artifact_paths,
                    'all_paths_exact_module_name_in_expected_hosted_workspace': True,
                    'path_ownership_counts': dict(module_counts)}
                global_counts['validated_setup_artifact_paths'] += artifact_paths
                # Strict schema above exhausts every decoded string field. No
                # arbitrary environment, option, plugin or extension field remains.
            else:
                walk_json(parsed, findings, counts)
            if name == 'verification-provenance/source.json':
                assert parsed['source_sha256_before'] == parsed['source_sha256_after']
                assert parsed['inputs_unchanged'] is True
                assert set(parsed['source_sha256_before']) == tracked
                assert all(re.fullmatch('[0-9a-f]{64}', h) for h in parsed['source_sha256_before'].values())
                record['all_inventory_paths_public_git_tracked_and_values_sha256'] = True
        if name.endswith('.hash'):
            assert re.fullmatch('[0-9a-f]{16}', text)
            record['lake_hash_format'] = 'sixteen lowercase hexadecimal characters'
        if name.endswith('meminfo.txt'):
            assert all(re.fullmatch(r'[A-Za-z0-9_()]+:\s+\d+(?:\s+kB)?', line) for line in text.splitlines())
            record['runner_memory_metadata'] = 'numeric Linux memory counters only'
        if name.endswith('memory-mib.txt'):
            assert re.fullmatch(r'\d+\n?', text)
        if name.endswith('.c'):
            source_module = name.split('/', 1)[1][:-2].replace('/', '.')
            assert source_module.startswith(NAMESPACE)
            assert source_module in text[:4000]
            assert 'Lean' in text[:4000] and '#include <lean/lean.h>' in text[:4000]
            record['generated_c_origin'] = 'Lean-generated module header; exact owned public-source module'
        record['absolute_path_classes'] = dict(paths)
        record['redacted_findings'] = findings
        record['scan_counts'] = dict(counts)
        global_counts['nonbinary_utf8_files_scanned'] += 1
        global_counts['redacted_pattern_findings'] += len(findings)
        records.append(record)
    assert expected_offset == archive.start_dir
    end = struct.unpack_from('<4s4H2IH', raw_zip, len(raw_zip) - 22)
    assert end[0] == b'PK\x05\x06' and end[1:3] == (0, 0) and end[3:5] == (144, 144)
    assert end[5] + end[6] == len(raw_zip) - 22 and end[6] == archive.start_dir and end[7] == 0

assert sha(ARTIFACT.read_bytes()) == EXPECTED_ZIP and staged.read_bytes() == part
report = {
    'schema': 'jain-a822-artifact-container-text-safety-review-v2',
    'scope': 'Read-only content inspection; no publication authorization and no mathematical acceptance.',
    'artifact': {'path': ARTIFACT.name, 'bytes': len(raw_zip), 'sha256': EXPECTED_ZIP},
    'blocked_part': {'start_inclusive': LO, 'end_exclusive': HI, 'bytes': len(part),
        'sha256': EXPECTED_PART, 'staged_part_matches': True,
        'compressed_payload_bytes': sum(e['blocked_payload_bytes'] for e in overlaps),
        'zip_header_and_descriptor_bytes': len(part) - sum(e['blocked_payload_bytes'] for e in overlaps)},
    'public_proof_commit': PROOF, 'public_proof_tree': tree,
    'public_provenance_snapshot_sha256': sha((OUT / 'public-provenance.json').read_bytes()),
    'zip_container': {'unique_safe_regular_members': 144, 'inventory_hashes_checked': 143,
        'all_members_deflate': True, 'encrypted_members': 0, 'archive_comments': 0,
        'member_comments': 0, 'local_or_central_extra_fields': 0,
        'all_local_headers_and_data_descriptors_checked': True,
        'unexplained_prefix_gaps_or_trailing_bytes': 0},
    'category_counts': dict(categories), 'counts': dict(global_counts),
    'blocked_part_overlapping_members': overlaps,
    'scan_pattern_categories': list(SECRET_PATTERNS) + ['email-like', 'international-phone-like',
        'windows-user-path', 'sensitive-json-key', 'unclassified-absolute-path'],
    'findings_never_include_matched_values': True,
    'members': sorted(records, key=lambda x: x['name']),
    'inputs_unchanged_after_review': True,
    'scanner_sha256': sha(Path(__file__).read_bytes()),
    'limitations': ['Pattern scans are not a proof that every possible secret or encoded payload is absent.',
        'Public-source bytes are checked exactly; compiler outputs are associated with authenticated hosted provenance, not independently reproduced.',
        'External dependency payload bytes are absent from this proof ZIP; setup records contain only their module paths.',
        'The independent binary report establishes expected formats and bounded string inspection, not complete semantic decoding of serialized objects.',
        'The existing publication block remains a separate decision; this review performs no retry, upload or alternative transfer.'],
}
(OUT / 'text-container-review-v2.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'files': len(records), 'category_counts': dict(categories), 'counts': dict(global_counts),
    'blocked_part': report['blocked_part'],
    'files_with_redacted_findings': [{'name': r['name'], 'kinds': dict(collections.Counter(f['kind'] for f in r.get('redacted_findings', [])))} for r in records if r.get('redacted_findings')],
    'report_sha256': sha((OUT / 'text-container-review-v2.json').read_bytes())}, indent=2))
