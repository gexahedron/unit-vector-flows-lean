#!/usr/bin/env python3
"""Read-only exact-byte disclosure review; never execute archive payloads."""
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import struct
import subprocess
import zipfile

BASE = Path('/home/agent/jain-a822')
OUT = BASE / 'review/artifact-safety-v2'
REPO = BASE / 'repo'
PROOF = 'a1113b5bde6e6669eb5b136d78dc00b29b17b7c5'
WHOLE_SHA = '740ea42b3e28dfdaf8934537fa6835c4463107fd897f1504c5de55201eae9673'
LO, HI = 4194304, 4401584
sha = lambda b: hashlib.sha256(b).hexdigest()

def git(*args):
    return subprocess.check_output(['git', '-C', str(REPO), *args],
        env={**os.environ, 'GIT_NO_LAZY_FETCH': '1'})

def unique_object(items):
    d = {}
    for k, v in items:
        assert k not in d, 'Duplicate JSON key'
        d[k] = v
    return d

def parsed(b):
    return json.loads(b.decode('utf-8'), object_pairs_hook=unique_object)

raw = (BASE / 'hosted-second.zip').read_bytes()
assert len(raw) == HI and sha(raw) == WHOLE_SHA
part = raw[LO:HI]
staged = REPO / 'docs/validation/continuation-physical-jets-application-a822/hosted-attempt-02/proof-artifact.part-008.bin'
assert staged.read_bytes() == part, 'Staged final part differs from reviewed interval'
public_path = OUT / 'part008-public-provenance.json'
public = parsed(public_path.read_bytes())
assert public['repository']['private'] is False
assert public['repository']['visibility'] == 'public'
assert public['proof_commit'] == PROOF
tree = git('rev-parse', PROOF + '^{tree}').decode().strip()
assert tree == public['proof_tree'] == '9ef513b9b119d05c339f8c7ebc9b4872f7f09d71'
tracked = set(git('ls-tree', '-r', '--name-only', '-z', PROOF).decode().split('\0')) - {''}

z = zipfile.ZipFile(BASE / 'hosted-second.zip')
infos = sorted(z.infolist(), key=lambda i: i.header_offset)
names = [i.filename for i in infos]
assert len(names) == len(set(names)) == 144
assert z.comment == b''
inventory = parsed(z.read('file-inventory.json'))
assert inventory['proof_commit'] == PROOF
assert set(inventory['files_sha256']) == set(names) - {'file-inventory.json'}
segments = []

def segment(kind, start, end, member=None):
    assert 0 <= start <= end <= len(raw)
    if start < HI and end > LO:
        a, b = max(start, LO), min(end, HI)
        segments.append({'kind': kind, 'member': member,
            'full_interval': [start, end], 'part_overlap': [a, b], 'overlap_bytes': b-a})

expected_offset = 0
for i in infos:
    assert i.header_offset == expected_offset
    p = PurePosixPath(i.filename)
    assert not p.is_absolute() and '..' not in p.parts and '\\' not in i.filename
    assert not i.is_dir() and not i.comment and not i.extra
    assert i.compress_type == 8 and i.flag_bits == 8
    h = struct.unpack_from('<IHHHHHIIIHH', raw, i.header_offset)
    sig, ver, flags, method, time, date, crc, csz, usz, nlen, xlen = h
    assert sig == 0x04034b50 and flags == i.flag_bits and method == i.compress_type
    assert crc == csz == usz == xlen == 0
    name_start = i.header_offset + 30
    data_start = name_start + nlen
    assert raw[name_start:data_start].decode('utf-8') == i.filename
    data_end = data_start + i.compress_size
    desc_end = data_end + 16
    desc = struct.unpack_from('<IIII', raw, data_end)
    assert desc == (0x08074b50, i.CRC, i.compress_size, i.file_size)
    segment('local-file-header-and-public-member-name', i.header_offset, data_start, i.filename)
    segment('deflated-member-payload', data_start, data_end, i.filename)
    segment('data-descriptor-crc32-and-sizes', data_end, desc_end, i.filename)
    expected_offset = desc_end
assert expected_offset == z.start_dir

# Parse every central-directory record, including variable fields, without
# treating its filenames or attributes as archive payloads to be executed.
pos = z.start_dir
for i in z.infolist():
    vals = struct.unpack_from('<IHHHHHHIIIHHHHHII', raw, pos)
    (sig, made, needed, flags, method, time, date, crc, csz, usz,
     nlen, xlen, clen, disk, internal, external, offset) = vals
    assert sig == 0x02014b50 and flags == 8 and method == 8
    assert (crc, csz, usz, offset) == (i.CRC, i.compress_size, i.file_size, i.header_offset)
    assert xlen == clen == disk == 0
    assert raw[pos+46:pos+46+nlen].decode('utf-8') == i.filename
    assert internal == i.internal_attr and external == i.external_attr
    pos += 46+nlen
cd_end = pos
eocd = struct.unpack_from('<IHHHHIIH', raw, pos)
assert eocd == (0x06054b50, 0, 0, 144, 144, cd_end-z.start_dir, z.start_dir, 0)
assert pos + 22 == len(raw)
segment('central-directory-144-reviewed-public-member-names-and-zip-metadata', z.start_dir, cd_end)
segment('end-of-central-directory-counts-offsets-no-comment', cd_end, cd_end+22)
assert segments[0]['part_overlap'][0] == LO and segments[-1]['part_overlap'][1] == HI
assert all(a['part_overlap'][1] == b['part_overlap'][0] for a,b in zip(segments,segments[1:]))
assert sum(s['overlap_bytes'] for s in segments) == len(part)

source_name = 'verification-provenance/source.json'
packages_name = 'verification-provenance/toolchain-and-packages.json'
full_members = {name: z.read(name) for name in [source_name, packages_name]}
assert {s['member'] for s in segments if s['member']} == set(full_members)
for name,b in full_members.items():
    assert sha(b) == inventory['files_sha256'][name]
source = parsed(full_members[source_name])
assert set(source) == {'acceptance','action','audit_roots','contribution_path',
    'controller_commit','implementation_roots','inputs_unchanged','owned_roots',
    'producer_attempt','producer_run_id','proof_commit','proof_tree','schema',
    'source_sha256_after','source_sha256_before','unchanged_core_dependency','workflow_commit'}
assert source['proof_commit'] == PROOF and source['proof_tree'] == tree
assert source['action'] == 'continuation-maps--breaking-physical-jets'
assert source['schema'] == 'jain-a822-physical-jets-application-verification-v1'
assert source['acceptance'] == 'compiler evidence only; independent contract and exhaustive audit review required'
assert source['controller_commit'] == source['workflow_commit'] == '6fc5ecb5227f2817c61dffc20d75f2b32527dbdd'
assert source['producer_run_id'] == '48349680760' and source['producer_attempt'] == '1'
assert source['inputs_unchanged'] is True
assert source['source_sha256_before'] == source['source_sha256_after']
hash_map = source['source_sha256_before']
assert set(hash_map) == tracked and len(tracked) == 17015
assert all(isinstance(v,str) and re.fullmatch('[0-9a-f]{64}',v) for v in hash_map.values())
manifest_path = 'ci/lean/contributions/continuation-physical-jets-application-a822.json'
assert source['contribution_path'] == manifest_path
manifest = parsed(git('show', PROOF + ':' + manifest_path))
assert source['implementation_roots'] == manifest['roots']
assert source['audit_roots'] == manifest['audits']
assert source['owned_roots'] == sorted(source['implementation_roots'] + source['audit_roots'])
assert len(set(source['owned_roots'])) == 13
core = source['unchanged_core_dependency']
assert set(core) == {'commit','modules','source_sha256'}
assert core['commit'] == '4848456843782382b90792591314deb333c6749e'
assert len(set(core['modules'])) == len(core['source_sha256']) == 12
assert {m.replace('.','/')+'.lean' for m in core['modules']} == set(core['source_sha256'])
for p,h in core['source_sha256'].items():
    assert h == hash_map[p] == sha(git('show', PROOF+':'+p)) == sha(git('show', core['commit']+':'+p))
bound = {}
for name in names:
    prefix = 'verification-provenance/bound-sources/'
    if name.startswith(prefix):
        p = name[len(prefix):]; data = z.read(name)
        assert sha(data) == inventory['files_sha256'][name] == hash_map[p]
        assert data == git('show', PROOF+':'+p)
        bound[p] = sha(data)
assert len(bound) == 19
packages = parsed(full_members[packages_name])
assert set(packages) == {'packages','compiler_sha256'}
assert re.fullmatch('[0-9a-f]{64}', packages['compiler_sha256'])
lock = parsed(git('show', PROOF + ':lake-manifest.json'))
expected_packages = {p['name']: {'source_revision':p['rev'], 'url':p['url']} for p in lock['packages']}
assert packages['packages'] == expected_packages and len(expected_packages) == 10
for p in expected_packages.values():
    assert re.fullmatch('[0-9a-f]{40}',p['source_revision'])
    assert re.fullmatch(r'https://github\.com/[A-Za-z0-9_-]+/[A-Za-z0-9_.-]+',p['url'])

# Full decoded-member inspection is structural, not just a pattern sample:
# all 34,030 source-map values are fixed-format hashes; all path keys are
# public tracked names; remaining fields have the exact expected values.
# Scan both decoded members and every container filename as a secondary check.
patterns = {
 'private-key': r'-----BEGIN (?:RSA |EC |OPENSSH |ENCRYPTED )?PRIVATE KEY-----',
 'github-token': r'\b(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,})\b',
 'cloud-key': r'\b(?:AKIA|ASIA)[A-Z0-9]{16}\b',
 'bearer-header': r'(?i)authorization\s*[:=]\s*[\"\x27]?(?:Bearer|Basic)\s+[A-Za-z0-9+/_.=-]{16,}',
 'secret-key': r'\bsk-(?:proj-|svcacct-)?[A-Za-z0-9_-]{20,}\b',
 'credential-url': r'https?://[^/\s\"\x27<>:]{1,80}:[^/\s\"\x27<>@]{1,160}@',
 'signed-url': r'(?i)[?&](?:sig|signature|access_token|api_key|password|secret|x-amz-signature)=[A-Za-z0-9%_+/=-]{12,}'
}
scans = list(full_members.values()) + ['\n'.join(names).encode()]
findings = {k:sum(len(re.findall(p,b.decode('utf-8'))) for b in scans) for k,p in patterns.items()}
assert not any(findings.values()), 'Sensitive-pattern indicator detected; do not print contents'

report = {
 'schema':'jain-a822-independent-final-part008-disclosure-review-v1',
 'reviewer':'ownership_audit', 'reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'Exact final byte interval and complete intersecting members; no upload or retry.',
 'archive':{'name':'hosted-second.zip','bytes':len(raw),'sha256':sha(raw)},
 'part':{'name':'proof-artifact.part-008.bin','interval_start_inclusive':LO,
    'interval_end_exclusive':HI,'bytes':len(part),'sha256':sha(part),'staged_bytes_identical':True},
 'byte_coverage':segments,
 'intersecting_members':[{'name':n,'uncompressed_bytes':len(b),'sha256':sha(b),
    'crc32_checked_by_decompression':True,'inventory_hash_matches':True,'fully_decoded_and_structurally_inspected':True}
    for n,b in full_members.items()],
 'public_provenance':public,
 'source_inspection':{'proof_commit':PROOF,'proof_tree':tree,'hash_maps_identical':True,
    'each_hash_map_entries':len(hash_map),'every_path_public_git_tracked':True,
    'every_hash_value_exact_lowercase_sha256':True,'source_file_contents_in_intersecting_members':False,
    'public_bound_source_copies_checked':bound,'unchanged_core_source_files_checked':12,
    'owned_roots_equal_public_manifest':True,'producer_run_id':source['producer_run_id']},
 'package_inspection':{'exact_public_lockfile_packages':expected_packages,
    'package_count':10,'compiler_sha256':packages['compiler_sha256'],
    'toolchain':git('show',PROOF+':lean-toolchain').decode().strip(),
    'contains_only_public_package_urls_revisions_and_compiler_digest':True},
 'container_inspection':{'members':144,'all_local_headers_and_data_descriptors_checked':True,
    'all_central_directory_records_checked':True,'every_member_name_in_expected_inventory':True,
    'local_or_central_extra_bytes':0,'archive_or_member_comment_bytes':0,
    'encrypted_members':0,'zip64_or_trailing_bytes':False,'unexplained_part_bytes':0},
 'secondary_pattern_scan_counts':findings,
 'supporting_review_sha256':{n:sha((OUT/n).read_bytes()) for n in ['public-provenance.json','review-summary-v2.json','text-container-review-v2.json']},
 'independent_script_sha256':sha(Path(__file__).read_bytes()),
 'result':'No disclosure concern identified in this exact part. Every byte belongs to the two fully inspected public provenance members or checked ZIP framing.',
 'limitations':['Disclosure review only: no mathematical or compiler acceptance follows from this report.',
    'A source hash inventory binds public names and digests; archival file bodies were not fetched or rehashed in this scoped review.',
    'The existing automatic publication block is a separate decision; this report performs no retry, upload or alternative transfer.'],
 'payloads_executed_or_imported':False,'uploads_or_retries':False
}
assert sha((BASE/'hosted-second.zip').read_bytes()) == WHOLE_SHA
outpath = OUT / 'part008-independent-review-v1.json'
outpath.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
lines = [
 '# Independent disclosure review of exact final part 008', '',
 'This review independently inspected the precise final chunk implicated in the automatic upload rejection. It does not retry or authorize a transfer, and it does not accept a Lean build.', '',
 f'- Whole ZIP: `{WHOLE_SHA}`; **{len(raw):,} bytes**.',
 f'- Final part: **[{LO:,}, {HI:,})**, **{len(part):,} bytes**; SHA256 `{sha(part)}`.',
 '- The staged `proof-artifact.part-008.bin` is byte-for-byte identical to that interval.', '',
 '| Kind | Member | Whole ZIP overlap, end exclusive | Bytes |',
 '| --- | --- | --- | ---: |']
for s in segments:
    lines.append(f"| {s['kind']} | {s['member'] or 'container'} | [{s['part_overlap'][0]}, {s['part_overlap'][1]}) | {s['overlap_bytes']} |")
lines += ['', '## Complete intersecting member inspection', '',
 'The first overlap is a compressed tail of `verification-provenance/source.json`; the entire 5,021,448-byte decoded member was inspected. The second is the complete `verification-provenance/toolchain-and-packages.json`; its entire 1,699-byte content was inspected. Both decompressions pass CRC32 and match the archive inventory SHA256 values.', '',
 'Both source hash maps contain exactly the 17,015 paths tracked at public proof commit `a1113b5bde6e6669eb5b136d78dc00b29b17b7c5`, with identical before/after values and only 64-character lowercase hexadecimal digests. The remaining fields have the expected action, proof/tree, controller/run, 13 owned roots, and 12 unchanged core dependencies. The 19 copied source/configuration files and 12 core source files were independently matched to exact Git source bytes. No repository file bodies are embedded in these two overlapping members.', '',
 'The package member contains exactly the ten package names, public GitHub URLs and immutable revisions from the public proof lockfile, plus a compiler digest. Repository visibility and the proof commit/tree were independently re-read using GitHub API metadata. No credentials, environment dump, private source text or opaque additional payload occurs in either member.', '',
 'All 144 central-directory records, their filenames and metadata, all local headers and descriptors, and the final end-of-directory record were parsed and checked. There are no extra fields, comments, encryption, ZIP64 records, trailing data or unexplained bytes. Every name belongs to the inventoried proof artifact. Secondary scans found no credential indicators.', '',
 '**Result:** No disclosure concern was identified for this exact final part. Its entire content is accounted for by fully inspected public proof/package provenance and checked ZIP framing. Full digest maps are metadata: this review does not fetch or rehash excluded archival file bodies. The prior automatic block remains a separate decision; no upload, retry or alternative transfer was attempted.', '',
 f"Machine-readable review SHA256: `{sha(outpath.read_bytes())}`."]
(OUT/'part008-independent-review-v1.md').write_text('\n'.join(lines)+'\n')
print(json.dumps({'part_sha256':sha(part),'segments':len(segments),'report':str(outpath),
 'json_sha256':sha(outpath.read_bytes()),'md_sha256':sha((OUT/'part008-independent-review-v1.md').read_bytes())}))
