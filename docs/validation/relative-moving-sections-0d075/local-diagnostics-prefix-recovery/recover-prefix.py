#!/usr/bin/env python3
"""Recover complete TAR members from eight authenticated, contiguous XZ parts.

Never fabricate missing compressed bytes, finish the XZ stream, or give the
partial bytestream the original archive digest. Only complete padded members
whose contents match the recovered original manifest are retained.
"""
from pathlib import Path, PurePosixPath
import hashlib
import json
import lzma
import tarfile

base=Path(__file__).resolve().parent
metadata=json.loads((base/'verified-prefix-parts.json').read_text())
parts=metadata['parts']
assert [p['name'] for p in parts]==[f'archive.tar.xz.part-{i:03d}' for i in range(8)]
decoded=base/'decoded-prefix.tar.partial'
output=base/'complete-members'
assert not decoded.exists() and not output.exists(), 'Use a fresh recovery directory'
decoder=lzma.LZMADecompressor(format=lzma.FORMAT_XZ,memlimit=128*1024*1024)
compressed_hash=hashlib.sha256();decoded_hash=hashlib.sha256()
compressed_bytes=decoded_bytes=0
with decoded.open('wb') as dest:
 for row in parts:
  body=(base/row['name']).read_bytes()
  assert len(body)==row['bytes']
  assert hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest()==row['git_blob_sha']
  assert hashlib.sha256(body).hexdigest()==row['sha256']
  for offset in range(0,len(body),65536):
   chunk=body[offset:offset+65536]
   compressed_hash.update(chunk);compressed_bytes+=len(chunk)
   while True:
    block=decoder.decompress(chunk,max_length=1048576)
    chunk=b''
    dest.write(block);decoded_hash.update(block);decoded_bytes+=len(block)
    if decoder.eof or decoder.needs_input:break
   assert not decoder.eof,'Unexpected complete stream in a supposedly incomplete prefix'
assert not decoder.eof and decoder.needs_input
output.mkdir()
rows=[];manifest=None;stopped=None;error=None
try:
 with tarfile.open(decoded,'r|') as archive:
  for member in archive:
   path=PurePosixPath(member.name)
   assert not path.is_absolute() and '..' not in path.parts and member.isfile(),member.name
   padded_end=member.offset_data+((member.size+511)//512)*512
   if padded_end>decoded_bytes:
    stopped={'name':member.name,'declared_bytes':member.size,
             'header_offset':member.offset,'data_offset':member.offset_data,
             'required_padded_end':padded_end,'available_decoded_bytes':decoded_bytes,
             'retained':False}
    break
   target=output/member.name;target.parent.mkdir(parents=True,exist_ok=True)
   assert not target.exists(),member.name
   pending=target.with_name(target.name+'.pending')
   h=hashlib.sha256();count=0
   try:
    with archive.extractfile(member) as source,pending.open('wb') as dest:
     while block:=source.read(1048576):dest.write(block);h.update(block);count+=len(block)
    assert count==member.size,member.name
    if member.name=='manifest.json':
     assert not rows and manifest is None
     manifest=json.loads(pending.read_text())
     assert manifest['source_commit']=='7111b973ca114feec5f479d374e32fcfe90ae160'
     assert manifest['action_status']=='Open'
     match=None
    else:
     assert manifest is not None
     want=manifest['files'][member.name]
     assert want['bytes']==count and want['sha256']==h.hexdigest(),member.name
     match=True
    pending.replace(target)
   except Exception:
    pending.unlink(missing_ok=True)
    raise
   rows.append({'name':member.name,'bytes':count,'sha256':h.hexdigest(),
                'header_offset':member.offset,'data_offset':member.offset_data,
                'padded_end':padded_end,'original_manifest_hash_match':match})
except tarfile.ReadError as exc:
 error=str(exc)
assert manifest is not None,'No complete original manifest was recovered'
report={
 'schema':'jain-0d075-incomplete-diagnostic-prefix-recovery/v1',
 'source_commit_of_parts':metadata['source_commit'],
 'archive_source_commit':manifest['source_commit'],
 'archive_action_status':manifest['action_status'],
 'archive_acceptance':manifest['acceptance'],
 'verified_contiguous_parts':8,'compressed_prefix_bytes':compressed_bytes,
 'compressed_prefix_sha256':compressed_hash.hexdigest(),
 'decoded_prefix_bytes':decoded_bytes,'decoded_prefix_sha256':decoded_hash.hexdigest(),
 'xz_stream_complete':decoder.eof,
 'xz_footer_and_full_archive_checksum_verified':False,
 'missing_parts':'008–019 and 028–079 are unavailable; available detached parts 020–027 were not used to bridge the gap.',
 'complete_members':len(rows),'complete_member_content_bytes':sum(r['bytes'] for r in rows),
 'original_manifest_expected_payload_members':len(manifest['files']),
 'all_recovered_payloads_match_original_manifest':True,
 'first_incomplete_member':stopped,'tar_read_error':error,
 'recovered_local_diagnostic_files':[r['name'] for r in rows if r['name'].startswith(('build/logs/','build/history/','build/evidence-inputs/attempted-source/','build/evidence-inputs/historical-source/')) or r['name'] in ('build/attachment-exact.log','build/build-summary.json','build/evidence-inputs/local-validation-summary.json')],
 'recovered_historical_log_count':sum('/original/' in r['name'] and '/logs/' in r['name'] for r in rows),
 'recovered_historical_receipt_count':sum('/original/' in r['name'] and '/receipts/' in r['name'] for r in rows),
 'members':rows,
 'acceptance':'Partial transport salvage only. Missing compressed input, XZ index/footer, TAR remainder and absent members were not reconstructed. No original full-archive digest or new compiler/mathematical acceptance is asserted.'
}
(base/'recovery-manifest.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('members','recovered_local_diagnostic_files')},indent=2,sort_keys=True))
