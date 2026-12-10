#!/usr/bin/env python3
"""Create and verify an exact bounded native-cache supplement from authenticated main.
All selected members retain their original bytes. This is dependency transport only.
"""
import hashlib,io,json,os,pathlib,stat,tarfile,time
SOURCE=pathlib.Path('/workspace/scratch/b80f3b2f73a1/checkpoint-transfer/checkpoint.tar.gz')
BASE=pathlib.Path('/workspace/library-files/jain-b80f-main-cache-transfer')
OUT=BASE/'full-supplement'
CACHE=pathlib.Path('/workspace/library-files/jain-6e96-recovery/cache')
EXPECTED='6f5142b43ecab89c7ccd069efd3e042652d7346604f6166b34cc5b9e0e84151f'
EXPECTED_MARKER='ec8a495f7eb1af7250fe6feb8b3f5130c71b52f0ffa1cc65e9820d945fae2be3'
RESERVE=500_000_000
index_path=BASE/'main-native-index.json';budget_path=BASE/'full-supplement-budget.json'
index=json.loads(index_path.read_text());budget=json.loads(budget_path.read_text())
original_raw=(BASE/'original-main-checkpoint-marker.json').read_bytes();original=json.loads(original_raw)
assert hashlib.sha256(original_raw).hexdigest()==EXPECTED_MARKER
assert index['source_tar_sha256']==budget['source_sha256']==EXPECTED
prefix='cache/46bc52e7df9951794fac271d46a5013a/'
selected=set(budget['absent_paths'])
assert len(selected)==24080
assert sum(index['sizes'][p] for p in selected)==2764335819
assert all(p.startswith(prefix) and pathlib.PurePosixPath(p).as_posix()==p and '..' not in pathlib.PurePosixPath(p).parts and '\\' not in p for p in selected)
groups=0
for path in selected:
 if '/outputs/' not in path:continue
 group={path}
 for value in index['mappings'][path]['data'].values():
  if isinstance(value,str):group.add(prefix+'artifacts/'+value)
  elif isinstance(value,list):group.update(prefix+'artifacts/'+v for v in value)
 assert group<=selected
 groups+=1
assert groups==3010
assert not OUT.exists()
assert all(not (CACHE/pathlib.PurePosixPath(p).relative_to('cache')).exists() for p in selected), 'Cache residency changed; recalculate selection'
free=lambda p:os.statvfs(p).f_bavail*os.statvfs(p).f_frsize
assert free(BASE)>sum(index['sizes'][p] for p in selected)+RESERVE
marker={k:original[k] for k in ('schema','identity','source_commit')}
marker.update({
 'created_unix':time.time(),
 'acceptance':'cache-and-progress-only',
 'producer':{k:None for k in original['producer']},
 'files_sha256':{p:original['files_sha256'][p] for p in sorted(selected)},
 'derivation':{
  'kind':'local exact native-cache subset; not an original provider checkpoint',
  'original_producer':original['producer'],
  'original_source_commit':original['source_commit'],
  'original_artifact_id':16359602910,
  'original_zip_bytes':2793305868,
  'original_zip_sha256':'7c81ed2a55ebc69cfc2f66edf32eca058eed681905aa1e54f22e1f084d97ed26',
  'original_checkpoint_bytes':2793305510,
  'original_checkpoint_sha256':EXPECTED,
  'original_marker_sha256':EXPECTED_MARKER,
  'selection':'all nonresident locked-package mappings and original-main mappings matching known required project recipes, with every referenced native artifact',
  'source_closure_sha256':'bad95f6fcc1bcab7861309810e6b9a2de4eff177e89e422fe6c60bf995aa81c1',
  'index_sha256':hashlib.sha256(index_path.read_bytes()).hexdigest(),
  'selection_budget_sha256':hashlib.sha256(budget_path.read_bytes()).hexdigest(),
  'complete_self_contained_recipe_groups':groups,
  'all_selected_member_bytes_unmodified':True,
  'run_receipts_included':False,
  'proof_acceptance':'none; current Lake recipe qualification and fresh proof checks remain separate'
 }})
marker_bytes=(json.dumps(marker,indent=2)+'\n').encode()
OUT.mkdir()
archive=OUT/'checkpoint.tar.gz';pending=OUT/'checkpoint.tar.gz.pending'
start=time.monotonic();outer_sha=hashlib.sha256();source_bytes=0
class WholeReader:
 def __init__(self,f):self.f=f;self.n=0;self.sha=hashlib.sha256()
 def read(self,n=-1):
  b=self.f.read(n);self.n+=len(b);self.sha.update(b);return b
 def close(self):pass
class SelectedReader:
 def __init__(self,f):self.f=f;self.sha=hashlib.sha256();self.n=0;self.next_check=0
 def read(self,n=-1):
  b=self.f.read(n);self.n+=len(b);self.sha.update(b)
  if self.n>=self.next_check:
   assert free(BASE)>RESERVE,'Library headroom below reserved500MB during extraction'
   self.next_check=self.n+32*1024**2
  return b
stable=lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
before=SOURCE.lstat();assert stat.S_ISREG(before.st_mode)
seen=set();retained=set();retained_bytes=0
with SOURCE.open('rb') as raw:
 reader=WholeReader(raw)
 with tarfile.open(fileobj=reader,mode='r|gz') as source, pending.open('xb') as raw_out:
  with tarfile.open(fileobj=raw_out,mode='w:gz',compresslevel=1,format=tarfile.PAX_FORMAT) as target:
   first=source.next()
   assert first.name=='checkpoint.json' and first.isfile() and first.size<64*1024**2
   assert source.extractfile(first).read()==original_raw
   first_out=tarfile.TarInfo('checkpoint.json');first_out.size=len(marker_bytes);first_out.mode=0o644;first_out.mtime=0
   target.addfile(first_out,io.BytesIO(marker_bytes))
   for member in source:
    if member.name=='checkpoint.json':continue
    assert member.name not in seen and member.isfile()
    seen.add(member.name)
    assert member.name in original['files_sha256'] and member.size==index['sizes'][member.name]
    if member.name not in selected:continue
    inner=SelectedReader(source.extractfile(member))
    output=tarfile.TarInfo(member.name);output.size=member.size;output.mode=0o644;output.mtime=0
    target.addfile(output,inner)
    assert inner.n==member.size and inner.sha.hexdigest()==original['files_sha256'][member.name]
    retained.add(member.name);retained_bytes+=inner.n
 while reader.read(4*1024**2):pass
assert stable(before)==stable(SOURCE.lstat())
assert reader.n==2793305510 and reader.sha.hexdigest()==EXPECTED
assert set(seen)==set(original['files_sha256']) and retained==selected
assert retained_bytes==2764335819
pending.rename(archive)
# Independent complete derivative read before original input can be reclaimed.
verify_start=time.monotonic();verified=set();verified_bytes=0
with archive.open('rb') as raw:
 checker=WholeReader(raw)
 with tarfile.open(fileobj=checker,mode='r|gz') as derived:
  first=derived.next()
  assert first.name=='checkpoint.json' and first.isfile() and derived.extractfile(first).read()==marker_bytes
  for member in derived:
   if member.name=='checkpoint.json':continue
   assert member.isfile() and member.name in selected and member.name not in verified and member.size==index['sizes'][member.name]
   body=derived.extractfile(member);h=hashlib.sha256();n=0
   while b:=body.read(4*1024**2):h.update(b);n+=len(b)
   assert n==member.size and h.hexdigest()==marker['files_sha256'][member.name]
   verified.add(member.name);verified_bytes+=n
 while checker.read(4*1024**2):pass
assert verified==selected and verified_bytes==retained_bytes
(OUT/'checkpoint-marker.json').write_bytes(marker_bytes)
(OUT/'checkpoint.sha256').write_text(checker.sha.hexdigest()+'  checkpoint.tar.gz\n')
receipt={
 'schema':'b80f-full-native-cache-supplement-extraction/v1',
 'source_archive':str(SOURCE),'source_bytes':reader.n,'source_sha256':reader.sha.hexdigest(),
 'source_stable':True,'source_stat':list(stable(before)),
 'source_marker_sha256':EXPECTED_MARKER,
 'all_original_member_names_matched':True,
 'selected_complete_recipe_groups':groups,'selected_files':len(selected),'selected_original_bytes':retained_bytes,
 'derived_marker_sha256':hashlib.sha256(marker_bytes).hexdigest(),
 'archive':str(archive),'archive_bytes':checker.n,'archive_sha256':checker.sha.hexdigest(),
 'complete_derivative_reverification':True,'verified_selected_files':len(verified),'verified_selected_bytes':verified_bytes,
 'derivative_verification_seconds':time.monotonic()-verify_start,'elapsed_seconds':time.monotonic()-start,
 'free_library_bytes':free(BASE),
 'acceptance':'dependency transport only; no current recipe or proof acceptance'
}
(OUT/'extraction-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2),flush=True)

