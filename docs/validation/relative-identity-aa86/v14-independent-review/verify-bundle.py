import pathlib,json,hashlib,tarfile
p=pathlib.Path('/workspace/library-files/jain-aa863-v14-evidence-recovery'); own=pathlib.Path('/workspace/scratch/aa863d75ef25/v14-independent-review');archive=p/'v14-complete-compiled-evidence.tar.xz'
def sha(b):return hashlib.sha256(b).hexdigest()
b=archive.read_bytes();assert len(b)==9853816 and sha(b)=='e77e8b7e65ee3c23cd5f84ea1fca79de392885573ee54cca5fd8cc86dc360ca4';del b
mb=(p/'bundle-contents-manifest.json').read_bytes();assert len(mb)==128651 and sha(mb)=='6c886684594179f82368cccb874dd784f614569aba57a48635dcd6a7b46079f0';m=json.loads(mb);expected={r['path']:r for r in m['files']};assert len(expected)==len(m['files'])==341
seen={}
with tarfile.open(archive,mode='r|xz') as tar:
 for t in tar:
  n=t.name;parts=n.split('/');assert n and n not in seen and not n.startswith('/') and '\\' not in n and all(q not in ('','.','..') for q in parts);assert t.isfile() and t.mode in (0o644,0o755)
  h=hashlib.sha256();size=0;f=tar.extractfile(t)
  while True:
   b=f.read(65536)
   if not b:break
   size+=len(b);h.update(b)
  actual={'bytes':size,'sha256':h.hexdigest()};assert size==t.size
  if n=='contents-manifest.json':assert actual=={'bytes':len(mb),'sha256':sha(mb)}
  else:assert n in expected and actual=={k:expected[n][k] for k in ('bytes','sha256')}
  seen[n]=actual
assert set(seen)==set(expected)|{'contents-manifest.json'}
orig=json.loads((own/'independent-v14-member-manifest.json').read_text());needed=json.loads((own/'independent-v14-required-bodies.json').read_text());status=json.loads((own/'independent-v14-final-status.json').read_text())['members']
diag={r['original_member']:r for r in m['files'] if r['origin']=='original-diagnostic-zip'};assert set(diag)==set(orig)-{'donor-checkpoint.json'}
for n,r in diag.items():assert r['path']=='diagnostic/'+n and {k:r[k] for k in ('bytes','sha256')}=={k:orig[n][k] for k in ('bytes','sha256')}
for n,h in needed.items():assert diag[n]['sha256']==h
ss={r['path'][len('status/'):]:r for r in m['files'] if r['path'].startswith('status/')};assert set(ss)==set(status)
for n,r in ss.items():assert {k:r[k] for k in ('bytes','sha256')}=={k:status[n][k] for k in ('bytes','sha256')}
facets=[n for n in diag if '/strict/' in n];assert len(facets)==96
report={'verdict':'complete-bundle-readback-passed','source_commit':m['source_commit'],'archive_bytes':9853816,'archive_sha256':'e77e8b7e65ee3c23cd5f84ea1fca79de392885573ee54cca5fd8cc86dc360ca4','manifest_bytes':len(mb),'manifest_sha256':sha(mb),'payload_files':len(expected),'total_members':len(seen),'payload_bytes':sum(r['bytes'] for r in expected.values()),'complete_diagnostic_members':len(diag),'complete_status_members':len(ss),'required_proof_bodies':len(needed),'owned_native_facets':len(facets),'full_strict_inherited_bytes':diag['proof-evidence/state/runs/1796899948931049764/strict-inherited.json']['bytes'],'only_omitted_original_member':'donor-checkpoint.json','omitted_original_sha256':orig['donor-checkpoint.json']['sha256'],'all_paths_regular_unique_safe':True,'every_tar_member_sha_matches_independently_checked_original_or_published_manifest':True,'no_native_checkpoint_download':True}
pathlib.Path('/tmp/jain-aa86-v14-independent-bundle-review.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
