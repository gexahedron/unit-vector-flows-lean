from pathlib import Path
import hashlib,sys,zipfile,tarfile,json,os,shutil,re
t=Path(__file__).parent;p=t/'proof-source'
archive=t/'selected-broken-weights-project-checkpoint-47800117891.zip'
evidence=t/'selected-broken-weights-evidence-47800117891.zip'
BINARY='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
PARTS=('.olean','.olean.private','.olean.server','.ilean','.ir','.ir.sig')
def sha(f):
 with f.open('rb') as r:return hashlib.file_digest(r,'sha256').hexdigest()
assert sha(archive)=='2cc40a0bb7f1dc2a12eb8b1ed746bf70655e48a0979a219cd78a324cbdcc4510'
assert sha(evidence)=='2258956ee38f981e8edd88dc297bfee4a81e829fecf35e64a47f8fc7bd573817'
assert sha(t/'lean-4.36.0-linux/bin/lean')==BINARY
closure=json.loads((t/'selected-graph-new-closure.json').read_text())
mods=closure['project']
dest=t/'authenticated-project-parts';dest.mkdir(exist_ok=True)
wanted={}; wants_modules={}; rejected={}
with zipfile.ZipFile(archive) as z, zipfile.ZipFile(evidence) as e:
 names=set(e.namelist());m=json.loads(z.read('archive.json'));iv=z.read('inventory.json')
 assert m['export_run_id']=='47800117891' and m['producer_marker']['compiler_sha256']==BINARY
 assert hashlib.sha256(iv).hexdigest()==m['inventory_sha256']
 inv=json.loads(iv); files=inv['files']; accepted=inv['accepted_modules']
 marker=inv['producer_marker'];assert marker==m['producer_marker']
 for mod in mods:
  n='receipts/'+mod+'.json';partst=mod.replace('.','/')
  if n not in names or mod not in accepted:
   rejected[mod]='no accepted historical receipt';continue
  q=json.loads(e.read(n));rd=(p/(partst+'.lean')).resolve()
  assert rd.is_relative_to(p)
  src_before=q['source_and_imports_before'];src_after=q['source_and_imports_after']
  key=[k for k in src_before if k.endswith('/'+partst+'.lean')]
  if len(key)!=1 or sha(rd)!=src_before[key[0]] or src_after.get(key[0])!=src_before[key[0]]:
   rejected[mod]='source differs';continue
  assert q['module']==mod and q['compilerDistribution']['lean_binary_sha256']==BINARY and q['exit_code']==0 and q['stable'] and q['all_six_artifacts'] and len(q['artifacts'])==6
  assert accepted[mod]['source_and_imports']==src_before
  wants_modules[mod]=q
  for s in PARTS:
   rel=partst+s; ap='unit-vector-flows-lean/.lake/build/lib/lean/'+rel
   row=files[ap]; pk=[k for k in q['artifacts'] if k.endswith('/'+rel)]
   assert len(pk)==1 and q['artifacts'][pk[0]]==row['sha256']
   wanted[ap]=(rel,row['bytes'],row['sha256'])
 print('Will verify project modules:',len(wants_modules),'parts:',len(wanted),'bytes:',sum(n for _,n,_ in wanted.values()),flush=True)
 assert sum(n for _,n,_ in wanted.values())<4*2**30
 assert shutil.disk_usage(t).free>sum(n for _,n,_ in wanted.values())+4*2**30
 seen=set(); os.umask(0o077)
 with z.open('project-checkpoint.tar.gz') as stream,tarfile.open(fileobj=stream,mode='r|gz') as ta:
  for item in ta:
   k=item.name
   if k not in wanted:continue
   rel,n,expected=wanted[k]; assert k not in seen and item.isfile() and item.size==n
   seen.add(k); f=dest/rel;assert f.resolve().is_relative_to(dest)
   if f.exists():assert sha(f)==expected;continue
   f.parent.mkdir(parents=True,exist_ok=True)
   temp=f.with_name(f.name+'.part')
   assert not temp.exists()
   h=hashlib.sha256()
   with ta.extractfile(item) as a,temp.open('xb') as w:
    for block in iter(lambda:a.read(1024**2),b''):
     h.update(block); w.write(block)
   assert temp.stat().st_size==n and h.hexdigest()==expected,k
   temp.rename(f)
  assert seen==set(wanted),sorted(set(wanted)-seen)[:30]
(t/'restored-project-receipts.json').write_text(json.dumps({'artifacts':sorted(wants_modules),'rejects':rejected,'archive_sha256':'2cc40a0bb7f1dc2a12eb8b1ed746bf70655e48a0979a219cd78a324cbdcc4510'},indent=2)+'\n')
print('Verified restored project artifacts:',len(wants_modules),'fresh or untrusted:',len(rejected),flush=True)
