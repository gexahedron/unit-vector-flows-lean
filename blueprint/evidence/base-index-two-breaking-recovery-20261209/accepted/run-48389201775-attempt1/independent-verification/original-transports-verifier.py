import hashlib,json,pathlib,stat,tarfile,zipfile
root=pathlib.Path('/tmp/jain-base-breaking-47977004173-independent');out=pathlib.Path('/tmp/jain-base-actual-48389201775-independent');out.mkdir(exist_ok=True)
def sha_file(p):
 h=hashlib.sha256()
 with p.open('rb')as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def read_json(raw):
 def unique(pairs):
  d={}
  for k,v in pairs:
   assert k not in d,('duplicateJSON',k);d[k]=v
  return d
 return json.loads(raw,object_pairs_hook=unique,parse_constant=lambda v:(_ for _ in ()).throw(AssertionError('NonfiniteJSON'+v)))
def canonical(n):
 assert isinstance(n,str)and n and len(n)<=1024 and n.isascii()and all(32<=ord(c)<127 for c in n)and'\\'not in n and':'not in n
 p=pathlib.PurePosixPath(n);assert not p.is_absolute()and p.as_posix()==n and all(x not in('','.','..')for x in n.split('/'));return n
old=root/'provider.zip';raw=root/'raw-export-provider.zip';assert old.stat().st_size==106344704 and raw.stat().st_size==1266494339
oldsha=sha_file(old);rawsha=sha_file(raw);assert oldsha=='00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d';assert rawsha=='47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544'
print('Verified original provider ZIP hashes; checking every old member.',flush=True)
with zipfile.ZipFile(old)as z:
 infos=z.infolist();assert len(infos)==len({i.filename for i in infos})==8601 and sum(i.file_size for i in infos)==637655625
 invraw=z.read('inventory.json');inv=read_json(invraw);assert inv['source_commit']=='de5089ee81553babc17553653851f0e280eb4d7b';assert set(inv['files'])=={i.filename for i in infos}-{'inventory.json'}
 for i in infos:
  n=canonical(i.filename);assert not i.is_dir()and stat.S_IFMT(i.external_attr>>16)in(0,stat.S_IFREG);h=hashlib.sha256();count=0
  with z.open(i)as f:
   for b in iter(lambda:f.read(1024*1024),b''):h.update(b);count+=len(b)
  assert count==i.file_size
  if n!='inventory.json':assert inv['files'][n]=={'bytes':count,'sha256':h.hexdigest()},n
 old_source=read_json(z.read('producer.json'))['source_commit'];controls=read_json(z.read('controls/control-files.json'));assert len(controls['files'])==24
 for n,h in controls['files'].items():assert pathlib.Path(n).name==n and hashlib.sha256(z.read('controls/'+n)).hexdigest()==h,n
 assert not any(n.startswith('controls/')and '__pycache__'in n for n in z.namelist())
 print('All8601 old ZIP members and25 historical controls verified; checking complete raw stream.',flush=True)
with zipfile.ZipFile(raw)as z:
 infos=z.infolist();assert [i.filename for i in infos]==['archive.json','inventory.json','project-checkpoint.tar.gz']
 assert all(not i.is_dir()and stat.S_IFMT(i.external_attr>>16)in(0,stat.S_IFREG)for i in infos)
 archive=read_json(z.read('archive.json'));rawinvbytes=z.read('inventory.json');rawinvsha=hashlib.sha256(rawinvbytes).hexdigest();assert rawinvsha=='2d1f1dff00973d665d4596296c91774c8f407378a8e2ee52589469b52a3a7649';ri=read_json(rawinvbytes)
 assert len(ri['accepted_modules'])==4012 and len(ri['files'])==33157 and ri['uncompressed_bytes']==3802860333 and ri['repository']=='gexahedron/unit-vector-flows-lean'and ri['logical_base']=='/workspace/scratch/33b22a72589c'
 assert archive['inventory_sha256']==rawinvsha and archive['archive_bytes']==1226325319 and archive['archive_sha256']=='727a78b9bbb3f3e57a906aa2ffc3508fa22d478c7a80480e765c830946dfcef8'and archive['modules']==4012 and archive['files']==33157 and archive['uncompressed_bytes']==3802860333
 for n,r in ri['files'].items():canonical(n);assert type(r['bytes'])is int and r['bytes']>=0 and isinstance(r['sha256'],str)and len(r['sha256'])==64
 assert sum(r['bytes']for r in ri['files'].values())==ri['uncompressed_bytes']
 class HashReader:
  def __init__(self,f):self.f=f;self.h=hashlib.sha256();self.count=0
  def read(self,n=-1):
   b=self.f.read(n);self.h.update(b);self.count+=len(b);return b
  def __getattr__(self,n):return getattr(self.f,n)
 seen=set();total=0
 with z.open('project-checkpoint.tar.gz')as compressed:
  checked=HashReader(compressed)
  with tarfile.open(fileobj=checked,mode='r|gz')as t:
   for member in t:
    n=canonical(member.name);assert n not in seen;seen.add(n);assert member.isfile()and not member.issym()and not member.islnk()and not member.sparse and not any('sparse'in k.lower()for k in member.pax_headers)
    expected={'bytes':len(rawinvbytes),'sha256':rawinvsha}if n=='inventory.json'else ri['files'].get(n);assert expected is not None and member.size==expected['bytes'],n
    h=hashlib.sha256();count=0
    with t.extractfile(member)as f:
     for b in iter(lambda:f.read(1024*1024),b''):count+=len(b);assert count<=member.size;h.update(b)
    assert count==expected['bytes']and h.hexdigest()==expected['sha256'],n
    if n!='inventory.json':total+=count
  for _ in iter(lambda:checked.read(1024*1024),b''):pass
  assert checked.count==1226325319 and checked.h.hexdigest()==archive['archive_sha256']
 assert seen==set(ri['files'])|{'inventory.json'}and total==3802860333
# Read-only authentication only; no namespace is restored and no producer receipt is promoted.
report={'schema':'independent-base-original-transports/v1','decision':'PASS_ORIGINAL_TRANSPORT_BYTES_ONLY','reviewer':'trine_contract_review','old_provider':{'path':str(old),'bytes':old.stat().st_size,'sha256':oldsha,'source_commit':old_source,'zip_members':8601,'inventoried_payload_members':8600,'total_member_bytes':637655625,'all_member_hashes_verified':True,'historical_control_files_including_manifest':25},'raw_provider':{'path':str(raw),'bytes':raw.stat().st_size,'sha256':rawsha,'inventory_sha256':rawinvsha,'inner_gzip_sha256':archive['archive_sha256'],'inner_gzip_bytes':checked.count,'accepted_modules':4012,'inventoried_members':33157,'all_streamed_members_including_inventory':len(seen),'payload_bytes':total,'all_selected_and_unselected_member_hashes_verified':True},'actual_current_run_acceptance':False,'mathematical_acceptance':False,'scope':'Independent readonly recomputation of both complete pinned original provider transports, including all unselected raw archive members. Official API identities and current-run namespace/compiler/axiom/artifact acceptance remain separate.'}
(out/'independent-original-transports.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
