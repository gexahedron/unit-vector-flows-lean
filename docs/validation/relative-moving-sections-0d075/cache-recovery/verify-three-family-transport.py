from pathlib import Path,PurePosixPath
import gzip,hashlib,json,tarfile,zipfile,sys,importlib.util
P=Path('/tmp/jain-0d075/recovery-three')
def need(v,msg):
 if not v:raise ValueError(msg)
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def read(p):return json.loads(p.read_bytes())
provider=read(P/'provider.json')
need(provider['id']==16367050632 and provider['size_in_bytes']==8382265 and provider['digest']=='sha256:dc7aba369a5143be3e9fff15fb1369ed57d849a8870cdd99ccb97c2d4c9411be' and provider['workflow_run']['id']==48468451656 and provider['workflow_run']['head_sha']=='56e1a846f0d65b7ec1060c53a9e323143a7b9e38','Provider source identity differs')
need(digest(P/'provider.zip')==provider['digest'].removeprefix('sha256:'),'Actual provider ZIP differs')
with zipfile.ZipFile(P/'provider.zip') as z:
 need(len(z.infolist())==2 and sorted(z.namelist())==['evidence.sha256','evidence.tar.gz'],'Unexpected ZIP members')
 need(z.getinfo('evidence.sha256').file_size<=4096,'Oversized checksum')
 expected=z.read('evidence.sha256').decode('ascii').split()[0]
 with z.open('evidence.tar.gz') as source,(P/'evidence.tar.gz').open('xb') as out:
  for block in iter(lambda:source.read(1048576),b''):out.write(block)
need(digest(P/'evidence.tar.gz')==expected,'TAR checksum differs')
h=hashlib.sha256();count=0
with gzip.open(P/'evidence.tar.gz','rb') as source,(P/'evidence.tar').open('xb') as out:
 for block in iter(lambda:source.read(1048576),b''):
  count+=len(block);need(count<=96*1024*1024,'TAR exceeds bound');h.update(block);out.write(block)
rawhash=h.hexdigest();E=P/'extracted/evidence';members={};seen=set()
with tarfile.open(P/'evidence.tar','r:') as t:
 for m in t:
  path=PurePosixPath(m.name)
  need(not path.is_absolute() and '..' not in path.parts and path.as_posix()==m.name and '\\' not in m.name and '\0' not in m.name and path.parts[0]=='evidence' and m.name not in seen,'Unsafe or duplicate member')
  seen.add(m.name);need(m.isfile() and 0<=m.size<=96*1024*1024,'Nonregular or oversized member')
  target=P/'extracted'/path;target.parent.mkdir(parents=True,exist_ok=True);d=hashlib.sha256();n=0
  with t.extractfile(m) as source,target.open('xb') as out:
   for b in iter(lambda:source.read(1048576),b''):n+=len(b);d.update(b);out.write(b)
  need(n==m.size,'Truncated member');members[path.relative_to('evidence').as_posix()]={'bytes':n,'sha256':d.hexdigest()}
need(read(E/'member-inventory.json')['files']=={k:v for k,v in members.items() if k!='member-inventory.json'},'Complete member index differs')
identities={'executed-helper/extract.py':'5e83cca7665b1d7fb5e43af07e794f9b48cf8a0f1810c0c2c138963f205a0c0a','executed-helper/transport.py':'f41f0556113c2fa4f0d85437815dca410ebb0cea060c8f09bb81ec1e35ff3440','executed-helper/stream_json_tables.py':'4161c2ecba5b5a3cdae2d7c71c6bc5c8fc11c4c0ec4bb56d22c36efe8b0caeec','transfer-spec.json':'42424d93eb65fecc507c1300c584f4090e8bbd66290af6fc426c67f104700ee1','reviewed-frontier.json':'38606e59d155f3b88dd0d426cb01a2aa1911cb9e1e0a82091bf4f3398b245acb','exact-baseline-requirements.json':'95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c','original/checkpoint/inventory.json':'5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216'}
for path,want in identities.items():need(digest(E/path)==want,'Immutable helper/map/input identity differs '+path)
sys.dont_write_bytecode=True;sys.path.insert(0,str(E/'executed-helper'));import extract
spec=read(E/'transfer-spec.json');frontier=read(E/'reviewed-frontier.json');baseline=read(E/'exact-baseline-requirements.json')
extract.check_spec(spec,frontier);inventory=extract.read_inventory(E/'original/checkpoint/inventory.json',spec['modules']);records=extract.qualify_records(spec,inventory,baseline,E)
need(records==read(E/'record-reconciliation.json'),'Fresh author original-record replay differs from extractor')
parts={}
for m,row in spec['modules'].items():
 source=E/'proof-source'/(m.replace('.','/')+'.lean');raw=source.read_bytes();need(hashlib.sha256(raw).hexdigest()==row['source_sha256'] and hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==row['source_git_blob'],'Frozen current source differs')
 for suffix,want in row['expected_artifacts'].items():
  path='original/checkpoint/subset/unit-vector-flows-lean/.lake/build/lib/lean/'+m.replace('.','/')+suffix
  need(digest(E/path)==want,'Actual original output differs');parts[path]=members[path]
for path,want in spec['configurations'].items():need(digest(E/'proof-source'/path)==want,'Frozen configuration differs')
status=read(E/'status.json');need(status['status']=='selected-original-families-physically-authenticated' and status['failure'] is None and status['source_commit']=='dc0622104da5c7c87f05c5b869f4b43d0650fbe2' and status['producer']['GITHUB_SHA']=='56e1a846f0d65b7ec1060c53a9e323143a7b9e38' and status['producer']['GITHUB_RUN_ID']=='48468451656' and status['compiler_invoked'] is False and status['cache_installed'] is False and status['git_writes'] is False,'Extractor status/scope differs')
report={'schema':'jain-0d075-three-family-author-physical-review/v1','status':'all-three-original-record-and-output-families-physically-authenticated','artifact':16367050632,'run':48468451656,'job':148886354774,'helper':'56e1a846f0d65b7ec1060c53a9e323143a7b9e38','source_commit':'dc0622104da5c7c87f05c5b869f4b43d0650fbe2','provider_zip_bytes':8382265,'provider_zip_sha256':digest(P/'provider.zip'),'inner_tar_sha256':expected,'raw_tar_sha256':rawhash,'raw_tar_bytes':count,'regular_members':len(members),'member_inventory_sha256':digest(E/'member-inventory.json'),'original_receipt_log_pairs':len(records['modules']),'normalized_original_inputs':len(records['original_input_union']),'actual_output_parts':len(parts),'actual_output_bytes':sum(x['bytes'] for x in parts.values()),'selected_original_members':len(spec['selected_checkpoint_members']),'full_original_inventory_sha256':identities['original/checkpoint/inventory.json'],'unchanged_baseline_sha256':identities['exact-baseline-requirements.json'],'replayed_helpers':identities,'records':records['modules'],'actual_parts':parts,'complete_gzip_footer':True,'limits':['Transport only; no Lean invocation, cache installation or consumer namespace admission.','The original full 1GB ZIP/TAR was checked by the reviewed hosted extractor; this local pass rehashes the resulting complete packet and all selected original bytes, without a second full-checkpoint download.','Every current14 consumer source/config/compiler/import/output and fresh audit gate remains required.']}
(P/'member-hashes.json').write_text(json.dumps(members,indent=2,sort_keys=True)+'\n');(P/'author-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['records','actual_parts','replayed_helpers']}));print('author_report_sha256',digest(P/'author-review.json'),'bytes',(P/'author-review.json').stat().st_size)
