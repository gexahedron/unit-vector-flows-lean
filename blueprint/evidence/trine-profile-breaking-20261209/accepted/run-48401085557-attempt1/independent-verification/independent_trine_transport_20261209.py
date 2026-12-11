"""Independent API/transport verification only. No namespace or proof acceptance."""
import argparse,hashlib,json,pathlib,re,stat,subprocess,tarfile,zipfile
REPO='gexahedron/unit-vector-flows-lean';REPO_ID=1477884363
WORKFLOW='.github/workflows/trine-profile-breaking-replay-20261209.yml'
ACTION='ordinary-low-dimensional-compactification--trine-index-two-breaking'
PREFIX='JainFirst.Unconditional.NativeTrineIndexTwoBreaking.'
OWNERS={PREFIX+n for n in ('Input','Isolation','Profiles','Breaking','Check','Audit')}
def require(ok,message):
 if not ok:raise ValueError(message)
def loads(raw):
 def pairs(rows):
  out={}
  for k,v in rows:require(k not in out,'Duplicate JSON key');out[k]=v
  return out
 return json.loads(raw,object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in ()).throw(ValueError('Nonfinite JSON')))
def shafile(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  for block in iter(lambda:f.read(1024*1024),b''):h.update(block)
 return h.hexdigest()
def canonical(name):
 require(isinstance(name,str) and 0<len(name)<=1024 and re.fullmatch(r'[A-Za-z0-9_./+@=-]+',name) and not name.startswith('/') and all(p not in ('','.','..')for p in name.split('/')),'Unsafe member path')
 return name
def store(path,value):path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')
def api(path):return loads(subprocess.check_output(['gh','api','repos/'+REPO+'/'+path]))
def producer(args,target):
 target.mkdir(parents=True,exist_ok=False);(target/'api').mkdir()
 run=api(f'actions/runs/{args.run}/attempts/{args.attempt}');jobs=api(f'actions/runs/{args.run}/attempts/{args.attempt}/jobs');art=api(f'actions/artifacts/{args.artifact}');job=api(f'actions/jobs/{args.job}')
 require(run['id']==args.run and run['run_attempt']==args.attempt==1 and run['head_sha']==args.source and run['path']==WORKFLOW and run['status']=='completed' and run['conclusion']=='success' and run['repository']['id']==run['head_repository']['id']==REPO_ID and run['repository']['full_name']==run['head_repository']['full_name']==REPO,'Actual producer identity differs')
 require(run['head_branch']=='codex/trine-profile-breaking-20261209' and run['event']in('pull_request','workflow_dispatch'),'Actual event or branch differs')
 require(jobs['total_count']==len(jobs['jobs'])==1 and jobs['jobs'][0]['id']==job['id']==args.job and job['run_id']==args.run and job['run_attempt']==args.attempt and job['conclusion']=='success' and job['status']=='completed','Actual job identity/status differs')
 names={r['name']:r for r in job['steps']}
 for name in ['Authenticate and qualify the raw dependency namespace','Freshly check all six owned implementation and audit roots','Package small source, receipt, audit and failure evidence','Preserve the small owned-proof evidence']:
  require(name in names and names[name]['conclusion']=='success','Required actual step did not pass: '+name)
 require(art['id']==args.artifact and art['name']==f'trine-profile-breaking-replay-20261209-{args.run}-{args.attempt}' and art['expired']is False and type(art['size_in_bytes'])is int and 0<art['size_in_bytes']<=151*1024**2 and art['digest']=='sha256:'+args.provider_sha256,'Actual artifact identity differs')
 ar=art['workflow_run'];require(ar['id']==args.run and ar['head_sha']==args.source and ar['repository_id']==ar['head_repository_id']==REPO_ID,'Actual artifact producer differs')
 for name,data in [('terminal-run',run),('terminal-attempt-jobs',jobs),('terminal-job',job),('terminal-artifact',art)]:store(target/'api'/(name+'.json'),data)
 path=target/'provider.zip';process=subprocess.Popen(['gh','api',f'repos/{REPO}/actions/artifacts/{args.artifact}/zip'],stdout=subprocess.PIPE)
 h=hashlib.sha256();count=0
 try:
  with path.open('xb') as f:
   for block in iter(lambda:process.stdout.read(1024*1024),b''):
    count+=len(block);require(count<=art['size_in_bytes'],'Provider exceeds authenticated size');h.update(block);f.write(block)
  require(process.wait()==0 and count==art['size_in_bytes'] and h.hexdigest()==args.provider_sha256,'Provider byte hash differs')
 finally:
  if process.poll()is None:process.kill();process.wait()
 store(target/'provider-download.json',{'run':args.run,'attempt':args.attempt,'job':args.job,'artifact':args.artifact,'source':args.source,'bytes':count,'sha256':h.hexdigest(),'authenticated_provider_only':True})
 return path

def verify(path,target,source):
 require(path.is_file() and not path.is_symlink(),'Provider missing/linked')
 extraction=target/'extracted';require(not extraction.exists(),'Refusing extraction reuse');extraction.mkdir()
 with zipfile.ZipFile(path) as z:
  infos=z.infolist();require(len(infos)==3 and {r.filename for r in infos}=={'evidence.tar.gz','evidence.sha256','manifest.json'} and all(not r.is_dir() and stat.S_IFMT(r.external_attr>>16)in(0,stat.S_IFREG)for r in infos),'Provider ZIP inventory/type differs');byname={r.filename:r for r in infos}
  require(byname['evidence.tar.gz'].file_size<=150*1024**2 and byname['evidence.sha256'].file_size<=128 and byname['manifest.json'].file_size<=4*1024**2,'Provider metadata/transfer bound exceeded')
  raw=z.read('manifest.json');manifest=loads(raw);mh=hashlib.sha256(raw).hexdigest();files=manifest['files']
  require(manifest['schema']=='trine-profile-breaking-replay-scoped-evidence-20261209/v1' and manifest['source_commit']==source and manifest['action']==ACTION and set(manifest['owned_roots'])==OWNERS and len(manifest['owned_roots'])==6 and manifest['audit_roots']==[PREFIX+'Audit'],'Manifest scope/source differs')
  require(manifest['build_status']==manifest['recorded_run_status']=='strict-roots-passed-review-required' and manifest['strict_results_present']is True and manifest['fresh_run_not_invalidated']is True and manifest['recorded_failures']==[] and set(manifest['successful_fresh_roots'])==OWNERS and len(manifest['successful_fresh_roots'])==6 and manifest['remaining_failing_roots']==[],'Artifact is not complete uninvalidated six-root success')
  require(manifest['borrowed_dependency_files_included']is False and manifest['raw_provider_archives_included']is False and manifest['lake_incremental_claim']is False and manifest['original_independent_reviewers_recovered']is False,'Unsupported transport/acceptance scope')
  require(0<len(files)<=512 and type(manifest['uncompressed_bytes'])is int and 0<manifest['uncompressed_bytes']<=512*1024**2 and sum(r['bytes']for r in files.values())==manifest['uncompressed_bytes'],'Uncompressed inventory bound differs')
  for name,row in files.items():
   canonical(name);require(type(row['bytes'])is int and row['bytes']>=0 and re.fullmatch(r'[0-9a-f]{64}',row['sha256']),'Invalid payload inventory row')
  checksum=z.read('evidence.sha256');require(re.fullmatch(rb'[0-9a-f]{64}  evidence\.tar\.gz\n',checksum),'Inner archive checksum shape differs');expected=checksum[:64].decode();inner=target/'evidence.tar.gz'
  h=hashlib.sha256()
  with z.open('evidence.tar.gz')as f,inner.open('xb')as output:
   for block in iter(lambda:f.read(1024*1024),b''):h.update(block);output.write(block)
  require(h.hexdigest()==expected,'Inner archive byte hash differs')
  (target/'manifest.json').write_bytes(raw);(target/'evidence.sha256').write_bytes(checksum)
 seen=set();total=0
 with tarfile.open(inner,'r|gz')as tar:
  for member in tar:
   name=canonical(member.name);require(name not in seen and member.isfile() and not member.issym() and not member.islnk() and not member.sparse and not any('sparse'in k.lower()for k in member.pax_headers),'Duplicate/nonregular/linked/sparse tar member');seen.add(name)
   row={'bytes':len(raw),'sha256':mh}if name=='manifest.json'else files.get(name);require(row is not None and row['bytes']==member.size,'Unknown or wrong-size tar member')
   dest=extraction/name;dest.parent.mkdir(parents=True,exist_ok=True);require(not dest.exists() and not any(p.is_symlink()for p in dest.parents if p==extraction or extraction in p.parents),'Linked/clobbered extraction path')
   h=hashlib.sha256();count=0
   with tar.extractfile(member)as f,dest.open('xb')as output:
    for block in iter(lambda:f.read(1024*1024),b''):
     count+=len(block);require(count<=row['bytes'],'Member exceeds declared bound');h.update(block);output.write(block)
   require(count==row['bytes'] and h.hexdigest()==row['sha256'],'Tar member bytes differ: '+name)
   if name!='manifest.json':total+=count
 require(seen==set(files)|{'manifest.json'} and total==manifest['uncompressed_bytes'],'Incomplete tar inventory')
 report={'schema':'independent-trine-provider-transport/v1','decision':'PASS_TRANSPORT_ONLY','source_commit':source,'provider_zip_sha256':shafile(path),'inner_archive_sha256':expected,'manifest_sha256':mh,'payload_files':len(files),'payload_bytes':total,'all_selected_and_unselected_member_bytes_rehashed':True,'exact_six_root_uninvalidated_manifest':True,'namespace_or_mathematical_acceptance':False}
 store(target/'independent-transport-verification.json',report);return report

def main():
 p=argparse.ArgumentParser();p.add_argument('--run',type=int,required=True);p.add_argument('--attempt',type=int,default=1);p.add_argument('--job',type=int,required=True);p.add_argument('--artifact',type=int,required=True);p.add_argument('--source',required=True);p.add_argument('--provider-sha256',required=True);p.add_argument('--target',type=pathlib.Path,required=True);args=p.parse_args()
 require(re.fullmatch(r'[0-9a-f]{40}',args.source) and re.fullmatch(r'[0-9a-f]{64}',args.provider_sha256),'Exact source and provider SHA required');path=producer(args,args.target);print(json.dumps(verify(path,args.target,args.source),indent=2))
if __name__=='__main__':main()
