import copy, hashlib, importlib.util, io, json, pathlib, shutil, subprocess, sys, tarfile, tempfile
sys.dont_write_bytecode=True
repo=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/trine-profile-breaking-20261209/unit-vector-flows-lean')
spec=importlib.util.spec_from_file_location('independent_trine_pack',repo/'tools/lean/trine_profile_breaking_pack_20261209.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
code_before=sha(repo/'tools/lean/trine_profile_breaking_pack_20261209.py');checks=[];success_detail={}
class Fixture:
 def __init__(self):
  self.temp=tempfile.TemporaryDirectory();self.root=pathlib.Path(self.temp.name);self.repo=self.root/'repo';self.repo.mkdir();self.state=self.root/'state';self.run=self.state/'runs'/'fresh';self.contribution=pathlib.Path('ci/lean/contributions/base.json');self.roots=sorted(m.OWNERS);self.audits=[m.PREFIX+'Audit'];self.spec={'action':m.ACTION,'roots':[x for x in self.roots if x not in self.audits],'audits':self.audits}
  names=[*[x.replace('.','/')+'.lean'for x in self.roots],*m.CONFIGS,'tools/lean/trine_profile_breaking_replay_20261209.py','tools/lean/trine_profile_breaking_pack_20261209.py','tools/lean/ci.py','tools/lean/lean_gate.py','.github/workflows/trine-profile-breaking-replay-20261209.yml',self.contribution.as_posix()]
  for n in names:p=self.repo/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text('synthetic fixture only: '+n+'\n')
  (self.repo/self.contribution).write_text(json.dumps(self.spec))
  subprocess.run(['git','init','-q',self.repo],check=True);subprocess.run(['git','add','.'],cwd=self.repo,check=True);subprocess.run(['git','-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-qm','synthetic fixture'],cwd=self.repo,check=True)
  self.source=subprocess.check_output(['git','rev-parse','HEAD'],cwd=self.repo,text=True).strip();self.plan={'source_commit':self.source,'roots':self.roots,'audits':self.audits};self.summary={'identity':{'configuration':{p:sha(self.repo/p)for p in m.CONFIGS},'compiler_sha256':'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'},'plan':self.plan,'status':'strict-roots-passed-review-required','exit_code':0};self.records=[]
 def write(self,p,d):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d))
 def complete(self):
  self.run.mkdir(parents=True)
  for module in self.roots:
   stem='strict/'+module.replace('.','/');outputs={}
   for part in m.PARTS:p=self.run/(stem+part);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(('synthetic fresh output '+module+' '+part).encode());outputs[stem+part]=sha(p)
   log=self.run/'logs'/(module+'.log');log.parent.mkdir(exist_ok=True);log.write_text('synthetic fixture log\n')
   self.records.append({'module':module,'status':'passed','exit_code':0,'inputs_stable':True,'compiler_command':['/fixture/lean','-DwarningAsError=true','-j1','-M10000'],'source_sha256':sha(self.repo/(module.replace('.','/')+'.lean')),'compiler_sha256':self.summary['identity']['compiler_sha256'],'outputs_sha256':outputs,'log_sha256':sha(log),'imports_sha256':{}})
  self.flush()
 def flush(self):
  self.write(self.run/'plan.json',self.plan);self.write(self.run/'summary.json',self.summary);self.write(self.run/'strict-results.json',{'audits':self.audits,'records':self.records});self.write(self.state/'latest.json',{'run':str(self.run),'status':self.summary['status']})
 def package(self):
  out=self.root/'artifact';m.package(self.repo,self.state,out,self.source,self.contribution);return out,json.loads((out/'manifest.json').read_text())
 def close(self):self.temp.cleanup()
def run(label,body,negative=False):
 f=Fixture()
 try:
  try:result=body(f)
  except ValueError:
   if not negative:raise
   checks.append(label);return
  if negative:raise AssertionError('Expected package rejection '+label)
  checks.append(label)
 finally:f.close()
def success(f):
 f.complete();out,manifest=f.package();assert manifest['successful_fresh_roots']==f.roots and manifest['remaining_failing_roots']==[] and manifest['build_status']=='strict-roots-passed-review-required'
 parts=[n for n in manifest['files']if n.startswith('run/strict/')];assert len(parts)==36
 with tarfile.open(out/'evidence.tar.gz','r:gz')as t:
  members=t.getmembers();assert len(members)==len({x.name for x in members})==len(manifest['files'])+1
  assert all(x.isfile() and not x.issym() and not x.islnk()for x in members)
  for item in members:
   if item.name=='manifest.json':continue
   b=t.extractfile(item).read();assert manifest['files'][item.name]=={'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
 success_detail.update(fresh_roots=6,output_companions=36,manifest_members=len(manifest['files']))
run('synthetic_six_success_roots_36_exact_companions_and_archive_manifest',success)
def partial(f):
 out,manifest=f.package();assert manifest['build_status']=='check-not-started' and manifest['successful_fresh_roots']==[] and manifest['remaining_failing_roots']==f.roots
run('honest_no_check_partial_failure_packet',partial)
def failed(f):
 f.complete();f.records[-1]['status']='failed';f.records[-1]['exit_code']=1;f.summary['status']='failed';f.summary['exit_code']=1;f.flush();out,manifest=f.package();assert len(manifest['successful_fresh_roots'])==5 and manifest['remaining_failing_roots']==[f.roots[-1]] and manifest['build_status']=='failed'
run('honest_one_failed_root_packet',failed)
def foreign(f):f.complete();other=f.root/'foreign';other.mkdir();f.write(f.state/'latest.json',{'run':str(other),'status':'strict-roots-passed-review-required'});f.package()
run('foreign_run_pointer_rejected',foreign,True)
def foreign_source(f):f.complete();f.plan['source_commit']='0'*40;f.flush();f.package()
run('foreign_run_source_rejected',foreign_source,True)
def linked(f):
 f.complete();p=f.run/('strict/'+f.roots[0].replace('.','/')+'.ir.sig');target=f.root/'same-bytes';target.write_bytes(p.read_bytes());p.unlink();p.symlink_to(target);f.package()
run('linked_owned_companion_rejected_even_same_bytes',linked,True)
def changed(f):f.complete();p=f.run/('strict/'+f.roots[0].replace('.','/')+'.olean');p.write_bytes(b'changed after receipt');f.package()
run('changed_owned_output_rejected',changed,True)
def missing(f):f.complete();(f.run/('strict/'+f.roots[0].replace('.','/')+'.olean.server')).unlink();f.package()
run('missing_owned_companion_rejected',missing,True)
def source_changed(f):f.complete();(f.repo/(f.roots[0].replace('.','/')+'.lean')).write_text('changed source');f.package()
run('source_git_blob_mutation_rejected',source_changed,True)
def oversized(f):
 old_limit=m.RAW_LIMIT;m.RAW_LIMIT=1
 try:f.package()
 finally:m.RAW_LIMIT=old_limit
run('uncompressed_size_bound_rejected',oversized,True)
def transfer(f):
 old_limit=m.TRANSFER_LIMIT;m.TRANSFER_LIMIT=1
 try:f.package()
 finally:m.TRANSFER_LIMIT=old_limit
run('transfer_size_bound_rejected',transfer,True)

def post_failure(f):
 f.complete();f.write(f.state/'failure-check.json',{'source_commit':f.source,'mathematical_acceptance':False,'operation':'check','status':'failed-or-interrupted','exception':'ValueError'});out,manifest=f.package();assert len(manifest['successful_fresh_roots'])==6 and manifest['remaining_failing_roots']==[] and manifest['recorded_run_status']=='strict-roots-passed-review-required' and manifest['build_status']=='invalidated-after-fresh-checks' and manifest['fresh_run_not_invalidated'] is False
run('post_strict_failure_invalidates_overall_success_retains_six_receipts',post_failure)
def partial_failure(f):
 f.write(f.state/'failure-prepare.json',{'source_commit':f.source,'mathematical_acceptance':False,'operation':'prepare','status':'failed-or-interrupted','exception':'SystemExit'});out,manifest=f.package();assert manifest['successful_fresh_roots']==[] and len(manifest['remaining_failing_roots'])==6 and manifest['build_status']=='failed-or-interrupted'
run('prepare_interruption_retains_honest_no_check_failure_packet',partial_failure)
def wrong_failure(f):
 f.write(f.state/'failure-check.json',{'source_commit':'0'*40,'mathematical_acceptance':False});f.package()
run('foreign_failure_source_rejected',wrong_failure,True)
def running(f):
 f.complete();f.summary['status']='running';f.flush();out,manifest=f.package();assert manifest['build_status']=='interrupted-with-unclosed-summary' and manifest['recorded_run_status']=='running'
run('unclosed_running_summary_remains_interrupted',running)

assert sha(repo/'tools/lean/trine_profile_breaking_pack_20261209.py')==code_before
report={'decision':'PASS_INDEPENDENT_SYNTHETIC_PACK_FIXTURES','reviewer':'trine_contract_review','packer_sha256':code_before,'checks':checks,'fixture_count':len(checks),'synthetic_success':success_detail,'limits':'Entirely synthetic temporary repositories/receipts/outputs; no actual Lean execution, namespace admission, hosted producer or mathematical acceptance. Size-bound tests temporarily lower the same enforcement thresholds to exercise rejection without creating huge files.'}
pathlib.Path('/tmp/independent_trine_pack_fixtures_20261209.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
