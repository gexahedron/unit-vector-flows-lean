import base64, copy, hashlib, importlib.util, json, os, pathlib, subprocess, sys, tempfile, types
from unittest import mock
sys.dont_write_bytecode=True
repo=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean')
base=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean')
accepted=base/'blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1'
def load(name,path):
 s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
m=load('independent_initial_replay',repo/'tools/lean/initial_relative_chain_replay_20261209.py')
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
helper_hash=sha(repo/m.HELPER);checks=[];details={}
def rejects(label,fn):
 try:fn()
 except (ValueError,FileExistsError,subprocess.CalledProcessError):checks.append(label);return
 raise AssertionError('Expected rejection '+label)
for raw in ['{"x":1,"x":2}','{"x":NaN}','{"x":Infinity}','{"x":-Infinity}']:
 rejects('strict_json_'+raw,lambda r=raw:m.loads(r))
assert m.loads('{"x":[1,true,null]}')=={'x':[1,True,None]};checks.append('strict_json_valid')
support=m.activate_support(base/m.BASE_HELPER)
assert support.COMPILER==m.COMPILER and support.OWNERS!=m.OWNERS and m.verify_frozen.__globals__ is support.__dict__
checks.append('exact_source_bound_immutable_support_and_separate_owner_globals')
with tempfile.TemporaryDirectory() as tmp:
 root=pathlib.Path(tmp);path=root/'support.py';path.write_bytes((base/m.BASE_HELPER).read_bytes()+b'\n');rejects('changed_immutable_support_rejected',lambda:m.activate_support(path))
 path.unlink();path.symlink_to(base/m.BASE_HELPER);rejects('linked_immutable_support_rejected',lambda:m.activate_support(path))
 for i,name in enumerate(['../x','x/../y','/x','x//y','x/./y','x\\y','x:y','x\x00y','é','x'*1025]):rejects('canonical_negative_'+str(i),lambda n=name:m.canonical(n))
 state=root/'packet';(state/'downloads').mkdir(parents=True)
 packet=m.executed_base_packet(accepted/'provider.zip',state)
 manifest=m.read(packet/'manifest.json');binding=m.read(state/'qualification/base-executed-binding.json')
 assert len(manifest['files'])==99 and manifest['uncompressed_bytes']==72314764 and binding['artifact']==16329980048
 assert not (packet/'run/strict').exists() and not (packet/'source/JainFirst').exists()
 checks.append('all_99_real_base_members_rehashed_metadata_only_extraction')
 details['base_packet']={'files':99,'uncompressed_bytes':72314764,'provider_sha256':sha(accepted/'provider.zip'),'namespace_only':True}
 rejects('base_packet_reuse_rejected',lambda:m.executed_base_packet(accepted/'provider.zip',state))
 event=root/'event.json';args=types.SimpleNamespace(repo=str(repo),source=m.PROOF_SOURCE,contribution='ci/lean/contributions/initial-relative-chain-law-20261209.json')
 pr={'head':{'ref':m.BRANCH,'sha':args.source,'repo':{'id':m.REPOSITORY_ID,'full_name':m.REPOSITORY}},'base':{'ref':'main','repo':{'id':m.REPOSITORY_ID,'full_name':m.REPOSITORY}}}
 env={'GITHUB_ACTIONS':'true','RUNNER_ENVIRONMENT':'github-hosted','GITHUB_REPOSITORY':m.REPOSITORY,'GITHUB_EVENT_NAME':'pull_request','GITHUB_EVENT_PATH':str(event)}
 def guarded(data=None,env_update=None,head=None):
  event.write_text(json.dumps({'pull_request':pr if data is None else data}))
  with mock.patch.dict(os.environ,{**env,**(env_update or {})},clear=True),mock.patch.object(m.platform,'system',return_value='Linux'),mock.patch.object(m.platform,'machine',return_value='x86_64'),mock.patch.object(m.subprocess,'check_output',return_value=((head or args.source)+'\n').encode()),mock.patch.object(m.subprocess,'check_call',return_value=0):return m.guard(args)
 assert set(guarded()[2]['roots']+guarded()[2]['audits'])==set(m.OWNERS);checks.append('valid_exact_same_repository_pr_guard')
 for label,field,value in [('branch',('head','ref'),'foreign'),('head_sha',('head','sha'),'0'*40),('base_ref',('base','ref'),'foreign'),('head_repository_id',('head','repo','id'),1),('base_repository_id',('base','repo','id'),1),('head_repository_name',('head','repo','full_name'),'foreign/fork')]:
  data=copy.deepcopy(pr);row=data
  for k in field[:-1]:row=row[k]
  row[field[-1]]=value
  rejects('guard_rejects_'+label,lambda d=data:guarded(d))
 rejects('guard_rejects_foreign_checkout_head',lambda:guarded(head='0'*40))
 rejects('guard_rejects_self_hosted_environment',lambda:guarded(env_update={'RUNNER_ENVIRONMENT':'self-hosted'}))
 assert guarded(env_update={'GITHUB_EVENT_NAME':'workflow_dispatch','GITHUB_REF':'refs/heads/'+m.BRANCH,'GITHUB_SHA':args.source});checks.append('valid_dispatch_exact_event_source_guard')
 rejects('dispatch_event_source_mismatch',lambda:guarded(env_update={'GITHUB_EVENT_NAME':'workflow_dispatch','GITHUB_REF':'refs/heads/'+m.BRANCH,'GITHUB_SHA':'0'*40}))
 # Exercise both control copies in an isolated synthetic Git checkout using the real reviewed bytes.
 fixture=root/'git';fixture.mkdir()
 names=(m.HELPER,m.PACKER,'tools/lean/ci.py','tools/lean/lean_gate.py',m.WORKFLOW,args.contribution)
 for name in names:
  path=fixture/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes((repo/name).read_bytes())
 subprocess.run(['git','init','-q',fixture],check=True);subprocess.run(['git','add','.'],cwd=fixture,check=True);subprocess.run(['git','-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-qm','synthetic controls'],cwd=fixture,check=True)
 source=subprocess.check_output(['git','rev-parse','HEAD'],cwd=fixture,text=True).strip()
 assert len(m.current_controls(fixture,source,args.contribution)['files'])==6;checks.append('all_six_current_controls_exact_git_blob_binding')
 pack,frozen=m.bound_packer(fixture,source,args.contribution);assert len(frozen)==6 and pack.ACTION==m.ACTION;checks.append('early_failure_pack_bound_without_downloaded_support')
 p=fixture/'tools/lean/ci.py';raw=p.read_bytes();p.write_bytes(raw+b'\n')
 rejects('changed_common_checker_source_rejected',lambda:m.current_controls(fixture,source,args.contribution));rejects('changed_common_checker_early_packer_rejected',lambda:m.bound_packer(fixture,source,args.contribution));p.write_bytes(raw)
 p=fixture/args.contribution;raw=p.read_bytes();p.write_bytes(raw+b'\n');rejects('changed_current_manifest_git_blob_rejected',lambda:m.current_controls(fixture,source,args.contribution));p.write_bytes(raw)
 # Test actual executed-workflow Git blob role without making an API call.
 state2=root/'workflow';(state2/'qualification').mkdir(parents=True)
 content=(fixture/m.WORKFLOW).read_bytes();blob=hashlib.sha1(b'blob '+str(len(content)).encode()+b'\0'+content).hexdigest();response={'path':m.WORKFLOW,'encoding':'base64','sha':blob,'content':base64.b64encode(content).decode()}
 with mock.patch.dict(os.environ,{'GITHUB_WORKFLOW_SHA':'a'*40,'GITHUB_SHA':'b'*40},clear=True),mock.patch.object(m.subprocess,'check_output',return_value=json.dumps(response).encode()):
  m.executed_workflow(fixture,source,state2)
 assert m.read(state2/'qualification/executed-workflow-identity.json')['executed_workflow_commit']=='a'*40;checks.append('actual_executed_workflow_role_separate_from_head_source')
 changed=copy.deepcopy(response);changed['sha']='0'*40
 with mock.patch.dict(os.environ,{'GITHUB_WORKFLOW_SHA':'a'*40},clear=True),mock.patch.object(m.subprocess,'check_output',return_value=json.dumps(changed).encode()):rejects('executed_workflow_wrong_git_blob_rejected',lambda:m.executed_workflow(fixture,source,root/'wrong'))
 for module,expected in m.PROOF_HASHES.items():
  path=repo/(module.replace('.','/')+'.lean');assert sha(path)==expected
  assert subprocess.check_output(['git','show',m.PROOF_SOURCE+':'+path.relative_to(repo).as_posix()],cwd=repo)==path.read_bytes()
 checks.append('two_current_proof_files_exact_reviewed_original_git_bytes')
assert sha(repo/m.HELPER)==helper_hash
result={'decision':'PASS_INDEPENDENT_SOURCE_AND_DATA_FIXTURES','reviewer':'trine_contract_review','helper_sha256':helper_hash,'checks':checks,'fixture_count':len(checks),'details':details,'limits':'Read-only real base packet plus mocked API/host guard and temporary Git controls; no provider download, Linux namespace materialization, Lean compilation, launch or mathematical acceptance.'}
pathlib.Path('/tmp/independent_initial_replay_fixtures_20261209.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
