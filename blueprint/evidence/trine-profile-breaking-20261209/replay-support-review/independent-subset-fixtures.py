import argparse,base64,copy,hashlib,importlib.util,json,os,subprocess,tempfile,types,zipfile
from pathlib import Path
from unittest.mock import patch
repo=Path('/Users/n.ulyanov/.codex/worktrees/trine-profile-breaking-20261209/unit-vector-flows-lean')
helper=repo/'tools/lean/trine_profile_breaking_replay_20261209.py';initial=hashlib.sha256(helper.read_bytes()).hexdigest()
spec=importlib.util.spec_from_file_location('trine_subset_reviewed',helper);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
root=Path(tempfile.mkdtemp(prefix='trine-subset-review-',dir='/tmp')).resolve()
support=Path('/tmp/trine-review-immutable-base-support.py');assert hashlib.sha256(support.read_bytes()).hexdigest()==m.BASE_HELPER_SHA
m.activate_support(support)
zip_path=Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean/blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1/provider.zip')
assert zip_path.stat().st_size==m.BASE_PIN['bytes']and hashlib.sha256(zip_path.read_bytes()).hexdigest()==m.BASE_PIN['sha256']
state=root/'packet';(state/'qualification').mkdir(parents=True);(state/'downloads').mkdir()
result=m.executed_base_packet(zip_path,state)
assert m.read(state/'qualification/base-executed-binding.json')['source_commit']==m.BASE_SOURCE
print('PASS actual base packet: all99 payloads rehashed; extracted metadata/source controls only.',flush=True)
checks=[]
def rejects(name,call,needle=None):
 try:call()
 except (ValueError,KeyError)as e:
  if needle is not None:assert needle in str(e),(name,str(e),needle)
  checks.append(name)
 else:raise AssertionError('NOT REJECTED: '+name)
bad_support=root/'altered-support.py';bad_support.write_bytes(support.read_bytes()+b'\n# changed\n');rejects('immutable support drift',lambda:m.activate_support(bad_support),'differs')
extra_zip=root/'extra.zip';extra_zip.write_bytes(zip_path.read_bytes())
with zipfile.ZipFile(extra_zip,'a')as z:z.writestr('extra.json',b'{}')
bad_state=root/'bad-packet';(bad_state/'downloads').mkdir(parents=True);rejects('base ZIP extra member',lambda:m.executed_base_packet(extra_zip,bad_state),'ZIP inventory')
# Guard fixtures never execute git/network/compiler commands.
fixture=root/'guard';fixture.mkdir();contribution=Path('scope.json');scope={'action':m.ACTION,'roots':[x for x in m.OWNERS if not x.endswith('.Audit')],'audits':[m.PREFIX+'Audit']};(fixture/contribution).write_text(json.dumps(scope));source='a'*40
event={'pull_request':{'head':{'ref':m.BRANCH,'sha':source,'repo':{'full_name':m.REPOSITORY,'id':m.REPOSITORY_ID}},'base':{'ref':'main','repo':{'full_name':m.REPOSITORY,'id':m.REPOSITORY_ID}}}}
eventpath=fixture/'event.json';args=argparse.Namespace(repo=str(fixture),source=source,contribution=str(contribution))
env={'GITHUB_ACTIONS':'true','RUNNER_ENVIRONMENT':'github-hosted','GITHUB_REPOSITORY':m.REPOSITORY,'GITHUB_EVENT_NAME':'pull_request','GITHUB_EVENT_PATH':str(eventpath)}
def guard(value=event,changes=None,arguments=args):
 eventpath.write_text(json.dumps(value));e=dict(env);e.update(changes or {})
 with patch.dict(os.environ,e,clear=True),patch.object(m.platform,'system',return_value='Linux'),patch.object(m.platform,'machine',return_value='x86_64'),patch.object(m.subprocess,'check_output',return_value=(source+'\n').encode()),patch.object(m.subprocess,'check_call',return_value=0):return m.guard(arguments)
assert guard()[2]==scope
for name,key,value in [('fork name',('head','repo','full_name'),'other/fork'),('fork identity',('head','repo','id'),1),('source SHA',('head','sha'),'b'*40),('wrong branch',('head','ref'),'codex/other'),('wrong base',('base','ref'),'develop')]:
 bad=copy.deepcopy(event);current=bad['pull_request']
 for k in key[:-1]:current=current[k]
 current[key[-1]]=value;rejects(name,lambda bad=bad:guard(bad),'Unexpected')
rejects('wrong repository env',lambda:guard(changes={'GITHUB_REPOSITORY':'other/repo'}),'isolated')
rejects('nonhosted runner',lambda:guard(changes={'RUNNER_ENVIRONMENT':'self-hosted'}),'isolated')
rejects('wrong dispatch source',lambda:guard(changes={'GITHUB_EVENT_NAME':'workflow_dispatch','GITHUB_REF':'refs/heads/'+m.BRANCH,'GITHUB_SHA':'b'*40}),'dispatch')
bad=copy.deepcopy(scope);bad['roots'].append('JainFirst.Unexpected');(fixture/contribution).write_text(json.dumps(bad));rejects('extra owned root',lambda:guard(),'six-root');(fixture/contribution).write_text(json.dumps(scope))
# Actual current-controls and frozen-controls checks against a bounded synthetic Git tree.
controls=root/'controls';controls.mkdir();paths=(m.HELPER,m.PACKER,'tools/lean/ci.py','tools/lean/lean_gate.py',m.WORKFLOW,str(contribution))
for name in paths:
 p=controls/name;p.parent.mkdir(parents=True,exist_ok=True)
 p.write_bytes((repo/name).read_bytes() if name in m.COMMON_HASHES else b'# synthetic control-binding fixture\n')
subprocess.run(['git','init','-q',controls],check=True);subprocess.run(['git','add','-f','.'],cwd=controls,check=True);subprocess.run(['git','-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-qm','Synthetic read-only control binding fixture'],cwd=controls,check=True);head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=controls,text=True).strip()
binding=m.current_controls(controls,head,contribution);m.verify_controls(binding)
(controls/m.HELPER).write_text('# drift\n');rejects('current control Git blob drift',lambda:m.current_controls(controls,head,contribution),'differs');rejects('frozen control drift',lambda:m.verify_controls(binding),'changed')
print('PASS',len(checks),'packet/source/fork/control negative boundaries.',flush=True)
# Prefix subset gates: synthetic source data, no raw/compiled namespace materialization.
shared=root/'source.lean';shared.write_text('fixture source\n');raw=shared.read_bytes();h=hashlib.sha256(raw).hexdigest();blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
deps={'JainFirst.Fixture'+str(i):{'sha256':h,'git_blob':blob,'project_imports':[]}for i in range(3332)}
def upfront(dep=deps,extra=(),removed=()):
 nodes={name:{'root':m.LOGICAL_REPO,'source':shared,'imports':[]}for name in set(dep)|set(m.OWNERS)|set(extra)}
 for name in removed:nodes.pop(name,None)
 return m.admit(nodes,types.SimpleNamespace(),types.SimpleNamespace(),root/'old',{'dependencies':dep},root/'admission',{},root/'executed')
missing=dict(deps);missing.pop(next(iter(missing)));rejects('3331 dependencies',lambda:upfront(missing),'Dependency scope')
extra=dict(deps);extra['JainFirst.Extra']={};rejects('3333 dependencies',lambda:upfront(extra),'Dependency scope')
rejects('missing closure node',lambda:upfront(removed=[next(iter(deps))]),'closure differs');rejects('extra closure node',lambda:upfront(extra=['JainFirst.Extra']),'closure differs')
owned=dict(deps);owned.pop(next(iter(owned)));owned[m.OWNERS[0]]={};rejects('owner as dependency',lambda:upfront(owned),'Dependency scope')
base=dict(deps);base.pop(next(iter(base)));base['JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Main']={};rejects('base proof owner inclusion',lambda:upfront(base),'base proof owner')
# Run source equality predicates then stop at overlay rejection, without touching compiled paths.
nodes={name:{'root':m.LOGICAL_REPO,'source':shared,'imports':[]}for name in set(deps)|set(m.OWNERS)}
rebuilt=['JainFirst.Fixture0']+['JainFirst.OldOverlay'+str(i)for i in range(21)]
replay={'status':'bounded-dependency-replay-passed','rebuilt':rebuilt};old_read=m.read
with patch.object(m,'read',side_effect=lambda p:replay if Path(p).name=='dependency-replay.json'else old_read(p)):
 rejects('selected historical overlay',lambda:m.admit(nodes,types.SimpleNamespace(),types.SimpleNamespace(),root/'old',{'dependencies':deps,'source_replay':{'mandatory':rebuilt,'allowed_frontier':rebuilt}},root/'admission',{},root/'executed'),'unexpectedly requires an old overlay')
# External mismatch boundaries stop before any per-module file inspection; cache process calls are mocked.
external_state=root/'external';(external_state/'qualification').mkdir(parents=True);expected={'External.M'+str(i):{}for i in range(8295)}
def external(count=8292,replace=False,oldcount=8295):
 nodes={'External.M'+str(i):{'root':Path('/fixture/mathlib'),'imports':[]}for i in range(count)}
 if replace:nodes['External.Wrong']=nodes.pop('External.M0')
 table=dict(list(expected.items())[:oldcount])
 def reader(path):
  if Path(path).name=='lake-manifest.json':return{'packages':[{'name':'TauCeti','rev':'b'*40}]}
  if Path(path).name=='external-artifacts.json':return table
  return old_read(path)
 config=external_state/'qualification/lake-config.toml'
 if config.exists():config.unlink()
 with patch.object(m,'run_process',return_value=None),patch.object(m,'environment',return_value={}),patch.object(m,'read',side_effect=reader):return m.external(nodes,types.SimpleNamespace(),root/'old',external_state)
rejects('8291 external modules',lambda:external(8291),'expected strict subset');rejects('8293 external modules',lambda:external(8293),'expected strict subset');rejects('external wrong module at same count',lambda:external(replace=True),'expected strict subset');rejects('external baseline missing module',lambda:external(oldcount=8294),'expected strict subset')
# Forced-certificate and historical-recipe intersection gates, before receipt admission.
affected=set(sorted(deps)[:40]);rebuilt=['JainFirst.OldOverlay'+str(i)for i in range(22)]
dag={name:{'module':name,'source':str(shared),'source_sha256':h,'root':str(m.LOGICAL_REPO),'packageConfiguration':{},'packageOptions':[],'imports':[]}for name in nodes}
old=root/'prefix-old';executed=root/'prefix-executed';admission_state=root/'prefix-state'
legacy=types.SimpleNamespace(outputs=lambda output:[],package_configuration=lambda n:{},package_options=lambda module,n:[],configure_source_replay=lambda ns:affected)
for n in nodes.values():n['output']=root/'unused-output'
scope_for_prefix={'dependencies':deps,'source_replay':{'mandatory':rebuilt,'allowed_frontier':rebuilt,'affected':sorted(affected)}}
def prefix_read(path):
 path=Path(path)
 if path==old/'dependency-replay.json':return{'status':'bounded-dependency-replay-passed','rebuilt':rebuilt}
 if path==old/'source-dag-final.json':return{'nodes':{k:v for k,v in dag.items()if k in deps}}
 if path==executed/'qualification/current-source-dag.json':return dag
 if path==executed/'qualification/admission.json':return{'modules':{k:{}for k in deps}}
 return old_read(path)
def deeper(certset=affected,entries=None):
 authority=types.SimpleNamespace(table={'entries':entries if entries is not None else {f'JainFirst.OldRecipe{i}':{}for i in range(5)}})
 current=types.SimpleNamespace(**vars(legacy));current.configure_source_replay=lambda ns:certset
 with patch.object(m,'read',side_effect=prefix_read),patch.object(m,'sha',return_value=h),patch.object(m,'snapshot_certificates',return_value={}):
  return m.admit(nodes,current,authority,old,scope_for_prefix,admission_state,{},executed)
rejects('39 forced source certificates',lambda:deeper(set(sorted(affected)[:39])),'forced replay subset')
rejects('41 forced source certificates',lambda:deeper(affected|{sorted(deps)[40]}),'forced replay subset')
wrong40=(affected-{next(iter(affected))})|{sorted(deps)[40]};rejects('wrong40 source certificate subset',lambda:deeper(wrong40),'forced replay subset')
recipes={f'JainFirst.OldRecipe{i}':{}for i in range(4)};recipes[next(iter(deps))]={};rejects('selected exceptional historical recipe',lambda:deeper(entries=recipes),'exceptional resource recipe')
rejects('historical recipe baseline4instead5',lambda:deeper(entries={f'JainFirst.OldRecipe{i}':{}for i in range(4)}),'exceptional resource recipe')

# New driver gates stop before any run directory/compiler admission.
check_state=root/'check-guards';check_state.mkdir();(check_state/'prepared.json').write_text(json.dumps({'source_commit':source}))
check_spec={'audits':[m.PREFIX+'Audit']};valid_plan={'roots':list(m.OWNERS),'source_commit':source,'action':m.ACTION,'audits':check_spec['audits']}
def driver(plan=valid_plan,head_source=source):
 ci=types.SimpleNamespace(identity=lambda repo:{'compiler_sha256':m.COMPILER},plan=lambda *args,**kwargs:plan)
 with patch.object(m,'verify_frozen',return_value=None),patch.object(m,'command',return_value=head_source),patch.object(m,'load_module',return_value=ci):
  return m.check(args,fixture,check_state,check_spec)
bad_plan=dict(valid_plan,action='wrong-action');rejects('wrong fresh plan action',lambda:driver(bad_plan),'plan action/audit/scope/source')
bad_plan=dict(valid_plan,audits=[]);rejects('wrong fresh plan audit list',lambda:driver(bad_plan),'plan action/audit/scope/source')
rejects('wrong prepared logical HEAD',lambda:driver(head_source='b'*40),'Logical source changed')

assert hashlib.sha256(helper.read_bytes()).hexdigest()==initial,'Helper changed during read-only fixtures'
report={'schema':'trine-subset-independent-readonly-fixtures-20261209/v1','reviewer':'/root/trine_artifact_review/audit_expectations','helper_sha256':initial,'actual_base_provider_zip_sha256':m.BASE_PIN['sha256'],'actual_base_packet_rehashed_payloads':99,'negative_fixtures_passed':checks,'fixture_root':str(root),'raw_namespace_materialized':False,'compiler_or_workflow_launched':False}
(root/'review-report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
