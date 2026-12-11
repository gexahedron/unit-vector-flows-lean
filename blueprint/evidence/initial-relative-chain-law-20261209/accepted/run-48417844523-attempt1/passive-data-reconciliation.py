"""Passive actual-artifact/source/receipt reconciliation; executes no artifact code."""
from pathlib import Path, PurePosixPath
import json,hashlib,zipfile,base64,gzip,re,math,subprocess,collections
repo=Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean')
out=repo/'blueprint/evidence/initial-relative-chain-law-20261209/acceptance-candidate/run-48417844523-attempt1'
x=out/'extracted';logical='/workspace/scratch/33b22a72589c/unit-vector-flows-lean';base='/workspace/scratch/33b22a72589c'
compiler='/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
compiler_sha='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
source='70f879b8eedad0d8814643051272a71b029b7fcc';workflow='89e24caa5fef9db4cdf357f210a3a7e25f0e8762'
implementation='JainFirst.Pairwise.NativeAllStageRetainedConservation';audit='JainFirst.Unconditional.InitialRelativeChainLaw.Audit';owners={implementation,audit}
parts=('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig')
def sha_bytes(raw):return hashlib.sha256(raw).hexdigest()
def sha(path):
 h=hashlib.sha256()
 with Path(path).open('rb') as f:
  for block in iter(lambda:f.read(1024*1024),b''):h.update(block)
 return h.hexdigest()
def loads(raw):
 def unique(pairs):
  d={}
  for k,v in pairs:assert k not in d;k=str(k);d[k]=v
  return d
 def invalid(v):raise ValueError(v)
 return json.loads(raw,object_pairs_hook=unique,parse_constant=invalid)
def read(name):return loads((x/name).read_bytes())
def outputs(m):return [dag[m]['root']+'/.lake/build/lib/lean/'+m.replace('.','/')+p for p in parts]
git_reader=subprocess.Popen(['git','cat-file','--batch'],cwd=repo,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
git_cache={}
def gitraw(name):
 if name not in git_cache:
  git_reader.stdin.write((source+':'+name+'\n').encode());git_reader.stdin.flush()
  header=git_reader.stdout.readline().decode().strip().split();assert len(header)==3 and header[1]=='blob',header
  git_cache[name]=git_reader.stdout.read(int(header[2]));assert git_reader.stdout.read(1)==b'\n'
 return git_cache[name]
dag=read('qualification/current-source-dag.json');frozen=read('qualification/frozen-inputs.json');admission=read('qualification/admission.json');exact=read('qualification/exact-imports.json')
assert len(dag)==11625 and len(frozen)==88633 and sha(x/'qualification/frozen-inputs.json')==admission['source_and_compiled_inputs_sha256']
assert sha(x/'qualification/exact-imports.json')==admission['exact_import_inventory_sha256'] and sha(x/'consumer/ImportHeaders.lean')==exact['parser_sha256']==admission['actual_import_parser_sha256']
assert set(exact['modules'])==set(dag)
project={m for m,n in dag.items() if n['root']==logical};deps=project-owners;external=set(dag)-project
assert len(project)==3333 and len(deps)==3331 and len(external)==8292 and set(admission['modules'])==deps
assert admission['existing_owned_roots']==[implementation] and admission['new_owned_roots']==[audit] and admission['old_existing_owner_receipt_discharges_fresh_owner'] is False
assert not admission['old_dependency_overlay_modules'] and not admission['historical_recipe_modules']
assert len(admission['old_dependency_overlay_available'])==22 and len(admission['historical_recipe_available'])==5
assert admission['compiler_sha256']==compiler_sha and admission['source_commit']==source
for m,n in dag.items():
 assert n['module']==m and n['source_sha256']==frozen[n['source']]
 assert all(frozen[p]==h for p,h in n['packageConfiguration'].items())
 row=exact['modules'][m];assert row['source_sha256']==n['source_sha256']
 assert [i[0] for i in row['imports'] if i[0] in dag]==[i for i in n['imports'] if i in dag]
 if m in project:
  rel=n['source'][len(logical)+1:];raw=gitraw(rel);assert sha_bytes(raw)==n['source_sha256']
configs={logical+'/'+n:sha_bytes(gitraw(n)) for n in ('lean-toolchain','lakefile.toml','lake-manifest.json')}
assert all(frozen[p]==h for p,h in configs.items())
source_files={p.relative_to(x/'source').as_posix():p for p in (x/'source').rglob('*') if p.is_file()}
assert len(source_files)==11
for name,path in source_files.items():assert path.read_bytes()==gitraw(name)
control_bindings=[]
for name in ['qualification/current-controls.json','qualification/logical-controls.json']:
 binding=read(name);assert binding['source_commit']==source and len(binding['files'])==6
 for rel,row in binding['files'].items():
  raw=gitraw(rel);assert row['sha256']==sha_bytes(raw)==frozen[row['path']]
  assert row['git_blob']==hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
 control_bindings.append(binding)
wf=read('qualification/executed-workflow-identity.json');assert wf['source_commit']==source and wf['event_commit']==wf['executed_workflow_commit']==workflow
wfapi=loads((out/'api/executed-workflow-content.json').read_bytes());wraw=base64.b64decode(wfapi['content'].replace('\n',''),validate=True)
assert wraw==gitraw(wf['workflow_path']) and wfapi['sha']==wf['workflow_git_blob'] and sha_bytes(wraw)==wf['workflow_sha256']
assert read('qualification/executed-workflow-response.json')['sha']==wfapi['sha']
producer=read('consumer/producer.json');assert producer['source_commit']==source and producer['proof_source']=='c9582cb65a7071cc947e2654d7a3dbe921a23a90' and producer['ci']['GITHUB_WORKFLOW_SHA']==workflow and producer['ci']['GITHUB_SHA']==workflow
assert producer['ci']['GITHUB_RUN_ID']=='48417844523' and producer['ci']['GITHUB_RUN_ATTEMPT']=='1' and producer['ci']['GITHUB_REPOSITORY']=='gexahedron/unit-vector-flows-lean'
assert producer['helper_sha256']==sha(x/'source/tools/lean/initial_relative_chain_replay_20261209.py')
lock=loads(gitraw('lake-manifest.json'));identities=read('qualification/package-identities.json');assert len(identities)==len(lock['packages'])==10
for p in lock['packages']:
 assert identities[p['name']]=={'revision':p['rev'],'url':p['url']}
 local=repo/'.lake/packages'/p['name'];assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=local).decode().strip()==p['rev']
external_config_paths=set()
for m in external:
 n=dag[m];rel=n['source'][len(logical)+1:];assert sha(repo/rel)==n['source_sha256']
 for path,h in n['packageConfiguration'].items():
  assert sha(repo/path[len(logical)+1:])==h;external_config_paths.add(path)
assert len(external_config_paths)==27
# Only already-local historical ZIPs are read; none is downloaded or restored.
old_path=Path('/tmp/jain-base-breaking-47977004173-independent/provider.zip');raw_path=Path('/tmp/jain-base-breaking-47977004173-independent/raw-export-provider.zip')
assert sha(old_path)=='00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d'
assert sha(raw_path)=='47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544'
old=zipfile.ZipFile(old_path);rawzip=zipfile.ZipFile(raw_path);old_inventory=loads(old.read('inventory.json'))
raw_inventory_raw=rawzip.read('inventory.json');assert sha_bytes(raw_inventory_raw)=='2d1f1dff00973d665d4596296c91774c8f407378a8e2ee52589469b52a3a7649';raw_inventory=loads(raw_inventory_raw)
old_dag=loads(old.read('source-dag-final.json'));old_spec=loads(old.read('controls/expected-sources.json'));old_final=loads(old.read('raw-namespace-final.json'));original_scope=loads(old.read('controls/original-producer-scope.json'))
assert len(old_spec['dependencies'])==3570 and (set(dag)-set(old_dag['nodes']))=={audit} and owners&set(old_dag['nodes'])=={implementation}
assert all(n==old_dag['nodes'][m] for m,n in dag.items() if m!=audit)
assert deps<=set(old_spec['dependencies']) and not deps&owners and len(deps&set(loads(old.read('dependency-replay.json'))['rebuilt']))==0
policy=loads(old.read('controls/transitive-source-replay-policy.json'));memo={}
def affected(m):
 if m not in dag:return False
 if m in memo:return memo[m]
 memo[m]=m in policy['seeds'] or any(affected(d) for d in dag[m]['imports']);return memo[m]
affected_deps={m for m in deps if affected(m)};assert len(affected_deps)==39 and affected_deps==set(admission['forced_source_certificate_modules'])
indices={m:i for i,m in enumerate(dag)};certs={};bits={}
def certificate(m):
 if m in certs:return certs[m]
 if m not in dag:payload={'builtin':m,'compiler':compiler_sha};mask=0
 else:
  n=dag[m];pairs=[];mask=1<<indices[m]
  for d in n['imports']:pairs.append([d,certificate(d)]);mask|=bits[d]
  payload={'module':m,'source':n['source'],'source_sha256':n['source_sha256'],'configuration':configs,'packageConfiguration':n['packageConfiguration'],'packageOptions':n['packageOptions'],'compiler':compiler_sha,'imports':pairs}
 certs[m]=sha_bytes(json.dumps(payload,sort_keys=True,separators=(',',':')).encode());bits[m]=mask;return certs[m]
def certrow(m):return {'schema':'recursive-source-dag-sha256-v1','module':m,'sha256':certificate(m),'source_modules':bits[m].bit_count()}
expected_compiled={p for m in deps|external for p in outputs(m)};assert len(expected_compiled)==69738 and expected_compiled<=set(frozen)
expected_project={p for m in deps for p in outputs(m)};assert set(admission['project_namespace_files'])==expected_project and len(expected_project)==19986
excluded={p for m in owners for p in outputs(m)};assert excluded==set(admission['excluded_owned_compiled_paths']) and not excluded&set(frozen) and not excluded&expected_project
for m in deps:
 for p in outputs(m):
  oldrow=raw_inventory['files'][p[len(base)+1:]];assert oldrow['sha256']==frozen[p]
external_old=loads(old.read('ci-bootstrap/external-artifacts.json'));assert len(external_old)==8295 and external<set(external_old)
for m in external:
 n=dag[m];r=external_old[m];assert n['source_sha256']==r['source_sha256']
 for part,p in zip(parts,outputs(m)):assert r['artifacts'][part]['path']==p and r['artifacts'][part]['sha256']==frozen[p]
def oldread(n):
 b=old.read(n);e=old_inventory['files'][n];assert len(b)==e['bytes'] and sha_bytes(b)==e['sha256'];return b
high=set(original_scope['targets'])|set(original_scope['resource_adjustments'])|set(original_scope['fresh_resource_adjustments'])|{'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision','JainFirst.Floer.Cards.TorusAlgebraBaseChange','JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives','JainFirst.Floer.V4.PairExistence.StationaryStripTrace'}
def baseline_memory(m):return 10000 if m in high else 6144 if m=='JainFirst.DiscRotatingFredholm' else 4096
def recipe(m,memory,warning):
 stem=logical+'/.lake/build/lib/lean/'+m.replace('.','/')
 return [compiler,'-j1','-M'+str(memory)]+dag[m]['packageOptions']+(['-DwarningAsError=true'] if warning else [])+['-o',stem+'.olean','-i',stem+'.ilean',dag[m]['source']]
def times(q):
 c=q['ciExecution'];assert all(isinstance(c[k],str) and re.fullmatch('[1-9][0-9]*',c[k]) for k in ('GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT'))
 assert all(isinstance(c[k],str) and re.fullmatch('[0-9a-f]{40}',c[k]) for k in ('GITHUB_SHA','CONSERVATION_CI_WORKFLOW_SHA')) and c['GITHUB_SHA']==c['CONSERVATION_CI_WORKFLOW_SHA']
 a,b=c['started_unix_time'],c['finished_unix_time'];assert all(type(t) in (int,float) and math.isfinite(t) for t in (a,b)) and 0<a<=b;return a,b
retry_modules=[];module_rows={};history_hashes={}
for m in sorted(deps):
 row=admission['modules'][m];n=dag[m];rawq=oldread('original-receipts/'+m+'.json');q=loads(rawq);log=oldread('original-logs/'+m+'.log')
 assert row['receipt_sha256']==sha_bytes(rawq) and row['log_sha256']==sha_bytes(log)==q['log_sha256'] and row['source_sha256']==n['source_sha256'] and row['valid'] is True and row['origin']=='authenticated-original'
 prefix=control_bindings[0]['repository_root']+'/.initial-relative-chain-replay-ci/downloads/old-proof/'
 assert frozen[prefix+'original-receipts/'+m+'.json']==sha_bytes(rawq) and frozen[prefix+'original-logs/'+m+'.log']==sha_bytes(log)
 rawreceipt=raw_inventory['files']['build/receipts/'+m+'.json'];assert rawreceipt=={'bytes':len(rawq),'sha256':sha_bytes(rawq)}
 inputs={n['source']:n['source_sha256'],**configs}
 for d in n['imports']:
  if d in dag:
   assert d not in owners;inputs[dag[d]['source']]=dag[d]['source_sha256'];inputs.update({p:frozen[p] for p in outputs(d)})
 artifacts={p:frozen[p] for p in outputs(m)}
 assert q['source_and_imports_before']==q['source_and_imports_after']==inputs and q['artifacts']==artifacts and q['module']==m
 assert type(q['exit_code']) is int and q['exit_code']==0 and q['stable'] is True and q['all_six_artifacts'] is True and q.get('verificationKind') is None
 assert q['compilerDistribution']=={'release':'v4.36.0','lean_binary_sha256':compiler_sha} and q['cwd']==logical and q['packageOptions']==n['packageOptions'] and q['packageConfiguration']==n['packageConfiguration']
 memory=baseline_memory(m)
 if 'memoryRetry' in q:
  e=q['memoryRetry'];assert e['schema']=='gexahedron.lean-memory-retry/v1' and type(e['retry_number']) is int and e['retry_number']==1 and e['retry_memory_mib']==10000
  first_raw=base64.b64decode(e['failed_receipt_b64'],validate=True);firstlog=base64.b64decode(e['failed_log_b64'],validate=True);first=loads(first_raw)
  assert len(first_raw)<=4*1024**2 and len(firstlog)<=4096 and sha_bytes(first_raw)==e['failed_receipt_sha256'] and sha_bytes(firstlog)==e['failed_log_sha256']==first['log_sha256']
  assert firstlog.strip()==b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter' (potential solution: increase memory consumption threshold)"
  assert m not in set(original_scope['targets']) and memory in (4096,6144) and type(first['exit_code']) is int and first['exit_code']!=0 and first['stable'] is True and 'memoryRetry' not in first and 'verificationKind' not in first and first['module']==m
  assert e['baseline_memory_mib']==memory and first['command']==recipe(m,memory,False) and first['warningAsError'] is False
  assert first['source_and_imports_before']==first['source_and_imports_after']==inputs
  assert first['compilerDistribution']==q['compilerDistribution']
  assert all(q[k]==first[k] for k in ('cwd','warningAsError','packageOptions','packageConfiguration','compilerDistribution','environment_sha256'))
  start,finish=times(q);_,first_finish=times(first);assert e['retry_ci']==q['ciExecution'] and e['failed_ci']==first['ciExecution']
  assert all(q['ciExecution'][k]==first['ciExecution'][k] for k in ('GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA','CONSERVATION_CI_WORKFLOW_SHA'))
  a=e['admission'];assert type(a['other_workers']) is int and a['other_workers']==0 and type(a['available_memory_mib']) is int and a['available_memory_mib']>=12048 and first_finish<=a['unix_time']<=start
  for k,b in [('receipt',first_raw),('log',firstlog)]:
   r=e['history'][k];suffix='.json' if k=='receipt' else '.log';expected=base+'/build/receipts/history/'+m+'.'+e['failed_receipt_sha256']+suffix
   assert r=={'path':expected,'sha256':sha_bytes(b)} and frozen[expected]==sha_bytes(b) and raw_inventory['files'][expected[len(base)+1:]]=={'bytes':len(b),'sha256':sha_bytes(b)};history_hashes[expected]=sha_bytes(b)
  assert ('sourceReplay' in first)==('sourceReplay' in q)
  if 'sourceReplay' in q:
   b,a=first['sourceReplay'],q['sourceReplay'];assert all(b[k]==a[k] for k in ('kind','strictInvocation','before','after')) and b['finished_unix_time']<=e['admission']['unix_time']<=a['started_unix_time'] and a['started_unix_time']==start and finish<=a['finished_unix_time']
  retry_modules.append(m);memory=10000
 assert row['memory_mib']==memory and type(q['warningAsError']) is bool and q['command']==recipe(m,memory,q['warningAsError'])
 cert=None
 if m in affected_deps:
  cert=certrow(m);s=q['sourceReplay'];assert s['kind']=='fresh-compiler' and type(s['strictInvocation']) is bool and s['before']==s['after']==cert
  assert all(type(s[k]) in (int,float) and math.isfinite(s[k]) and s[k]>0 for k in ('started_unix_time','finished_unix_time')) and s['started_unix_time']<=s['finished_unix_time']
  assert q['warningAsError']==(s['strictInvocation'] or '-DwarningAsError=true' in n['packageOptions'])
 assert row['certificate']==cert and old_final['modules'][m]['inputs']==inputs and old_final['modules'][m]['artifacts']==artifacts
 module_rows[m]={'source_sha256':n['source_sha256'],'receipt_sha256':sha_bytes(rawq),'log_sha256':sha_bytes(log),'compiler_recipe_memory_mib':memory,'source_certificate':cert,'current_direct_input_count':len(inputs),'compiled_parts':6}
assert len(retry_modules)==254 and len(history_hashes)==508
control_files=loads(oldread('controls/control-files.json'))
for name,h in control_files['files'].items():assert sha_bytes(oldread('controls/'+name))==h
assert sha_bytes(oldread('controls/ImportHeaders.lean.txt'))==exact['parser_sha256']
old_control_frozen={p:h for p,h in frozen.items() if '/downloads/old-proof/controls/' in p}
assert len(old_control_frozen)==28
authenticated_old_controls=0
for p,h in old_control_frozen.items():
 name=p.split('/downloads/old-proof/')[1]
 if '/__pycache__/' not in name:
  assert sha_bytes(oldread(name))==h;authenticated_old_controls+=1
assert authenticated_old_controls==25
for name in ('ci-bootstrap/external-artifacts.json','dependency-replay.json','raw-namespace-final.json','source-dag-final.json'):
 assert frozen[prefix+name]==sha_bytes(oldread(name))
for path in (x/'qualification').rglob('*'):
 if path.is_file():
  suffix='/.initial-relative-chain-replay-ci/qualification/'+path.relative_to(x/'qualification').as_posix()
  candidates=[h for p,h in frozen.items() if p.endswith(suffix)]
  if candidates:assert len(candidates)==1 and candidates[0]==sha(path)
oldstrict=loads(oldread('run-strict-results.json'));stdlib={p:h for r in oldstrict['records'] for p,h in r['imports_sha256'].items() if p.startswith(str(PurePosixPath(compiler).parents[1])+'/lib/lean/')}
records=read('run/strict-results.json')['records'];assert len(records)==2 and {r['module'] for r in records}==owners
plan=read('run/plan.json');summary=read('run/summary.json');assert plan['source_commit']==source and set(plan['roots'])==owners and summary['plan']==plan and summary['status']=='strict-roots-passed-review-required' and summary['exit_code']==0
assert summary['identity']['platform']=='Linux' and summary['identity']['architecture']=='x86_64' and summary['identity']['compiler_sha256']==compiler_sha
strict_artifacts={p:h for r in records for p,h in r['outputs_sha256'].items()};assert len(strict_artifacts)==12
runprefix=read('consumer/latest.json')['run'];roles=collections.Counter();strict_rows={}
borrowed=read('run/strict-inherited.json');assert borrowed['inputs_stable'] is True and set(borrowed['owned_roots'])==owners and len(borrowed['borrowed'])==19986
assert {r['source'] for r in borrowed['borrowed'].values()}==expected_project
for p,r in borrowed['borrowed'].items():assert r['sha256']==frozen[r['source']] and p.startswith(runprefix+'/strict/') and r['source'] not in excluded
for r in records:
 m=r['module'];assert r['status']=='passed' and type(r['exit_code']) is int and r['exit_code']==0 and r['inputs_stable'] is True and r['compiler_sha256']==compiler_sha
 assert r['source_sha256']==sha_bytes(gitraw(m.replace('.','/')+'.lean'))
 assert r['command']==r['compiler_command']==[compiler,'-DwarningAsError=true','-j1','-M10000','-o',runprefix+'/strict/'+m.replace('.','/')+'.olean','-i',runprefix+'/strict/'+m.replace('.','/')+'.ilean',logical+'/'+m.replace('.','/')+'.lean']
 assert set(r['outputs_sha256'])=={'strict/'+m.replace('.','/')+p for p in parts}
 for p,h in r['outputs_sha256'].items():assert sha(x/'run'/p)==h
 log=x/'run/logs'/(m+'.log');assert sha(log)==r['log_sha256']
 for p,h in r['imports_sha256'].items():
  if p in borrowed['borrowed']:
   b=borrowed['borrowed'][p];assert b['sha256']==h==frozen[b['source']];roles['qualified_inherited_companion']+=1
  elif p.startswith(runprefix+'/'):
   rel=p[len(runprefix)+1:];assert strict_artifacts[rel]==h and m==audit and implementation.replace('.','/') in rel;roles['fresh_implementation_companion']+=1
  elif p in frozen:assert frozen[p]==h;roles['qualified_inherited_companion']+=1
  else:assert stdlib[p]==h;roles['pinned_toolchain_companion_correlated_to_original_fresh_receipts']+=1
 strict_rows[m]={'source_sha256':r['source_sha256'],'log_sha256':r['log_sha256'],'output_count':6,'direct_input_entries':len(r['imports_sha256']),'elapsed_seconds':r['elapsed_seconds']}
assert roles=={'qualified_inherited_companion':18,'pinned_toolchain_companion_correlated_to_original_fresh_receipts':18,'fresh_implementation_companion':6}
borrowed=read('run/strict-inherited.json');assert borrowed['inputs_stable'] is True and set(borrowed['owned_roots'])==owners and len(borrowed['borrowed'])==19986
assert {r['source'] for r in borrowed['borrowed'].values()}==expected_project
for p,r in borrowed['borrowed'].items():assert r['sha256']==frozen[r['source']] and p.startswith(runprefix+'/strict/') and r['source'] not in excluded
auditlog=(x/'run/logs'/(audit+'.log')).read_text();rows={tag:[loads(m.group(1)) for m in re.finditer('INITIAL_RELATIVE_CHAIN_LAW_'+tag+r' (\{[^\n]*\})',auditlog)] for tag in ('PUBLIC','AXIOMS','ORIGIN','TOTAL')}
assert len(rows['PUBLIC'])==7 and len(rows['AXIOMS'])==20 and len(rows['ORIGIN'])==len(rows['TOTAL'])==1
expected_public={r['name']:r['kind'] for r in loads((repo/'blueprint/evidence/initial-relative-chain-law-20261209/original-source-inventory.json').read_bytes())['source_public_heads']}
assert {r['name']:r['kind'] for r in rows['PUBLIC']}==expected_public and len({r['name'] for r in rows['AXIOMS']})==20
assert all(r['module']==implementation and r['private'] is False and set(r['axioms'])<={'propext','Classical.choice','Quot.sound'} for r in rows['AXIOMS'])
assert rows['TOTAL'][0]['declarations']==20 and rows['TOTAL'][0]['private']==0 and rows['TOTAL'][0]['required_public']==7
report={'schema':'initial-law-actual-passive-data-reconciliation-20261210/v1','reviewer':'/root/trine_artifact_review','reviewer_authored_controls':True,'decision':'EXECUTED_EVIDENCE_CANDIDATE_RECONCILED_NOT_INDEPENDENT_ACCEPTANCE','source_commit':source,'actual_executed_workflow_commit':workflow,'workflow_identity_obtained_from_producer_then_API_verified':True,'run_id':48417844523,'run_attempt':1,'job_id':148710696277,'artifact_id':16342343621,'source_control_and_API_roles_separate':True,'fresh_roots':strict_rows,'actual_audit_total':rows['TOTAL'][0],'inherited_project_modules':3331,'external_modules':8292,'inherited_compiled_companions':69738,'project_private_borrowed_companions':19986,'inherited_original_receipts_and_logs':3331,'original_memory_retry_modules':254,'original_memory_retry_history_files':508,'forced_inherited_recursive_source_certificates':39,'old_overlay_selected':0,'exceptional_historical_recipes_selected':0,'existing_implementation_six_cached_companions_excluded':True,'existing_implementation_old_receipt_not_reused_for_fresh_owner':True,'actual_source_DAG_nodes':11625,'actual_header_parser_all_nodes_bound':True,'frozen_input_bindings':88633,'current_and_logical_Git_bound_controls':12,'authenticated_original_controls':25,'incidental_python_cache_stability_only':3,'all_current_external_sources_rehashed_against_own_locked_package_checkout':8292,'locked_package_revisions':10,'package_configuration_bytes_rehashed':27,'strict_input_occurrence_roles':dict(roles),'owned_outputs':12,'independent_acceptance':False,'mathematical_acceptance':False,'no_compile_namespace_materialization_receipt_translation_or_provider_download':True,'historical_original_ZIPs_reused_read_only':[str(old_path),str(raw_path)],'semantic_boundary':'Pretty types and structural fingerprints are not semantic certificates. Independent actual original-contract/evidence acceptance and current-main integration checks remain required.'}
(out/'inherited-module-reconciliation.json').write_text(json.dumps(module_rows,sort_keys=True,indent=2)+'\n')
(out/'actual-data-reconciliation.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
print(json.dumps(report,sort_keys=True))
