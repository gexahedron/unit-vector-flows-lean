import base64,collections,functools,hashlib,importlib.util,json,math,pathlib,re,subprocess,sys,tempfile,types,zipfile
sys.dont_write_bytecode=True
R=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/trine-profile-breaking-20261209/unit-vector-flows-lean');T=pathlib.Path('/tmp/jain-trine-actual-1446add9-independent');X=T/'extracted';O=pathlib.Path('/tmp/jain-base-breaking-47977004173-independent');B=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean/blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1');BX=B/'extracted'
SOURCE='1446add9bc0c4ef7c1ef123d4e1aa8cea727f53d';BASE='/workspace/scratch/33b22a72589c';LR=BASE+'/unit-vector-flows-lean';TC='/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux';COMP='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00';PREFIX='JainFirst.Unconditional.NativeTrineIndexTwoBreaking.';OWN={PREFIX+n for n in ('Input','Isolation','Profiles','Breaking','Check','Audit')};PARTS=('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig');ACTION='ordinary-low-dimensional-compactification--trine-index-two-breaking';WORKFLOW='.github/workflows/trine-profile-breaking-replay-20261209.yml'
sha=lambda b:hashlib.sha256(b).hexdigest()
def readj(p):
 def unique(rows):
  d={}
  for k,v in rows:assert k not in d;k not in d;d[k]=v
  return d
 return json.loads(pathlib.Path(p).read_bytes(),object_pairs_hook=unique,parse_constant=lambda v:(_ for _ in ()).throw(AssertionError('NonfiniteJSON')))
def jf(n):return readj(X/n)
def gitbytes(ref,path,cwd=R):return subprocess.check_output(['git','show',ref+':'+path],cwd=cwd)
def batchgit(ref,paths,cwd):
 paths=list(paths);raw=subprocess.check_output(['git','cat-file','--batch'],cwd=cwd,input=''.join(ref+':'+p+'\n'for p in paths).encode());off=0;out={}
 for p in paths:
  e=raw.index(b'\n',off);h=raw[off:e].split();assert len(h)==3 and h[1]==b'blob',(ref,p,h);size=int(h[2]);b=raw[e+1:e+1+size];assert raw[e+1+size:e+2+size]==b'\n';off=e+2+size;out[p]=(sha(b),h[0].decode())
 assert off==len(raw);return out
z=zipfile.ZipFile(O/'provider.zip');oldinv=json.loads(z.read('inventory.json'))
def ob(n):b=z.read(n);assert oldinv['files'][n]=={'bytes':len(b),'sha256':sha(b)},n;return b
def oj(n):return json.loads(ob(n))
rz=zipfile.ZipFile(O/'raw-export-provider.zip');rib=rz.read('inventory.json');assert sha(rib)=='2d1f1dff00973d665d4596296c91774c8f407378a8e2ee52589469b52a3a7649';ri=json.loads(rib)
# Preserve independent physically verified historical byte provenance without downloading/re-extracting it.
oldtransport=readj(B/'independent-verification/independent-original-transports.json') if (B/'independent-verification/independent-original-transports.json').exists()else readj('/tmp/jain-base-actual-48389201775-independent/independent-original-transports.json')
assert oldtransport['decision']=='PASS_ORIGINAL_TRANSPORT_BYTES_ONLY' and oldtransport['raw_provider']['all_selected_and_unselected_member_hashes_verified']
base_review=readj(B/'independent-artifact-acceptance.json');assert base_review['decision']=='PASS'
transport=readj(T/'independent-transport-verification.json');assert transport['decision']=='PASS_TRANSPORT_ONLY'and transport['provider_zip_sha256']=='e9497350dcd4d5e7c309369fbd8c7d30c6e9fff0bbcb3f6211f3b0f9f20e63b4'
manifest=readj(T/'manifest.json')
for p,row in manifest['files'].items():b=(X/p).read_bytes();assert len(b)==row['bytes']and sha(b)==row['sha256'],p
summary=jf('run/summary.json');plan=jf('run/plan.json');records=jf('run/strict-results.json')['records'];inherited=jf('run/strict-inherited.json');admission=jf('qualification/admission.json');dag=jf('qualification/current-source-dag.json');exact=jf('qualification/exact-imports.json');frozen=jf('qualification/frozen-inputs.json');controls=jf('qualification/current-controls.json');logical=jf('qualification/logical-controls.json');producer=jf('consumer/producer.json');api=readj(T/'api/terminal-run.json');job=readj(T/'api/terminal-job.json');art=readj(T/'api/terminal-artifact.json');merge=readj(T/'api/executed-workflow-commit.json');workflow=readj(T/'api/executed-workflow-response.json');roles=jf('qualification/executed-workflow-identity.json');bd=readj(BX/'qualification/current-source-dag.json');ba=readj(BX/'qualification/admission.json');be=readj(BX/'qualification/exact-imports.json')
assert api['id']==48401085557 and api['run_attempt']==1 and api['head_sha']==SOURCE and api['event']=='pull_request'and api['path']==WORKFLOW and api['conclusion']=='success'and api['repository']['id']==api['head_repository']['id']==1477884363
assert job['id']==148650668775 and job['run_id']==api['id']and job['conclusion']=='success'and all(x['conclusion']=='success'for x in job['steps'])
assert art['id']==16336875753 and art['size_in_bytes']==9759681 and art['digest']=='sha256:'+transport['provider_zip_sha256']
assert producer['source_commit']==SOURCE and producer['ci']['GITHUB_RUN_ID']=='48401085557'and producer['ci']['GITHUB_RUN_ATTEMPT']=='1'and producer['ci']['GITHUB_REPOSITORY']=='gexahedron/unit-vector-flows-lean'and producer['ci']=={k:manifest['producer'][k]for k in producer['ci']}
assert merge['sha']==roles['executed_workflow_commit']==manifest['producer']['GITHUB_WORKFLOW_SHA']==manifest['producer']['GITHUB_SHA']=='488a38e7bfe5fbed47827c0c4536af4e9d84fd3b' and [r['sha']for r in merge['parents']]==['14389c1bebb71335e2ad8bbecb51409c475c9fc8',SOURCE]
wb=base64.b64decode(workflow['content'].replace('\n',''),validate=True);assert wb==gitbytes(SOURCE,WORKFLOW)==(X/'source'/WORKFLOW).read_bytes();assert workflow['sha']==roles['workflow_git_blob']==hashlib.sha1(b'blob '+str(len(wb)).encode()+b'\0'+wb).hexdigest()and sha(wb)==roles['workflow_sha256']
assert roles['source_commit']==SOURCE and roles['workflow_ref']=='gexahedron/unit-vector-flows-lean/'+WORKFLOW+'@refs/pull/162/merge'
assert jf('qualification/executed-workflow-response.json')==workflow
assert summary['status']=='strict-roots-passed-review-required'and summary['exit_code']==0 and summary['plan']==plan and plan['source_commit']==SOURCE and set(plan['roots'])==OWN and plan['action']==ACTION and plan['audits']==[PREFIX+'Audit']and summary['acceptance']=='none'
assert summary['identity']['platform']=='Linux'and summary['identity']['architecture']=='x86_64'and summary['identity']['compiler_sha256']==COMP and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'in summary['identity']['compiler_version']
# Exact source, configuration and both actual control copies match Git, source gate and frozen inputs.
spec=oj('controls/expected-sources.json');configs={LR+'/'+p:h for p,h in spec['configuration_files'].items()}
for p,h in spec['configuration_files'].items():assert sha(gitbytes(SOURCE,p))==h==sha((X/'source'/p).read_bytes())==summary['identity']['configuration'][p]
sourcegate=readj(R/'blueprint/evidence/trine-profile-breaking-20261209/replay-support-review/independent-replay-support-review.json')
expected_controls={**sourcegate['reviewed_executable_source_sha256'],'tools/lean/ci.py':'8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be','tools/lean/lean_gate.py':'83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e'}
assert len(manifest['source_sha256'])==6 and plan['source_sha256']=={p[:-5].replace('/','.'):h for p,h in manifest['source_sha256'].items()}
for p,h in manifest['source_sha256'].items():assert sha(gitbytes(SOURCE,p))==h==sha((X/'source'/p).read_bytes())
for controlset in [controls,logical]:
 assert controlset['source_commit']==SOURCE and len(controlset['files'])==6
 for p,row in controlset['files'].items():
  b=gitbytes(SOURCE,p);assert b==(X/'source'/p).read_bytes()and sha(b)==row['sha256']==frozen[row['path']]and row['path']==controlset['repository_root']+'/'+p;assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==row['git_blob'];assert p not in expected_controls or sha(b)==expected_controls[p]
assert logical['repository_root']==LR and controls['repository_root'].startswith('/home/runner/work/')and producer['helper_sha256']==expected_controls['tools/lean/trine_profile_breaking_replay_20261209.py']
# Derive exact closure from independent actual-source owner imports and authenticated earlier DAG.
nh=readj(T/'independent-project-source-headers.json');assert nh['source_commit']==SOURCE and set(nh['modules'])==OWN
owner_rows={}
for m in OWN:
 p=m.replace('.','/')+'.lean';source=gitbytes(SOURCE,p).decode();imports=re.findall(r'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$',source)
 owner_rows[m]={'module':m,'root':LR,'source':LR+'/'+p,'source_sha256':manifest['source_sha256'][p],'packageConfiguration':{},'packageOptions':[],'imports':imports}
 assert dag[m]==owner_rows[m]and exact['modules'][m]=={'imports':nh['modules'][m]['imports'],'source_sha256':nh['modules'][m]['source_sha256']}
expected={};todo=list(OWN)
while todo:
 m=todo.pop()
 if m in expected:continue
 row=owner_rows.get(m,bd.get(m))
 if row is None:continue
 expected[m]=row;todo.extend(row['imports'])
assert dag==expected and len(dag)==11630
project={m for m,r in dag.items()if r['root']==LR};deps=project-OWN;external=set(dag)-project
assert len(project)==3338 and len(deps)==3332 and len(external)==8292 and deps<=set(spec['dependencies'])and not any(m.startswith('JainFirst.Unconditional.NativeBaseIndexTwoBreaking.')for m in deps)
assert len(set(oj('dependency-replay.json')['rebuilt']))==22 and not deps&set(oj('dependency-replay.json')['rebuilt'])and not deps&set(oj('controls/historical-recipes.json')['entries'])
assert admission['source_commit']==SOURCE and admission['project_dependencies']==3332 and admission['external_source_modules']==8292 and set(admission['owned_roots'])==OWN and set(admission['modules'])==deps and admission['compiler_sha256']==COMP and admission['old_dependency_overlay_modules']==admission['historical_recipe_modules']==[] and admission['mathematical_acceptance']is False and admission['lake_incremental_claim']is False
assert sha((X/'qualification/frozen-inputs.json').read_bytes())==admission['source_and_compiled_inputs_sha256']and sha((X/'qualification/exact-imports.json').read_bytes())==admission['exact_import_inventory_sha256']
assert set(exact['modules'])==set(dag)
for m in set(dag)-OWN:assert dag[m]==bd[m]and exact['modules'][m]==be['modules'][m]
for m,row in dag.items():assert [d[0]for d in exact['modules'][m]['imports']if d[0]in dag]==[d for d in row['imports']if d in dag]
paths={m:r['source'][len(LR)+1:]for m,r in dag.items()if m in project};pg=batchgit(SOURCE,paths.values(),R)
for m,p in paths.items():assert pg[p][0]==dag[m]['source_sha256']==frozen[dag[m]['source']]
for m in deps:row=spec['dependencies'][m];assert pg[row['path']]==(row['sha256'],row['git_blob'])and sorted({d for d in dag[m]['imports']if d in project})==row['project_imports']
lock={p['name']:p for p in json.loads(gitbytes(SOURCE,'lake-manifest.json'))['packages']};packageids=jf('qualification/package-identities.json');assert len(lock)==10 and set(lock)==set(packageids)
groups=collections.defaultdict(dict)
for m in external:
 row=dag[m];name=pathlib.PurePosixPath(row['root']).name;assert row['root']==LR+'/.lake/packages/'+name and packageids[name]=={'revision':lock[name]['rev'],'url':lock[name]['url']};groups[name][row['source'][len(row['root'])+1:]]=m
external_git_count=0;packageconfigs={}
for name,rows in groups.items():
 package=R/'.lake/packages'/name;assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=package,text=True).strip()==lock[name]['rev'];items=batchgit(lock[name]['rev'],rows,package)
 for p,m in rows.items():assert items[p][0]==dag[m]['source_sha256']==frozen[dag[m]['source']];external_git_count+=1
for row in dag.values():
 for p,h in row['packageConfiguration'].items():assert p not in packageconfigs or packageconfigs[p]==h;packageconfigs[p]=h
for p,h in packageconfigs.items():
 name,path=p[len(LR+'/.lake/packages/'):].split('/',1);assert sha(gitbytes(lock[name]['rev'],path,R/'.lake/packages'/name))==h==frozen[p]
assert external_git_count==8292 and len(packageconfigs)==27
# Every selected compiled dependency comes from the exact raw baseline (no overlay) or official external inventory.
expected_compiled={};external_inv=oj('ci-bootstrap/external-artifacts.json')
for m in deps:
 for part in PARTS:
  rel='unit-vector-flows-lean/.lake/build/lib/lean/'+m.replace('.','/')+part;expected_compiled[BASE+'/'+rel]=ri['files'][rel]['sha256']
for m in external:
 row=external_inv[m];assert row['source_sha256']==dag[m]['source_sha256']
 for part in PARTS:
  item=row['artifacts'][part];assert item['path']==dag[m]['root']+'/.lake/build/lib/lean/'+m.replace('.','/')+part;expected_compiled[item['path']]=item['sha256']
assert len(expected_compiled)==69744 and all(frozen[p]==h for p,h in expected_compiled.items())
assert set(admission['project_namespace_files'])=={p for p in expected_compiled if p.startswith(LR+'/.lake/build/lib/lean/')}and len(admission['project_namespace_files'])==19992
extgate=jf('qualification/external-cache.json');assert extgate['modules']==8292 and extgate['original_modules']==8295 and set(extgate['excluded_original_modules'])==set(external_inv)-external and extgate['all_six_original_parts_match']is True and extgate['proof_source_build_fallback']is False and extgate['original_inventory_sha256']==sha(ob('ci-bootstrap/external-artifacts.json'))
rawgate=jf('qualification/raw-stream.json');assert rawgate['all_members_rehashed']is True and rawgate['no_owned_outputs_restored']is True and rawgate['files']==33157 and rawgate['bytes']==3802860333 and rawgate['original_inventory_sha256']==sha(rib)and set(rawgate['selected_modules'])==deps and rawgate['missing_modules']==[]
# Independently revalidate original receipts, logs, exact command recipes, all40 source certificates and ordinary retries.
@functools.lru_cache(None)
def certhash(m):
 if m not in dag:payload={'builtin':m,'compiler':COMP}
 else:
  r=dag[m];payload={'module':m,'source':r['source'],'source_sha256':r['source_sha256'],'configuration':configs,'packageConfiguration':r['packageConfiguration'],'packageOptions':r['packageOptions'],'compiler':COMP,'imports':[[d,certhash(d)]for d in r['imports']]}
 return sha(json.dumps(payload,sort_keys=True,separators=(',',':')).encode())
def certificate(m):
 seen=set();todo=[m]
 while todo:
  n=todo.pop()
  if n in seen or n not in dag:continue
  seen.add(n);todo.extend(dag[n]['imports'])
 return {'schema':'recursive-source-dag-sha256-v1','module':m,'sha256':certhash(m),'source_modules':len(seen)}
tmp=pathlib.Path(tempfile.mkdtemp(prefix='trine-independent-recipes-'))
for name in oj('controls/control-files.json')['files']:(tmp/name).write_bytes(ob('controls/'+name))
s=importlib.util.spec_from_file_location('trine_independent_original_receipts',tmp/'original_receipts.py');legacy=importlib.util.module_from_spec(s);s.loader.exec_module(legacy);scope=oj('controls/original-producer-scope.json');legacy.REPO=pathlib.Path(LR);legacy.LEAN=pathlib.Path(TC)/'bin/lean';legacy.RECEIPTS=pathlib.Path(BASE)/'build/receipts';legacy.COMPILER_SHA=COMP;legacy.OWNED_STRICT_MODULES=set(scope['targets']);legacy.FROZEN_FRONTIER_RESOURCE_MODULES=set(scope['resource_adjustments']);legacy.FROZEN_FRESH_RESOURCE_MODULES=set(scope['fresh_resource_adjustments']);legacy.MEMORY_RETRY_SCHEMA='gexahedron.lean-memory-retry/v1';legacy.MEMORY_RETRY_MIB=10000;legacy.MEMORY_RETRY_AVAILABLE_MIB=12048;legacy.MAX_RETRY_RECEIPT_BYTES=4*1024*1024;legacy.MAX_RETRY_LOG_BYTES=4096;legacy.MEMORY_FAILURE_LOG=(b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter' (potential solution: increase memory consumption threshold)")
affected=set(spec['source_replay']['affected'])&deps;assert len(affected)==40 and set(admission['forced_source_certificate_modules'])==affected;certs={};histories={};oldfinal=oj('raw-namespace-final.json');stateprefix=controls['repository_root']+'/.trine-profile-breaking-replay-ci'
for m in sorted(deps):
 r=dag[m];qb=ob('original-receipts/'+m+'.json');q=json.loads(qb);log=ob('original-logs/'+m+'.log');assert sha(qb)==ri['files']['build/receipts/'+m+'.json']['sha256']
 inputs={r['source']:r['source_sha256'],**configs}
 for d in r['imports']:
  if d not in dag:continue
  dr=dag[d];inputs[dr['source']]=dr['source_sha256']
  for part in PARTS:inputs[dr['root']+'/.lake/build/lib/lean/'+d.replace('.','/')+part]=expected_compiled[dr['root']+'/.lake/build/lib/lean/'+d.replace('.','/')+part]
 outputs={LR+'/.lake/build/lib/lean/'+m.replace('.','/')+part:expected_compiled[LR+'/.lake/build/lib/lean/'+m.replace('.','/')+part]for part in PARTS}
 assert type(q['exit_code'])is int and q['exit_code']==0 and q['stable']is True and q['all_six_artifacts']is True and q.get('verificationKind')is None and q['module']==m and q['source_and_imports_before']==q['source_and_imports_after']==inputs and q['artifacts']==outputs and q['log_sha256']==sha(log)and q['compilerDistribution']=={'release':'v4.36.0','lean_binary_sha256':COMP},m
 node={'root':pathlib.Path(LR),'source':pathlib.Path(r['source']),'output':pathlib.Path(LR+'/.lake/build/lib/lean/'+m.replace('.','/')+'.olean')};memory=legacy.receipt_memory_mib(m,node,q)
 assert q['command']==legacy.compiler_command(m,node,q['warningAsError'],memory)and type(q['warningAsError'])is bool and q['cwd']==LR and q['packageOptions']==r['packageOptions']==legacy.package_options(m,node)and q['packageConfiguration']==r['packageConfiguration']=={},m
 cert=None
 if m in affected:
  cert=certificate(m);sr=q['sourceReplay'];assert sr['kind']=='fresh-compiler'and type(sr['strictInvocation'])is bool and sr['before']==sr['after']==cert==ba['modules'][m]['certificate']and q['warningAsError']==(sr['strictInvocation']or'-DwarningAsError=true'in r['packageOptions']);assert all(type(sr[k])in(int,float)and math.isfinite(sr[k])and sr[k]>0 for k in ['started_unix_time','finished_unix_time'])and sr['started_unix_time']<=sr['finished_unix_time'];certs[m]=cert
 if 'memoryRetry'in q:
  _,rb,lb=legacy.retry_embedded_failure(m,node,q['memoryRetry'])
  for kind,b in [('receipt',rb),('log',lb)]:
   p=q['memoryRetry']['history'][kind]['path'];assert p.startswith(BASE+'/build/receipts/history/')and sha(b)==ri['files'][p[len(BASE)+1:]]['sha256']==frozen[p];histories[p]=sha(b)
 rep=admission['modules'][m];previous=ba['modules'][m];assert rep=={'receipt_sha256':sha(qb),'log_sha256':sha(log),'source_sha256':r['source_sha256'],'certificate':cert,'origin':'authenticated-original','memory_mib':memory,'valid':True}
 for k in ['receipt_sha256','log_sha256','source_sha256','certificate','valid']:assert rep[k]==previous[k]
 assert oldfinal['modules'][m]['inputs']==inputs and oldfinal['modules'][m]['artifacts']==outputs
 assert frozen[stateprefix+'/downloads/old-proof/original-receipts/'+m+'.json']==sha(qb)and frozen[stateprefix+'/downloads/old-proof/original-logs/'+m+'.log']==sha(log)
assert jf('qualification/historical-recipes.json')['classifications']==[]and jf('qualification/historical-recipes.json')['table_sha256']==sha(ob('controls/historical-recipes.json'))
# Exact private fresh namespace and every new command/source/input/output/log lineage.
assert inherited['inputs_stable']is True and set(inherited['owned_roots'])==OWN and len(inherited['borrowed'])==19992
runpath=jf('consumer/latest.json')['run'];assert runpath.startswith(stateprefix+'/runs/')and runpath.count('/runs/')==1;strictroot=runpath+'/strict';namespace={}
for p,row in inherited['borrowed'].items():assert p.startswith(strictroot+'/JainFirst/')and row['source']in admission['project_namespace_files']and row['sha256']==expected_compiled[row['source']];namespace[row['source']]=row['sha256']
assert set(namespace)==set(admission['project_namespace_files'])
assert len(records)==len({r['module']for r in records})==6 and {r['module']for r in records}==OWN
order={r['module']:i for i,r in enumerate(records)};produced={}
for r in records:
 m=r['module'];p=m.replace('.','/')+'.lean';stem='strict/'+m.replace('.','/');assert r['status']=='passed'and type(r['exit_code'])is int and r['exit_code']==0 and r['inputs_stable']is True and r['compiler_sha256']==COMP and r['source_sha256']==manifest['source_sha256'][p]
 command=[TC+'/bin/lean','-DwarningAsError=true','-j1','-M10000','-o',runpath+'/'+stem+'.olean','-i',runpath+'/'+stem+'.ilean',LR+'/'+p];assert r['compiler_command']==r['command']==command
 assert set(r['outputs_sha256'])=={stem+part for part in PARTS}and sha((X/'run/logs'/(m+'.log')).read_bytes())==r['log_sha256']and all(order[d]<order[m]for d in dag[m]['imports']if d in OWN)
 for rel,h in r['outputs_sha256'].items():assert sha((X/'run'/rel).read_bytes())==h;produced[runpath+'/'+rel]=(m,h)
assert len(produced)==36
runtime={}
for r in oj('run-strict-results.json')['records']:
 for p,h in r['imports_sha256'].items():assert p not in runtime or runtime[p]==h;runtime[p]=h
rolescount=collections.Counter();uniques={};bookkeeping={}
for r in records:
 for p,h in r['imports_sha256'].items():
  if p in produced:m,expected=produced[p];assert expected==h and order[m]<order[r['module']];role='fresh-owned'
  elif p in inherited['borrowed']:row=inherited['borrowed'][p];assert row['sha256']==h==expected_compiled[row['source']];role='qualified-borrowed-project'
  elif p in expected_compiled:assert expected_compiled[p]==h==frozen[p];role='qualified-official-external'
  elif runtime.get(p)==h:
   assert p.startswith(TC+'/lib/lean/')or(p.startswith(LR+'/.lake/packages/mathlib/')and p.endswith(('.hash','.trace'))),p;role='pinned-runtime'if p.startswith(TC+'/lib/lean/')else'historical-external-bookkeeping'
  else:
   stem=LR+'/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/LinearAlgebra/Matrix/FiniteDimensional'
   assert p in {stem+part+'.hash'for part in PARTS}|{stem+'.trace'},p
   for part in PARTS:
    local=R/(stem+part)[len(LR)+1:];assert sha(local.read_bytes())==expected_compiled[stem+part]
   local=R/p[len(LR)+1:];body=local.read_bytes();assert sha(body)==h and not local.is_symlink();bookkeeping[p]={'bytes':len(body),'sha256':h,'base64':base64.b64encode(body).decode()};role='byte-verified-official-cache-bookkeeping'

  rolescount[role]+=1;assert p not in uniques or uniques[p]==(role,h);uniques[p]=(role,h)
report={'schema':'independent-trine-actual-artifact-admission-20261209/v1','decision':'PASS','reviewer':'trine_contract_review','action':ACTION,'source_commit':SOURCE,'source_sha256':manifest['source_sha256'],'producer':{'repository':'gexahedron/unit-vector-flows-lean','repository_id':1477884363,'run_id':48401085557,'run_attempt':1,'job_id':148650668775,'artifact_id':16336875753,'source_commit':SOURCE,'executed_workflow_commit':merge['sha'],'executed_merge_parents':[r['sha']for r in merge['parents']],'provider_zip_sha256':transport['provider_zip_sha256']},'counts':{'project_dependencies_requalified':len(deps),'project_sources_verified_at_actual_source_git_commit':len(project),'external_sources_verified_at_locked_git_commits':external_git_count,'current_source_dag_nodes':len(dag),'package_configuration_files_checked':len(packageconfigs),'current_recursive_certificates':len(certs),'historical_overlay_modules':0,'exceptional_historical_recipes':0,'qualified_project_companions':19992,'qualified_external_companions':49752,'qualified_companions_total':len(expected_compiled),'memory_retry_history_files_reconciled':len(histories),'fresh_roots':len(records),'owned_output_companions':len(produced),'direct_input_entries':sum(rolescount.values()),'unique_direct_input_artifacts':len(uniques),'direct_input_roles':dict(rolescount),'additional_bookkeeping_byte_samples':len(bookkeeping),'frozen_runtime_input_records':len(frozen),'manifest_payload_files':len(manifest['files']),'manifest_payload_bytes':manifest['uncompressed_bytes']},'checks':{'all_current_controls_source_and_logical_clones_exact_git_bound':True,'executed_workflow_actual_merge_blob_checked_separately_from_source_head':True,'complete_source_closure_independently_rederived_and_all_git_blobs_checked':True,'complete_import_flags_match_actual_owner_native436_headers_and_previous_exact_inherited_headers':True,'all3332_original_receipts_source_import_outputs_logs_compiler_recipes_revalidated_without_translation':True,'all40_recursive_certificates_recomputed_original_before_after_base_and_current_admission_equal':True,'no_original_overlay_or_exceptional_recipe_used':True,'all36_new_owned_companions_and_original_logs_verified':True,'all_six_exact_fresh_commands_and_topological_import_producer_links_checked':True,'full_private_borrowed_namespace_excludes_all_owned_outputs':True,'every_recorded_direct_input_hash_classified_and_bound':True,'actual_namespace_old_provider_api_and_exhaustive_frozen_roles':'separate-supplemental-verifier','lake_incremental_claim':False,'mathematical_acceptance':False},'limits':['Accepts only this exact successful six-root compiler/artifact packet on independently requalified inherited inputs; no whole-project fresh replay or Lake incremental acceptance.','Original raw/provider transports were physically independently verified earlier and reused read-only; no second large download or extraction. Selected source/receipt/inventory bytes are independently reread here.','Seven additional Mathlib Matrix.FiniteDimensional cache-bookkeeping files (.hash/.trace) match independently read physical bytes, preserved in a supplemental sample report. The six underlying companions independently match the original official inventory. These metadata files are conservatively recorded by common wildcard input hashing and are not imported by the plain Lean strict commands; no native-cache basis acceptance is inferred.','Current small packet omits borrowed compiled/runtime binaries; their frozen physical six-part hashes and source/currentness gates bind to authenticated prior inventories and executed reviewed controller. Direct runtime/bookkeeping import hashes additionally match authenticated original strict receipts.','Complete actual axiom-transcript and original mathematics reviews remain separate, and initial-local-relative-law still needs its separate authoritative acceptance before blueprint promotion.','No active metadata/source edits, commit, push, merge or publication by this verifier.']}
(T/'independent-bookkeeping-byte-samples.json').write_text(json.dumps({'decision':'PASS_ADDITIONAL_BOOKKEEPING_BYTES_ONLY','source_commit':SOURCE,'run_id':48401085557,'samples':bookkeeping,'scope':'Read-only byte samples from independently present exact official-cache companions; seven metadata files only, no native compiler execution or cache-basis acceptance. Underlying six compiler companion bytes equal authenticated official inventory. Plain Lean CLI imports qualified companions, while common wildcard input hashing additionally records bookkeeping.'},indent=2,sort_keys=True)+'\n');(T/'independent-actual-artifact-verification.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');(T/'independent-actual-certificates.json').write_text(json.dumps(certs,indent=2,sort_keys=True)+'\n');print(json.dumps(report['counts'],indent=2));print('PASS independent actual artifact/source/namespace/receipt verification.')
