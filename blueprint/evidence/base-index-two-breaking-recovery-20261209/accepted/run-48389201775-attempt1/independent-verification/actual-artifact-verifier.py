import base64,collections,functools,hashlib,importlib.util,json,math,pathlib,subprocess,sys,tempfile,types,zipfile
sys.dont_write_bytecode=True
R=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean');S=R/'blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1';X=S/'extracted';T=pathlib.Path('/tmp/jain-base-actual-48389201775-independent');O=pathlib.Path('/tmp/jain-base-breaking-47977004173-independent');SOURCE='302100deefd4ac931e732174e2081ee67ed6f142';BASE='/workspace/scratch/33b22a72589c';LR=BASE+'/unit-vector-flows-lean';TC='/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux';COMP='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00';PREFIX='JainFirst.Unconditional.NativeBaseIndexTwoBreaking.';OWN={PREFIX+n for n in ['KernelBound','Isolation','Smooth','Profiles','Main','Consumer','Audit','CompleteAudit']};PARTS=('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig');ACTION='ordinary-low-dimensional-compactification--base-index-two-breaking'
def sha(b):return hashlib.sha256(b).hexdigest()
def readj(p):
 def unique(pairs):
  d={}
  for k,v in pairs:assert k not in d;k not in d;d[k]=v
  return d
 return json.loads(pathlib.Path(p).read_bytes(),object_pairs_hook=unique,parse_constant=lambda v:(_ for _ in ()).throw(AssertionError('NonfiniteJSON')))
def jf(n):return readj(X/n)
def gitbytes(ref,path,cwd=R):return subprocess.check_output(['git','show',ref+':'+path],cwd=cwd)
def batch_git(ref,paths,cwd):
 paths=list(paths);raw=subprocess.check_output(['git','cat-file','--batch'],cwd=cwd,input=''.join(ref+':'+p+'\n'for p in paths).encode());off=0;out={}
 for p in paths:
  e=raw.index(b'\n',off);h=raw[off:e].split();assert len(h)==3 and h[1]==b'blob',(ref,p,h);size=int(h[2]);b=raw[e+1:e+1+size];assert raw[e+1+size:e+2+size]==b'\n';off=e+2+size;out[p]=(sha(b),h[0].decode())
 assert off==len(raw);return out
oldz=zipfile.ZipFile(O/'provider.zip');oldinv=json.loads(oldz.read('inventory.json'))
def oldb(n):
 b=oldz.read(n);assert oldinv['files'][n]=={'bytes':len(b),'sha256':sha(b)},n;return b
def oldj(n):return json.loads(oldb(n))
rawz=zipfile.ZipFile(O/'raw-export-provider.zip');rib=rawz.read('inventory.json');assert sha(rib)=='2d1f1dff00973d665d4596296c91774c8f407378a8e2ee52589469b52a3a7649';ri=json.loads(rib)
transport=readj(T/'independent-original-transports.json');assert transport['decision']=='PASS_ORIGINAL_TRANSPORT_BYTES_ONLY' and transport['raw_provider']['all_selected_and_unselected_member_hashes_verified'];assert readj(S/'independent-transport-verification.json')['all_original_member_hashes_verified']
manifest=readj(S/'manifest.json');assert manifest['source_commit']==SOURCE and manifest['build_status']=='strict-roots-passed-review-required'and manifest['remaining_failing_roots']==[] and set(manifest['owned_roots'])==OWN
assert manifest['borrowed_dependency_files_included']is False and manifest['raw_provider_archives_included']is False and manifest['lake_incremental_claim']is False and manifest['original_independent_reviewers_recovered']is False
# Current original packet remains physically unchanged after safe extraction.
for p,r in manifest['files'].items():b=(X/p).read_bytes();assert len(b)==r['bytes']and sha(b)==r['sha256'],p
spec=oldj('controls/expected-sources.json');deps=set(spec['dependencies']);assert len(deps)==3570 and not deps&OWN
summary=jf('run/summary.json');plan=jf('run/plan.json');records=jf('run/strict-results.json')['records'];inherited=jf('run/strict-inherited.json');admission=jf('qualification/admission.json');dag=jf('qualification/current-source-dag.json');exact=jf('qualification/exact-imports.json');frozen=jf('qualification/frozen-inputs.json');controls=jf('qualification/current-controls.json');producer=jf('consumer/producer.json');api=readj(S/'api/terminal-run.json');job=readj(S/'api/terminal-job.json');art=readj(S/'api/terminal-artifact.json');merge=readj(S/'api/executed-workflow-commit.json');workflow=readj(S/'api/executed-workflow-response.json');roles=jf('qualification/executed-workflow-identity.json')
assert api['id']==48389201775 and api['run_attempt']==1 and api['conclusion']=='success'and api['head_sha']==SOURCE and api['event']=='pull_request'and api['path']=='.github/workflows/base-breaking-recovery-20261209.yml';assert api['repository']['id']==api['head_repository']['id']==1477884363
assert job['id']==148608002118 and job['run_id']==api['id']and job['conclusion']=='success'and all(x['conclusion']=='success'for x in job['steps']);assert art['id']==16329980048 and art['size_in_bytes']==11863226 and art['digest']=='sha256:bd649b0c9bf80bba3f5543bc45b0b0aa0071f7bcbcd8c31419f454cd4d9cba6e'
assert producer['source_commit']==SOURCE and producer['ci']['GITHUB_RUN_ID']=='48389201775'and producer['ci']['GITHUB_RUN_ATTEMPT']=='1'and producer['ci']['GITHUB_REPOSITORY']=='gexahedron/unit-vector-flows-lean';assert producer['ci']=={k:manifest['producer'][k]for k in producer['ci']}
assert merge['sha']==roles['executed_workflow_commit']==manifest['producer']['GITHUB_WORKFLOW_SHA']==manifest['producer']['GITHUB_SHA']=='3ba41da38d9ba3479885c9b3f994891c4361ba78';assert len(merge['parents'])==2 and merge['parents'][1]['sha']==SOURCE
wb=base64.b64decode(workflow['content'].replace('\n',''),validate=True);assert wb==gitbytes(SOURCE,'.github/workflows/base-breaking-recovery-20261209.yml')==(X/'source/.github/workflows/base-breaking-recovery-20261209.yml').read_bytes();assert workflow['sha']==roles['workflow_git_blob']==hashlib.sha1(b'blob '+str(len(wb)).encode()+b'\0'+wb).hexdigest();assert roles['workflow_sha256']==sha(wb) and roles['source_commit']==SOURCE
assert summary['status']=='strict-roots-passed-review-required'and type(summary['exit_code'])is int and summary['exit_code']==0 and summary['plan']==plan and plan['source_commit']==SOURCE and set(plan['roots'])==OWN and plan['action']==ACTION and summary['prerequisite_status']=='independently-qualified-raw-namespace-no-Lake-claim'
assert summary['identity']['platform']=='Linux'and summary['identity']['architecture']=='x86_64'and summary['identity']['compiler_sha256']==COMP and '4.36.0'in summary['identity']['compiler_version']and '611c117'in summary['identity']['compiler_version']
for p,h in spec['configuration_files'].items():assert sha(gitbytes(SOURCE,p))==h==sha((X/'source'/p).read_bytes())==summary['identity']['configuration'][p]
for p,h in manifest['source_sha256'].items():assert sha(gitbytes(SOURCE,p))==h==sha((X/'source'/p).read_bytes());assert plan['source_sha256'][p[:-5].replace('/','.')]==h
assert len(manifest['source_sha256'])==8
# All current controls are exact committed blobs, and were in the frozen runtime inputs.
assert controls['source_commit']==SOURCE and len(controls['files'])==6
for p,row in controls['files'].items():
 b=gitbytes(SOURCE,p);assert b==(X/'source'/p).read_bytes()and sha(b)==row['sha256']==frozen[row['path']];assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==row['git_blob'];assert row['path']==controls['repository_root']+'/'+p
assert producer['helper_sha256']==controls['files']['tools/lean/base_breaking_recovery_20261209.py']['sha256']=='11a0353a8c20769e38c57126e9dce67948464885613e9af2f25f975043c94d28'
assert admission['source_commit']==SOURCE and admission['status']=='namespace-qualified-for-fresh-owned-checks'and admission['project_dependencies']==3570 and admission['external_source_modules']==8295 and set(admission['owned_roots'])==OWN and admission['compiler_sha256']==COMP and admission['lake_incremental_claim']is False and admission['mathematical_acceptance']is False and admission['old_independent_reviewers_recovered']is False
assert sha((X/'qualification/frozen-inputs.json').read_bytes())==admission['source_and_compiled_inputs_sha256'];assert sha((X/'qualification/exact-imports.json').read_bytes())==admission['exact_import_inventory_sha256'];assert admission['actual_import_parser_sha256']==exact['parser_sha256']==sha(oldb('controls/ImportHeaders.lean.txt'))
old_dag=oldj('source-dag-final.json');assert set(dag)==set(old_dag['nodes'])|{PREFIX+'CompleteAudit'}and len(dag)==11873
for m,row in old_dag['nodes'].items():assert dag[m]==row,m
assert {m for m,r in dag.items()if r['root']==LR}==deps|OWN
# Source Git objects, not local compiler cache, qualify every selected current source.
project_paths={m:r['source'][len(LR)+1:]for m,r in dag.items()if r['root']==LR};pg=batch_git(SOURCE,project_paths.values(),R)
for m,p in project_paths.items():assert pg[p][0]==dag[m]['source_sha256']==frozen[dag[m]['source']];assert (R/p).read_bytes()==gitbytes(SOURCE,p)
for m,row in spec['dependencies'].items():assert pg[row['path']]==(row['sha256'],row['git_blob']),m
native=readj(T/'independent-project-source-headers.json');assert native['source_commit']==SOURCE and len(native['modules'])==3578
for m,row in native['modules'].items():assert exact['modules'][m]=={'imports':row['imports'],'source_sha256':row['source_sha256']},m
old_headers=oldj('exact-import-closure.json');assert set(exact['modules'])==set(dag)
for m,row in old_headers['modules'].items():assert exact['modules'][m]==row,m
for m,row in dag.items():assert [d[0]for d in exact['modules'][m]['imports']if d[0]in dag]==[d for d in row['imports']if d in dag],m
lock=json.loads(gitbytes(SOURCE,'lake-manifest.json'));locks={p['name']:p for p in lock['packages']};package_ids=jf('qualification/package-identities.json');assert set(locks)==set(package_ids)and len(locks)==10
external_groups=collections.defaultdict(dict)
for m,row in dag.items():
 if row['root']==LR:continue
 name=pathlib.PurePosixPath(row['root']).name;assert row['root']==LR+'/.lake/packages/'+name and name in locks;assert package_ids[name]=={'revision':locks[name]['rev'],'url':locks[name]['url']};relative=row['source'][len(row['root'])+1:];external_groups[name][relative]=m
external_git_count=0
for name,rows in external_groups.items():
 package=R/'.lake/packages'/name;assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=package,text=True).strip()==locks[name]['rev'];items=batch_git(locks[name]['rev'],rows,package)
 for p,m in rows.items():assert items[p][0]==dag[m]['source_sha256']==frozen[dag[m]['source']],m;external_git_count+=1
assert external_git_count==8295
# Canonical current compiled basis reconstructed from the physically rehashed original raw and22overlays.
rebuilt=set(oldj('dependency-replay.json')['rebuilt']);assert len(rebuilt)==22 and set(spec['source_replay']['mandatory'])<=rebuilt<=set(spec['source_replay']['allowed_frontier']);assert sorted(rebuilt)==admission['old_dependency_overlay_modules']
expected_compiled={};external_inv=oldj('ci-bootstrap/external-artifacts.json');assert set(external_inv)==set(dag)-deps-OWN
for m in deps:
 for part in PARTS:
  rel='unit-vector-flows-lean/.lake/build/lib/lean/'+m.replace('.','/')+part
  h=oldinv['files']['dependency-outputs/'+m.replace('.','/')+part]['sha256']if m in rebuilt else ri['files'][rel]['sha256'];expected_compiled[BASE+'/'+rel]=h
for m,row in external_inv.items():
 assert row['source_sha256']==dag[m]['source_sha256']
 for part in PARTS:
  r=row['artifacts'][part];assert r['path']==dag[m]['root']+'/.lake/build/lib/lean/'+m.replace('.','/')+part;expected_compiled[r['path']]=r['sha256']
assert len(expected_compiled)==71190 and all(frozen[p]==h for p,h in expected_compiled.items())
assert set(admission['project_namespace_files'])=={p for p in expected_compiled if p.startswith(LR+'/.lake/build/lib/lean/')}
assert len(admission['project_namespace_files'])==21420
extgate=jf('qualification/external-cache.json');assert extgate['all_six_original_parts_match']is True and extgate['proof_source_build_fallback']is False and extgate['modules']==8295 and extgate['original_inventory_sha256']==sha(oldb('ci-bootstrap/external-artifacts.json'))
rawgate=jf('qualification/raw-stream.json');assert rawgate['all_members_rehashed']is True and rawgate['no_owned_outputs_restored']is True and rawgate['files']==33157 and rawgate['bytes']==3802860333 and rawgate['original_inventory_sha256']==sha(rib)
# Independent schema-defined recursive certificate implementation: hash first, source count by a separate graph walk.
configs={LR+'/'+p:h for p,h in spec['configuration_files'].items()}
@functools.lru_cache(None)
def cert_hash(m):
 if m not in dag:payload={'builtin':m,'compiler':COMP}
 else:
  r=dag[m];payload={'module':m,'source':r['source'],'source_sha256':r['source_sha256'],'configuration':configs,'packageConfiguration':r['packageConfiguration'],'packageOptions':r['packageOptions'],'compiler':COMP,'imports':[[d,cert_hash(d)]for d in r['imports']]}
 return sha(json.dumps(payload,sort_keys=True,separators=(',',':')).encode())
def certificate(m):
 seen=set();todo=[m]
 while todo:
  n=todo.pop()
  if n in seen or n not in dag:continue
  seen.add(n);todo.extend(dag[n]['imports'])
 return {'schema':'recursive-source-dag-sha256-v1','module':m,'sha256':cert_hash(m),'source_modules':len(seen)}
# Pure old validators are source-pinned, not the new helper and not lost reviewer bodies.
tmp=pathlib.Path(tempfile.mkdtemp(prefix='base-independent-recipe-'))
for name in oldj('controls/control-files.json')['files']:(tmp/name).write_bytes(oldb('controls/'+name))
def load(name,p):s=importlib.util.spec_from_file_location(name,p);x=importlib.util.module_from_spec(s);s.loader.exec_module(x);return x
legacy=load('base_independent_original_receipts',tmp/'original_receipts.py');recipes=load('base_independent_historical_recipes',tmp/'historical_recipes.py');scope=oldj('controls/original-producer-scope.json');legacy.REPO=pathlib.Path(LR);legacy.LEAN=pathlib.Path(TC)/'bin/lean';legacy.RECEIPTS=pathlib.Path(BASE)/'build/receipts';legacy.COMPILER_SHA=COMP;legacy.OWNED_STRICT_MODULES=set(scope['targets']);legacy.FROZEN_FRONTIER_RESOURCE_MODULES=set(scope['resource_adjustments']);legacy.FROZEN_FRESH_RESOURCE_MODULES=set(scope['fresh_resource_adjustments']);legacy.MEMORY_RETRY_SCHEMA='gexahedron.lean-memory-retry/v1';legacy.MEMORY_RETRY_MIB=10000;legacy.MEMORY_RETRY_AVAILABLE_MIB=12048;legacy.MAX_RETRY_RECEIPT_BYTES=4*1024*1024;legacy.MAX_RETRY_LOG_BYTES=4096;legacy.MEMORY_FAILURE_LOG=(b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter' (potential solution: increase memory consumption threshold)")
# Classifier reads a physical verified five-receipt set while pure fallback retry validation keeps original historical paths.
table=oldj('controls/historical-recipes.json');physical_receipts=tmp/'receipts';physical_receipts.mkdir()
for m in table['entries']:(physical_receipts/(m+'.json')).write_bytes(oldb('original-receipts/'+m+'.json'))
proxy=types.SimpleNamespace(REPO=legacy.REPO,RECEIPTS=physical_receipts,COMPILER_SHA=COMP,compiler_command=legacy.compiler_command,package_options=legacy.package_options,package_configuration=legacy.package_configuration,receipt_memory_mib=legacy.receipt_memory_mib)
authority=recipes.HistoricalRecipeAuthority(proxy,tmp/'historical-recipes.json',expected_sha256='9ff83f0625da9cd267da01e9cddc64e2b09363905556d993fd1bd831914dcecb',expected_current_proof='de5089ee81553babc17553653851f0e280eb4d7b')
module_checks=0;affected=set(spec['source_replay']['affected']);assert len(affected)==81;histories={};runtime_old_inputs={}
for rr in oldj('run-strict-results.json')['records']:
 for p,h in rr['imports_sha256'].items():assert p not in runtime_old_inputs or runtime_old_inputs[p]==h;runtime_old_inputs[p]=h
for m in sorted(deps):
 r=dag[m];path='dependency-receipts/'if m in rebuilt else'original-receipts/';qbytes=oldb(path+m+'.json');q=json.loads(qbytes);logpath=('dependency-logs/'if m in rebuilt else'original-logs/')+m+'.log';log=oldb(logpath)
 if m not in rebuilt:assert sha(qbytes)==ri['files']['build/receipts/'+m+'.json']['sha256']
 inputs={r['source']:r['source_sha256'],**configs}
 for d in r['imports']:
  if d not in dag:continue
  dr=dag[d];inputs[dr['source']]=dr['source_sha256']
  for part in PARTS:inputs[dr['root']+'/.lake/build/lib/lean/'+d.replace('.','/')+part]=expected_compiled[dr['root']+'/.lake/build/lib/lean/'+d.replace('.','/')+part]
 outputs={LR+'/.lake/build/lib/lean/'+m.replace('.','/')+p:expected_compiled[LR+'/.lake/build/lib/lean/'+m.replace('.','/')+p]for p in PARTS}
 assert type(q['exit_code'])is int and q['exit_code']==0 and q['stable']is True and q['all_six_artifacts']is True and q.get('verificationKind')is None and q['module']==m and q['source_and_imports_before']==q['source_and_imports_after']==inputs and q['artifacts']==outputs and q['log_sha256']==sha(log)and q['compilerDistribution']=={'release':'v4.36.0','lean_binary_sha256':COMP},m
 node={'root':pathlib.Path(r['root']),'source':pathlib.Path(r['source']),'output':pathlib.Path(LR+'/.lake/build/lib/lean/'+m.replace('.','/')+'.olean')};memory=10000 if m in rebuilt else authority.receipt_memory_mib(m,node,q)
 assert q['command']==legacy.compiler_command(m,node,q['warningAsError'],memory)and type(q['warningAsError'])is bool and q['packageOptions']==r['packageOptions']==legacy.package_options(m,node)and q['packageConfiguration']==r['packageConfiguration']=={}and q['cwd']==LR,m
 if m in affected:
  c=certificate(m);sr=q['sourceReplay'];assert sr['kind']=='fresh-compiler'and type(sr['strictInvocation'])is bool and sr['before']==sr['after']==c and q['warningAsError']==sr['strictInvocation'];assert admission['modules'][m]['certificate']==c
 if 'memoryRetry'in q:
  first,rb,lb=legacy.retry_embedded_failure(m,node,q['memoryRetry'])
  for kind,body in [('receipt',rb),('log',lb)]:
   hp=q['memoryRetry']['history'][kind]['path'];assert hp.startswith(BASE+'/build/receipts/history/');rel=hp[len(BASE)+1:];assert sha(body)==ri['files'][rel]['sha256']==frozen[hp];histories[hp]=sha(body)
 rep=admission['modules'][m];assert rep['valid']is True and rep['receipt_sha256']==sha(qbytes)and rep['log_sha256']==sha(log)and rep['source_sha256']==r['source_sha256']and rep['memory_mib']==memory and rep['origin']==('authenticated-22-overlay'if m in rebuilt else'authenticated-original')
 stateprefix=next(iter(controls['files'].values()))['path'].split('/tools/lean/')[0]if False else controls['repository_root']+'/.base-breaking-recovery-ci'
 assert frozen[stateprefix+'/downloads/old-proof/'+path+m+'.json']==sha(qbytes)and frozen[stateprefix+'/downloads/old-proof/'+logpath]==sha(log)
 module_checks+=1
assert module_checks==3570 and len(authority.observations)==5
actual_recipes=jf('qualification/historical-recipes.json');assert actual_recipes['table_sha256']==authority.table_sha256 and {r['module']for r in actual_recipes['classifications']}==set(table['entries'])
# Private fresh namespace and every actual original compiler/input/output receipt.
assert inherited['inputs_stable']is True and set(inherited['owned_roots'])==OWN and len(inherited['borrowed'])==21420
runpath=jf('consumer/latest.json')['run'];assert runpath.startswith(controls['repository_root']+'/.base-breaking-recovery-ci/runs/')and runpath.count('/runs/')==1
strictroot=runpath+'/strict';namespace_sources={}
for p,row in inherited['borrowed'].items():assert p.startswith(strictroot+'/JainFirst/')and row['source']in expected_compiled and row['source'].startswith(LR+'/.lake/build/lib/lean/')and row['sha256']==expected_compiled[row['source']];namespace_sources[row['source']]=row['sha256']
assert set(namespace_sources)==set(admission['project_namespace_files'])
records_by={r['module']:r for r in records};assert len(records_by)==len(records)==8 and set(records_by)==OWN
produced={};order={r['module']:i for i,r in enumerate(records)}
for r in records:
 m=r['module'];p=m.replace('.','/')+'.lean';stem='strict/'+m.replace('.','/');assert r['status']=='passed'and type(r['exit_code'])is int and r['exit_code']==0 and r['inputs_stable']is True and r['compiler_sha256']==COMP and r['source_sha256']==manifest['source_sha256'][p]
 expected_command=[TC+'/bin/lean','-DwarningAsError=true','-j1','-M10000','-o',runpath+'/'+stem+'.olean','-i',runpath+'/'+stem+'.ilean',LR+'/'+p];assert r['compiler_command']==r['command']==expected_command
 assert set(r['outputs_sha256'])=={stem+x for x in PARTS};assert sha((X/'run/logs'/(m+'.log')).read_bytes())==r['log_sha256']
 assert all(order[d]<order[m]for d in dag[m]['imports']if d in OWN)
 for rel,h in r['outputs_sha256'].items():assert sha((X/'run'/rel).read_bytes())==h;produced[runpath+'/'+rel]=(m,h)
assert len(produced)==48
roles_count=collections.Counter();unique_roles={};owned_links=0
for r in records:
 for p,h in r['imports_sha256'].items():
  if p in produced:
   m,expected=produced[p];assert expected==h and order[m]<order[r['module']];role='fresh-owned';owned_links+=1
  elif p in inherited['borrowed']:
   row=inherited['borrowed'][p];assert row['sha256']==h==expected_compiled[row['source']];role='qualified-borrowed-project'
  elif p in expected_compiled:assert expected_compiled[p]==h==frozen[p];role='qualified-official-external'
  else:
   assert runtime_old_inputs.get(p)==h,(p,h);assert p.startswith(TC+'/lib/lean/')or(p.startswith(LR+'/.lake/packages/mathlib/')and p.endswith(('.hash','.trace'))),p;role='pinned-runtime'if p.startswith(TC+'/lib/lean/')else'historical-external-bookkeeping'
  roles_count[role]+=1;assert p not in unique_roles or unique_roles[p]==(role,h);unique_roles[p]=(role,h)
assert sum(roles_count.values())==sum(len(r['imports_sha256'])for r in records)
report={'schema':'independent-base-actual-artifact-admission/v1','decision':'PASS','reviewer':'trine_contract_review','action':ACTION,'source_commit':SOURCE,'source_sha256':manifest['source_sha256'],'producer':{'repository':'gexahedron/unit-vector-flows-lean','repository_id':1477884363,'run_id':48389201775,'run_attempt':1,'job_id':148608002118,'artifact_id':16329980048,'proof_source':SOURCE,'executed_workflow_commit':merge['sha'],'executed_merge_parents':[p['sha']for p in merge['parents']],'provider_zip_sha256':art['digest'].split(':',1)[1]},'counts':{'original_qualified_zip_members_verified':8601,'raw_members_verified_including_inventory':33158,'project_dependencies_requalified':module_checks,'project_sources_verified_at_actual_run_git_commit':len(project_paths),'external_sources_verified_at_locked_git_commits':external_git_count,'all_current_source_dag_nodes':len(dag),'independently_parsed_project_headers':3578,'old_overlay_modules':len(rebuilt),'current_recursive_certificates':len(affected),'historical_resource_recipes':len(authority.observations),'project_borrowed_companions':len(inherited['borrowed']),'qualified_project_and_external_companions':len(expected_compiled),'memory_retry_history_files_reconciled':len(histories),'fresh_roots':8,'actual_owned_output_parts':len(produced),'recorded_direct_input_entries':sum(roles_count.values()),'unique_recorded_direct_input_artifacts':len(unique_roles),'fresh_owned_input_producer_links':owned_links,'direct_input_roles':dict(roles_count),'frozen_runtime_input_records':len(frozen),'manifest_payload_files':99,'uncompressed_manifest_payload_bytes':72314764},'checks':{'all_eight_source_blobs_and_configuration_equal_exact_run_commit':True,'executed_workflow_actual_merge_blob_bound_separately_from_source_head':True,'current_six_control_git_blobs_and_frozen_hashes_equal':True,'all_project_and_external_source_git_blobs_match':True,'all_project_import_flags_match_independent_lean436_header_parse':True,'original_qualified_receipts_rechecked_without_translation':True,'all_3570_current_source_import_output_log_compiler_recipes_match':True,'all_81_recursive_certificates_independently_recomputed':True,'five_exact_historical_resource_recipes_preserved':True,'all_22_overlay_sources_receipts_logs_and_six_companions_match':True,'full_private_borrowed_namespace_excludes_all_owned_outputs':True,'eight_exact_fresh_warning_as_error_commands_source_and_output_records_match':True,'all_48_owned_companions_and_original_logs_verified':True,'every_recorded_direct_import_hash_classified_and_bound':True,'lake_incremental_claim':False,'old_lost_independent_reviewers_claimed_recovered':False},'limits':['This accepts the exact actual owned-root compiler/artifact packet on its independently requalified inherited basis. It is not a fresh 3,570-dependency or whole-project replay.','The complete original raw project transport and old overlay outputs were independently physically rehashed. External official-cache/runtime binaries are not transported in the current small packet: their frozen physical six-part hashes and source/currentness gates are bound to authenticated old official inventories and the executed reviewed controller; direct runtime/bookkeeping import hashes additionally match the original authenticated strict receipts.','The independent original-contract and exhaustive current actual-origin axiom/transcript reviews are separate reports and remain required for mathematical/blueprint acceptance.','No blueprint status, merge or publication is performed by this verifier.']}
(T/'independent-actual-artifact-verification.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps(report['counts'],indent=2));print('PASS independent actual artifact/source/namespace/receipt verification.')
