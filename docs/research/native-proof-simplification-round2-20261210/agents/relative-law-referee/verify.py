#!/usr/bin/env python3
"""Independent read-only review of PR185 actual artifacts; runs no Lean or artifact code."""
import base64,collections,hashlib,io,json,pathlib,re,subprocess,sys,tarfile,time,traceback,zipfile
HERE=pathlib.Path(__file__).resolve().parent
ROOT=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/reconstruct-open-obligation-reduction-20261210/unit-vector-flows-lean')
AUTHOR=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean')
P=AUTHOR/'blueprint/evidence/initial-relative-chain-law-20261209/acceptance-candidate/run-48417844523-attempt1';X=P/'extracted'
SOURCE='70f879b8eedad0d8814643051272a71b029b7fcc';MAIN='1d8a17ec916043f8c7684540c8d99a6339b47725';WORKFLOW='89e24caa5fef9db4cdf357f210a3a7e25f0e8762'
I='JainFirst.Pairwise.NativeAllStageRetainedConservation';A='JainFirst.Unconditional.InitialRelativeChainLaw.Audit';OWN={I,A}
PARTS=('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig')
H=lambda b:hashlib.sha256(b).hexdigest()
def unique(pairs):
 d={}
 for k,v in pairs:
  assert k not in d,('duplicate JSON key',k)
  d[k]=v
 return d
def J(b):return json.loads(b,object_pairs_hook=unique)
def read(f):return J((X/f).read_bytes())
def filehash(p):
 h=hashlib.sha256()
 with pathlib.Path(p).open('rb') as f:
  for b in iter(lambda:f.read(8*1024*1024),b''):h.update(b)
 return h.hexdigest()
def gitraw(commit,path):return subprocess.check_output(['git','show',commit+':'+path],cwd=AUTHOR)
def outputs(m):return [dag[m]['root']+'/.lake/build/lib/lean/'+m.replace('.','/')+p for p in PARTS]
MAIN=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
report={'schema':'independent-initial-relative-law-20261210/v1','sourceCommit':SOURCE,'mainCompatibilityCommit':MAIN,'executedWorkflowCommit':WORKFLOW,'noCodeExecutedFromArtifact':True,'checks':{}}
def save_progress():
 (HERE/'progress.json').write_text(json.dumps(report,indent=2)+'\n')
def failure(kind,value,tb):
 report['result']='INCOMPLETE';report['failure']={'type':kind.__name__,'message':str(value),'traceback':''.join(traceback.format_exception(kind,value,tb))};save_progress();sys.__excepthook__(kind,value,tb)
sys.excepthook=failure
def check(name,condition,detail=None):
 assert condition,(name,detail)
 report['checks'][name]={'result':'PASS',**({'detail':detail} if detail is not None else {})};save_progress();print('PASS '+name,flush=True)
start=time.monotonic()
# Authenticate the entire current ZIP to the provider's live digest, then every member.
ziphash=filehash(P/'provider.zip');check('current_provider_zip',ziphash=='e2b472e41230f42fdf69b5c03595fe6ea67a31631c6b24ab734d5f292200f477',ziphash)
with zipfile.ZipFile(P/'provider.zip') as z:
 check('zip_exact_members',set(z.namelist())=={'evidence.tar.gz','evidence.sha256','manifest.json'} and len(z.namelist())==3)
 inner=z.read('evidence.tar.gz');manifest_raw=z.read('manifest.json');check('inner_and_manifest_exact_local',inner==(P/'evidence.tar.gz').read_bytes() and manifest_raw==(P/'manifest.json').read_bytes())
 manifest=J(manifest_raw);check('inner_hash',H(inner)==z.read('evidence.sha256').decode().split()[0])
 with tarfile.open(fileobj=io.BytesIO(inner),mode='r:gz') as t:
  members=t.getmembers();names=[m.name for m in members];check('safe_exact_tar_inventory',len(names)==len(set(names)) and set(names)==set(manifest['files'])|{'manifest.json'} and all(m.isfile() and not pathlib.PurePosixPath(m.name).is_absolute() and '..' not in pathlib.PurePosixPath(m.name).parts for m in members))
  for m in members:
   data=t.extractfile(m).read()
   if m.name=='manifest.json':assert data==manifest_raw;continue
   row=manifest['files'][m.name];assert len(data)==row['bytes'] and H(data)==row['sha256'] and data==(X/m.name).read_bytes(),m.name
 check('all_59_manifest_members',len(members)==60,{'payloadMembers':len(members)-1,'uncompressedBytes':sum(m.size for m in members)})
check('manifest_roots_source',manifest['source_commit']==SOURCE and set(manifest['owned_roots'])==OWN and set(manifest['successful_fresh_roots'])==OWN and not manifest['recorded_failures'] and not manifest['remaining_failing_roots'])
# Actual executed workflow and source roles are independent.
wf=read('qualification/executed-workflow-identity.json');api=J((P/'api/executed-workflow-content.json').read_bytes());wbytes=base64.b64decode(api['content'])
check('preserved_commit_specific_executed_workflow_binding',wf['source_commit']==SOURCE and wf['executed_workflow_commit']==wf['event_commit']==WORKFLOW and wf['workflow_git_blob']==api['sha'] and H(wbytes)==wf['workflow_sha256'] and '?ref='+WORKFLOW in api['url'] and hashlib.sha1(b'blob '+str(len(wbytes)).encode()+b'\0'+wbytes).hexdigest()==api['sha'] and wbytes==gitraw(SOURCE,wf['workflow_path']))
producer=read('consumer/producer.json');check('actual_ci_identity',producer['source_commit']==SOURCE and producer['ci']['GITHUB_WORKFLOW_SHA']==WORKFLOW and producer['ci']['GITHUB_SHA']==WORKFLOW and producer['ci']['GITHUB_RUN_ID']=='48417844523' and producer['ci']['GITHUB_RUN_ATTEMPT']=='1')
for f,h in manifest['source_sha256'].items():assert H(gitraw(SOURCE,f))==h==(H((X/'source'/f).read_bytes()))
for f in (X/'source').rglob('*'):
 if f.is_file():assert f.read_bytes()==gitraw(SOURCE,f.relative_to(X/'source').as_posix())
check('all_11_packed_source_controls_exact_git',len([f for f in (X/'source').rglob('*') if f.is_file()])==11)
# Source DAG, exact import inventory, namespace exclusion and compatibility.
dag=read('qualification/current-source-dag.json');ad=read('qualification/admission.json');frozen=read('qualification/frozen-inputs.json');imports=read('qualification/exact-imports.json');logical=dag[I]['root'];compiler=ad['compiler_sha256']
project={m for m,n in dag.items() if n['root']==logical};deps=project-OWN;external=set(dag)-project;dag_names=set(dag)
check('exact_source_scope',len(dag)==11625 and len(project)==3333 and len(deps)==3331 and len(external)==8292 and set(ad['modules'])==deps and set(imports['modules'])==set(dag))
check('frozen_inventory_bound',len(frozen)==88633 and H((X/'qualification/frozen-inputs.json').read_bytes())==ad['source_and_compiled_inputs_sha256'] and H((X/'qualification/exact-imports.json').read_bytes())==ad['exact_import_inventory_sha256'])
check('owned_exclusion',set(ad['owned_roots'])==OWN and set(ad['excluded_owned_compiled_paths'])=={p for m in OWN for p in outputs(m)} and ad['existing_owned_roots']==[I] and ad['new_owned_roots']==[A] and ad['old_existing_owner_receipt_discharges_fresh_owner'] is False)
check('no_overlay_or_exceptional_recipe',not ad['old_dependency_overlay_modules'] and not ad['historical_recipe_modules'])
configs={logical+'/'+f:H(gitraw(SOURCE,f)) for f in ['lean-toolchain','lakefile.toml','lake-manifest.json']}
for p,h in configs.items():assert frozen[p]==h
main_missing=[];main_mismatch=[];source_files=0;external_config=set()
for m,n in dag.items():
 assert n['module']==m and n['source_sha256']==frozen[n['source']] and n['source_sha256']==imports['modules'][m]['source_sha256']
 assert [x[0] for x in imports['modules'][m]['imports'] if x[0] in dag]==[x for x in n['imports'] if x in dag]
 assert all(frozen[p]==h for p,h in n['packageConfiguration'].items())
 rel=n['source'][len(logical)+1:]
 if m in project:
  p=ROOT/rel
  if not p.exists():main_missing.append(m)
  elif filehash(p)!=n['source_sha256']:main_mismatch.append(m)
 else:
  assert filehash(AUTHOR/rel)==n['source_sha256'];source_files+=1
  for p,h in n['packageConfiguration'].items():assert filehash(AUTHOR/p[len(logical)+1:])==h;external_config.add(p)
check('main_project_source_compatibility',main_missing==[A] and not main_mismatch,{'matchedProjectSources':3332,'newAuditOnly':main_missing,'mismatches':main_mismatch})
check('current_external_source_bytes',source_files==8292 and len(external_config)==27,{'sourceFiles':source_files,'packageConfigFiles':len(external_config)})
for f in ['lean-toolchain','lakefile.toml','lake-manifest.json','tools/lean/ci.py','tools/lean/lean_gate.py']:assert (ROOT/f).read_bytes()==gitraw(SOURCE,f)
check('main_configuration_and_pinned_drivers_exact',True)
lock=J(gitraw(SOURCE,'lake-manifest.json'));ids=read('qualification/package-identities.json')
for q in lock['packages']:
 assert ids[q['name']]=={'revision':q['rev'],'url':q['url']}
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=AUTHOR/'.lake/packages'/q['name'],text=True).strip()==q['rev']
check('ten_package_pins',len(lock['packages'])==10)
# Recompute the recursive certificate protocol with independent iterative DAG ordering.
index={m:i for i,m in enumerate(dag)};dependants=collections.defaultdict(list);remaining={};ready=collections.deque();cert={};closure={}
for m,n in dag.items():
 needed=set(n['imports'])&dag_names;remaining[m]=len(needed)
 for d in needed:dependants[d].append(m)
 if not needed:ready.append(m)
while ready:
 m=ready.popleft();n=dag[m];pairs=[];bits=1<<index[m]
 for dep in n['imports']:
  if dep not in cert:
   assert dep not in dag
   cert[dep]=H(json.dumps({'builtin':dep,'compiler':compiler},sort_keys=True,separators=(',',':')).encode());closure[dep]=0
  pairs.append([dep,cert[dep]]);bits|=closure[dep]
 payload={'module':m,'source':n['source'],'source_sha256':n['source_sha256'],'configuration':configs,'packageConfiguration':n['packageConfiguration'],'packageOptions':n['packageOptions'],'compiler':compiler,'imports':pairs}
 cert[m]=H(json.dumps(payload,sort_keys=True,separators=(',',':')).encode());closure[m]=bits
 for consumer in dependants[m]:
  remaining[consumer]-=1
  if not remaining[consumer]:ready.append(consumer)
check('all_source_dag_nodes_acyclic',all(m in cert for m in dag))
affected={m for m,v in ad['modules'].items() if v['certificate']};check('39_recursive_certificates',len(affected)==39 and affected==set(ad['forced_source_certificate_modules']))
for m in affected:assert ad['modules'][m]['certificate']=={'schema':'recursive-source-dag-sha256-v1','module':m,'sha256':cert[m],'source_modules':closure[m].bit_count()}
# Independently verify all original receipt/log rows against authenticated old provider bytes.
oldp=pathlib.Path('/tmp/jain-base-breaking-47977004173-independent/provider.zip');rawp=oldp.with_name('raw-export-provider.zip')
check('historical_provider_zips',filehash(oldp)=='00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d' and filehash(rawp)=='47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544')
retry=0;raw_expected={}
with zipfile.ZipFile(oldp) as old,zipfile.ZipFile(rawp) as raw:
 oldinv=J(old.read('inventory.json'));rinv_raw=raw.read('inventory.json');rinv=J(rinv_raw);check('raw_inventory_hash',H(rinv_raw)=='2d1f1dff00973d665d4596296c91774c8f407378a8e2ee52589469b52a3a7649')
 olddag=J(old.read('source-dag-final.json'));oldfinal=J(old.read('raw-namespace-final.json'));spec=J(old.read('controls/expected-sources.json'));ext=J(old.read('ci-bootstrap/external-artifacts.json'))
 assert len(spec['dependencies'])==3570 and set(dag)-set(olddag['nodes'])=={A} and OWN&set(olddag['nodes'])=={I}
 assert all(dag[m]==olddag['nodes'][m] for m in set(dag)-{A})
 for m in deps:
  n=dag[m];rb=old.read('original-receipts/'+m+'.json');lb=old.read('original-logs/'+m+'.log');q=J(rb);row=ad['modules'][m]
  assert H(rb)==row['receipt_sha256'] and H(lb)==row['log_sha256']==q['log_sha256'] and row['valid'] is True and row['origin']=='authenticated-original'
  assert rinv['files']['build/receipts/'+m+'.json']=={'bytes':len(rb),'sha256':H(rb)}
  assert spec['dependencies'][m]['sha256']==n['source_sha256']==row['source_sha256']
  expected={n['source']:n['source_sha256'],**configs}
  for d in n['imports']:
   if d in dag:expected[dag[d]['source']]=dag[d]['source_sha256'];expected.update({p:frozen[p] for p in outputs(d)})
  parts={p:frozen[p] for p in outputs(m)}
  assert q['source_and_imports_before']==q['source_and_imports_after']==expected and q['artifacts']==parts and oldfinal['modules'][m]['inputs']==expected and oldfinal['modules'][m]['artifacts']==parts
  assert q['module']==m and type(q['exit_code']) is int and q['exit_code']==0 and q['stable'] is True and q['all_six_artifacts'] is True and q.get('verificationKind') is None
  assert q['compilerDistribution']=={'release':'v4.36.0','lean_binary_sha256':compiler} and q['packageConfiguration']==n['packageConfiguration'] and q['packageOptions']==n['packageOptions'] and q['cwd']==logical
  cmd=[q['command'][0],*n['packageOptions'],'-j1','-M'+str(row['memory_mib'])]+(['-DwarningAsError=true'] if q['warningAsError'] else [])+['-o',outputs(m)[0],'-i',outputs(m)[4],n['source']]
  assert q['command']==cmd and q['command'][0].endswith('/lean-4.36.0-linux/bin/lean')
  for path,h in parts.items():
   rel='build/lib/lean/'+m.replace('.','/')+path[len(path.rsplit('/',1)[0]+'/'+m.split('.')[-1]):]
   candidates=[x for x in [rel,'unit-vector-flows-lean/.lake/'+rel] if x in rinv['files']]
   assert len(candidates)==1,(m,path,candidates)
   actual=candidates[0];assert rinv['files'][actual]['sha256']==h;raw_expected[actual]=h
  if m in affected:
   sc=q['sourceReplay'];assert sc['kind']=='fresh-compiler' and sc['before']==sc['after']==row['certificate'] and sc['started_unix_time']<=sc['finished_unix_time'] and q['warningAsError']==(sc['strictInvocation'] or '-DwarningAsError=true' in n['packageOptions'])
  if 'memoryRetry' in q:
   retry+=1;rr=q['memoryRetry'];br=base64.b64decode(rr['failed_receipt_b64']);bl=base64.b64decode(rr['failed_log_b64']);assert H(br)==rr['failed_receipt_sha256'] and H(bl)==rr['failed_log_sha256']==J(br)['log_sha256']
   for kind,data in [('receipt',br),('log',bl)]:
    path=rr['history'][kind]['path'];rel='build/receipts/history/'+path.split('/build/receipts/history/')[1];assert rinv['files'][rel]=={'bytes':len(data),'sha256':H(data)}
 for m in external:
  assert ext[m]['source_sha256']==dag[m]['source_sha256'] and set(ext[m]['artifacts'])==set(PARTS)
  for p,v in ext[m]['artifacts'].items():assert v['path'] in frozen and frozen[v['path']]==v['sha256']
check('all_original_receipts_and_logs',True,{'modules':len(deps),'memoryRetryModules':retry,'forcedCertificates':len(affected),'projectCompanions':len(raw_expected),'externalCompanions':6*len(external)})
# Two fresh root receipts, all twelve actual owned output bytes, exact new audit links.
strict=read('run/strict-results.json')['records'];check('fresh_two_roots',len(strict)==2 and [x['module'] for x in strict]==[I,A])
owned_outputs={};borrowed=read('run/strict-inherited.json');assert borrowed['inputs_stable'] is True and len(borrowed['borrowed'])==3331*6
assert not any('/'+m.replace('.','/')+p in q for m in OWN for p in PARTS for q in borrowed['borrowed'])
for row in strict:
 m=row['module'];assert row['exit_code']==0 and row['status']=='passed' and row['inputs_stable'] is True and row['compiler_sha256']==compiler and row['source_sha256']==dag[m]['source_sha256']
 assert row['command']==row['compiler_command'] and row['command'][1:4]==['-DwarningAsError=true','-j1','-M10000'] and len(row['outputs_sha256'])==6
 assert H((X/'run/logs'/(m+'.log')).read_bytes())==row['log_sha256']
 for q,h in row['outputs_sha256'].items():assert H((X/'run'/q).read_bytes())==h;owned_outputs[q]=h
for path,h in strict[1]['imports_sha256'].items():
 if '/'+I.replace('.','/')+'.' in path:assert owned_outputs['strict/'+I.replace('.','/')+path.split('/'+I.replace('.','/'))[1]]==h
check('audit_consumed_fresh_implementation',sum('/'+I.replace('.','/')+'.' in p for p in strict[1]['imports_sha256'])==6)
check('12_fresh_output_companions',len(owned_outputs)==12)
log=(X/'run/logs'/(A+'.log')).read_text();rows=collections.defaultdict(list)
for kind,data in re.findall(r'INITIAL_RELATIVE_CHAIN_LAW_(PUBLIC|AXIOMS|ORIGIN|TOTAL) (\{[^\n]*\})',log):rows[kind].append(J(data))
assert {k:len(v) for k,v in rows.items()}=={'PUBLIC':7,'AXIOMS':20,'ORIGIN':1,'TOTAL':1}
assert len({r['name'] for r in rows['AXIOMS']})==20 and all(r['module']==I and set(r['axioms'])<={'propext','Classical.choice','Quot.sound'} for r in rows['AXIOMS'])
assert sum(r['private'] for r in rows['AXIOMS'])==0 and rows['TOTAL'][0]['declarations']==20 and rows['TOTAL'][0]['required_public']==7
required={r['name']:r['kind'] for r in rows['PUBLIC']};src=(X/'source'/pathlib.Path(I.replace('.','/')+'.lean')).read_text();heads={I+'.'+m.group(2):'theorem' if m.group(1)=='theorem' else 'definition' for m in re.finditer(r'^(?:@\[[^\n]*\]\s*)?(def|theorem)\s+(\w+)',src,re.M)}
assert required==heads and all(r['exported'] and r['required_public'] and r['kind']==required[r['name']] for r in rows['AXIOMS'] if r['name'] in required)
check('nonvacuous_actual_origin_audit',True,{'origin':I,'declarations':20,'private':0,'requiredHeads':7,'kinds':dict(collections.Counter(required.values())),'axioms':rows['TOTAL'][0]['distinct_axioms']})
summary=read('run/summary.json');check('successful_fresh_summary',summary['status']=='strict-roots-passed-review-required' and summary['exit_code']==0)
report['limits']=['The executed-workflow binding is checked against preserved exact-ref API bytes inside the authenticated run packet and source Git bytes; a new live exact-ref request was interrupted and is not claimed successful.','No Lean execution or independent kernel replay occurred.','Inherited official external binary bytes are authenticated by the original provider archive and actual executed qualification; this review rehashes current external SOURCE/configuration bytes, not a Linux cache on this Mac.','Pretty-printed types and structural hashes are inspection aids, not semantic certificates.']
report['elapsedSeconds']=time.monotonic()-start
report['result']='PASS for independently reviewed actual PR185 source/receipt/audit evidence; mathematical contract and graph application are documented separately.'
(HERE/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'result':report['result'],'checks':len(report['checks']),'elapsedSeconds':report['elapsedSeconds'],'file':str(HERE/'verification.json')},indent=2))
