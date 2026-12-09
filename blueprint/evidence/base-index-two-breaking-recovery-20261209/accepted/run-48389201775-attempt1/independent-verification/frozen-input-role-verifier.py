import base64,collections,hashlib,json,math,pathlib,subprocess,zipfile
R=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean');S=R/'blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1';X=S/'extracted';T=pathlib.Path('/tmp/jain-base-actual-48389201775-independent');O=pathlib.Path('/tmp/jain-base-breaking-47977004173-independent');LR='/workspace/scratch/33b22a72589c/unit-vector-flows-lean';BASE='/workspace/scratch/33b22a72589c';SOURCE='302100deefd4ac931e732174e2081ee67ed6f142';PARTS=('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig')
sha=lambda b:hashlib.sha256(b).hexdigest();j=lambda n:json.loads((X/n).read_text());z=zipfile.ZipFile(O/'provider.zip');inv=json.loads(z.read('inventory.json'));raw=zipfile.ZipFile(O/'raw-export-provider.zip');ri=json.loads(raw.read('inventory.json'))
def ob(n):b=z.read(n);assert inv['files'][n]=={'bytes':len(b),'sha256':sha(b)};return b
def oj(n):return json.loads(ob(n))
core=json.loads((T/'independent-actual-artifact-verification.json').read_text());assert core['decision']=='PASS'
f=j('qualification/frozen-inputs.json');dag=j('qualification/current-source-dag.json');controls=j('qualification/current-controls.json');spec=oj('controls/expected-sources.json');rebuilt=set(oj('dependency-replay.json')['rebuilt']);deps=set(spec['dependencies']);known={};role={}
def add(p,h,r):
 assert p not in known or known[p]==h,(p,r,role.get(p));known[p]=h;role[p]=r;assert f[p]==h,p
for m,row in dag.items():add(row['source'],row['source_sha256'],'source')
for p,h in spec['configuration_files'].items():add(LR+'/'+p,h,'root-configuration')
lock={p['name']:p for p in json.loads(subprocess.check_output(['git','show',SOURCE+':lake-manifest.json'],cwd=R))['packages']};pc={}
for row in dag.values():
 for p,h in row['packageConfiguration'].items():assert p not in pc or pc[p]==h;pc[p]=h
for p,h in pc.items():
 add(p,h,'package-configuration');prefix=LR+'/.lake/packages/';assert p.startswith(prefix);name,path=p[len(prefix):].split('/',1);blob=subprocess.check_output(['git','show',lock[name]['rev']+':'+path],cwd=R/'.lake/packages'/name);assert sha(blob)==h
for m in deps:
 for part in PARTS:
  rel='unit-vector-flows-lean/.lake/build/lib/lean/'+m.replace('.','/')+part;h=inv['files']['dependency-outputs/'+m.replace('.','/')+part]['sha256']if m in rebuilt else ri['files'][rel]['sha256'];add(BASE+'/'+rel,h,'project-compiled')
for m,row in oj('ci-bootstrap/external-artifacts.json').items():
 for item in row['artifacts'].values():add(item['path'],item['sha256'],'official-external-compiled')
oldprefix=controls['repository_root']+'/.base-breaking-recovery-ci/downloads/old-proof/'
oldproducer=oj('producer.json')['producer'];retry_files=set();sr_count=0;freshci=0
for m in sorted(deps):
 qpath=('dependency-receipts/'if m in rebuilt else'original-receipts/')+m+'.json';lpath=('dependency-logs/'if m in rebuilt else'original-logs/')+m+'.log';qb=ob(qpath);q=json.loads(qb);add(oldprefix+qpath,sha(qb),'historical-receipt');add(oldprefix+lpath,sha(ob(lpath)),'historical-log')
 if m in rebuilt:
  ci=q['ciExecution'];assert ci['GITHUB_REPOSITORY']=='gexahedron/unit-vector-flows-lean'and ci['GITHUB_RUN_ID']=='47977004173'and ci['GITHUB_RUN_ATTEMPT']=='1'and ci['GITHUB_SHA']==oldproducer['GITHUB_SHA']and ci['GITHUB_WORKFLOW_SHA']==oldproducer['GITHUB_WORKFLOW_SHA'];freshci+=1
 if m in spec['source_replay']['affected']:
  sr=q['sourceReplay'];assert all(type(sr[k])in(int,float)and math.isfinite(sr[k])and sr[k]>0 for k in ['started_unix_time','finished_unix_time'])and sr['started_unix_time']<=sr['finished_unix_time'];sr_count+=1
 if 'memoryRetry'in q:
  env=q['memoryRetry']
  for kind,bodykey in [('receipt','failed_receipt_b64'),('log','failed_log_b64')]:
   p=env['history'][kind]['path'];body=base64.b64decode(env[bodykey],validate=True);h=sha(body);assert p.startswith(BASE+'/build/receipts/history/')and h==env['history'][kind]['sha256']==ri['files'][p[len(BASE)+1:]]['sha256'];add(p,h,'validated-memory-retry-history');retry_files.add(p)
for n in list(oj('controls/control-files.json')['files'])+['control-files.json']:add(oldprefix+'controls/'+n,sha(ob('controls/'+n)),'original-control')
for n in ['source-dag-final.json','raw-namespace-final.json','dependency-replay.json','ci-bootstrap/external-artifacts.json']:add(oldprefix+n,sha(ob(n)),'original-qualification-metadata')
for n,row in controls['files'].items():add(row['path'],row['sha256'],'current-git-bound-control')
parser=X/'consumer/ImportHeaders.lean';assert parser.read_bytes()==ob('controls/ImportHeaders.lean.txt');add(controls['repository_root']+'/.base-breaking-recovery-ci/ImportHeaders.lean',sha(parser.read_bytes()),'pinned-import-parser')
remaining=set(f)-set(known);expected={oldprefix+'controls/__pycache__/'+n+'.cpython-312.pyc'for n in ['checkpoint_transport','historical_recipes','original_receipts']};assert remaining==expected
# These three .pyc entries were freshly generated during prepare from the pinned source controls:
# the original authenticated ZIP has no __pycache__ members, and check() does not import these controls.
# Their hashes are captured/stability-checked by the runner but bytes are deliberately not transported.
assert not any(n.startswith('controls/__pycache__/')for n in inv['files'])
for p in remaining:assert isinstance(f[p],str)and len(f[p])==64 and all(c in'0123456789abcdef'for c in f[p]);role[p]='fresh-generated-prepare-bytecode-stability-only'
assert set(role)==set(f)and len(known)==90893 and len(f)==90896 and freshci==22 and sr_count==81
report={'schema':'independent-base-frozen-input-role-reconciliation/v1','decision':'PASS','reviewer':'trine_contract_review','run_id':48389201775,'source_commit':SOURCE,'total_frozen_input_records':len(f),'exact_reference_hash_records_independently_reconciled':len(known),'per_role_counts':dict(collections.Counter(role.values())),'package_configurations_matched_locked_git_blobs':len(pc),'overlay_invocation_identities_checked':freshci,'source_replay_timestamp_records_checked':sr_count,'memory_retry_history_files_checked':len(retry_files),'untransported_generated_bytecode':{p:f[p]for p in sorted(remaining)},'generated_bytecode_qualification':'Exactly three Python3.12 prepare-time bytecode cache entries from the pinned original control source. The authenticated original archive contains no such preexisting files; their recorded hashes were checked stable by the reviewed runner and they are not imported by the fresh check phase. No byte identity, recipe authority or mathematical conclusion is inferred from these untransported ephemeral cache bytes.','mathematical_acceptance':'separate-original-contract-and-exhaustive-axiom-reviews-required'}
(T/'independent-frozen-input-reconciliation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps(report,indent=2))
