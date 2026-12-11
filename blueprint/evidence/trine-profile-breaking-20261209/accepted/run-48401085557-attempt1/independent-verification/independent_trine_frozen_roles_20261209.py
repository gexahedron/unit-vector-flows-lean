import base64,collections,hashlib,json,pathlib,subprocess,zipfile
R=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/trine-profile-breaking-20261209/unit-vector-flows-lean');T=pathlib.Path('/tmp/jain-trine-actual-1446add9-independent');X=T/'extracted';O=pathlib.Path('/tmp/jain-base-breaking-47977004173-independent');B=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean/blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1');BX=B/'extracted';SOURCE='1446add9bc0c4ef7c1ef123d4e1aa8cea727f53d';LR='/workspace/scratch/33b22a72589c/unit-vector-flows-lean';BASE='/workspace/scratch/33b22a72589c';PARTS=('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig');sha=lambda b:hashlib.sha256(b).hexdigest();read=lambda p:json.loads(pathlib.Path(p).read_bytes());j=lambda p:read(X/p)
def shafile(p):
 h=hashlib.sha256()
 with pathlib.Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
core=read(T/'independent-actual-artifact-verification.json');assert core['decision']=='PASS'
z=zipfile.ZipFile(O/'provider.zip');inv=json.loads(z.read('inventory.json'));raw=zipfile.ZipFile(O/'raw-export-provider.zip');ri=json.loads(raw.read('inventory.json'))
def ob(n):b=z.read(n);assert inv['files'][n]=={'bytes':len(b),'sha256':sha(b)};return b
def oj(n):return json.loads(ob(n))
# Immutable originals remain exactly the authenticated archives, reused without another extraction.
assert shafile(O/'provider.zip')=='00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d'
assert shafile(O/'raw-export-provider.zip')=='47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544'
assert shafile(B/'provider.zip')=='bd649b0c9bf80bba3f5543bc45b0b0aa0071f7bcbcd8c31419f454cd4d9cba6e'and shafile(B/'evidence.tar.gz')=='4d3018627f94b9a99ae63f4e0bcb834ab10f0e0c780cbfbdec2b1d787e7b1dd2'
bm=read(B/'manifest.json');assert sha((B/'manifest.json').read_bytes())=='97b8144c740c4b113ba16894b0c4ae54bc7d5f2c1632f79936535d807868de61'and len(bm['files'])==99
for p,row in bm['files'].items():b=(BX/p).read_bytes();assert len(b)==row['bytes']and sha(b)==row['sha256']
f=j('qualification/frozen-inputs.json');dag=j('qualification/current-source-dag.json');controls=j('qualification/current-controls.json');logical=j('qualification/logical-controls.json');deps=set(j('qualification/admission.json')['modules']);prefix=controls['repository_root']+'/.trine-profile-breaking-replay-ci';oldprefix=prefix+'/downloads/old-proof/';known={};role={}
def add(p,h,r):
 assert p not in known or known[p]==h,(p,r,role.get(p));assert f[p]==h,p;known[p]=h;role.setdefault(p,r)
for row in dag.values():add(row['source'],row['source_sha256'],'source')
for p,h in oj('controls/expected-sources.json')['configuration_files'].items():add(LR+'/'+p,h,'root-configuration')
pc={}
for row in dag.values():
 for p,h in row['packageConfiguration'].items():assert p not in pc or pc[p]==h;pc[p]=h
for p,h in pc.items():add(p,h,'locked-package-configuration')
for m in deps:
 for part in PARTS:
  rel='unit-vector-flows-lean/.lake/build/lib/lean/'+m.replace('.','/')+part;add(BASE+'/'+rel,ri['files'][rel]['sha256'],'raw-project-compiled')
ext=oj('ci-bootstrap/external-artifacts.json')
for m,row in dag.items():
 if row['root']==LR:continue
 for item in ext[m]['artifacts'].values():add(item['path'],item['sha256'],'official-external-compiled')
retry=set()
for m in deps:
 qb=ob('original-receipts/'+m+'.json');q=json.loads(qb);add(oldprefix+'original-receipts/'+m+'.json',sha(qb),'historical-original-receipt');add(oldprefix+'original-logs/'+m+'.log',sha(ob('original-logs/'+m+'.log')),'historical-original-log')
 if 'memoryRetry'in q:
  for kind,key in [('receipt','failed_receipt_b64'),('log','failed_log_b64')]:
   p=q['memoryRetry']['history'][kind]['path'];b=base64.b64decode(q['memoryRetry'][key],validate=True);h=sha(b);assert h==q['memoryRetry']['history'][kind]['sha256']==ri['files'][p[len(BASE)+1:]]['sha256'];add(p,h,'validated-memory-retry-history');retry.add(p)
for n in list(oj('controls/control-files.json')['files'])+['control-files.json']:add(oldprefix+'controls/'+n,sha(ob('controls/'+n)),'original-control')
for n in ['source-dag-final.json','raw-namespace-final.json','dependency-replay.json','ci-bootstrap/external-artifacts.json']:add(oldprefix+n,sha(ob(n)),'original-qualification-metadata')
for c in [controls,logical]:
 for p,row in c['files'].items():add(row['path'],row['sha256'],'current-git-bound-control')
parser=X/'consumer/ImportHeaders.lean';assert parser.read_bytes()==ob('controls/ImportHeaders.lean.txt');add(prefix+'/ImportHeaders.lean',sha(parser.read_bytes()),'actual-pinned-import-parser')
for n in ['manifest.json','qualification/admission.json','qualification/current-source-dag.json']:add(prefix+'/downloads/base-executed/'+n,sha((BX/n).read_bytes()),'verified-base-packet-metadata')
# Every snapshotted own qualification file is transported in the exact new archive.
for p in (X/'qualification').rglob('*'):
 if not p.is_file():continue
 absolute=prefix+'/'+p.relative_to(X).as_posix()
 if absolute in f:add(absolute,sha(p.read_bytes()),'current-qualification-metadata')
remaining=set(f)-set(known);expected={oldprefix+'controls/__pycache__/'+n+'.cpython-312.pyc'for n in ['checkpoint_transport','historical_recipes','original_receipts']};assert remaining==expected
assert not any(n.startswith('controls/__pycache__/')for n in inv['files'])
for p in remaining:assert isinstance(f[p],str)and len(f[p])==64 and all(c in'0123456789abcdef'for c in f[p]);role[p]='fresh-prepare-bytecode-stability-only'
assert len(f)==88646 and len(known)==88643 and len(role)==len(f)
# Actual reviewed reusable algorithm and its Git API source role remain immutable.
support=(X/'qualification/support/base-admission.py').read_bytes();assert sha(support)=='11a0353a8c20769e38c57126e9dce67948464885613e9af2f25f975043c94d28'
api=j('qualification/support/git-source-response.json');assert api['path']=='tools/lean/base_breaking_recovery_20261209.py'and api['encoding']=='base64'and base64.b64decode(api['content'].replace('\n',''),validate=True)==support and api['sha']==hashlib.sha1(b'blob '+str(len(support)).encode()+b'\0'+support).hexdigest()=='c5d5821c68e16862d20322f2a0df6f47c4642063'
assert subprocess.check_output(['git','show','302100deefd4ac931e732174e2081ee67ed6f142:tools/lean/base_breaking_recovery_20261209.py'],cwd=R)==support
binding=j('qualification/base-executed-binding.json');assert binding['run']==48389201775 and binding['attempt']==1 and binding['artifact']==16329980048 and binding['source_commit']=='302100deefd4ac931e732174e2081ee67ed6f142'and binding['executed_workflow_commit']=='3ba41da38d9ba3479885c9b3f994891c4361ba78'and binding['manifest_sha256']==sha((B/'manifest.json').read_bytes())and binding['admission_sha256']==sha((BX/'qualification/admission.json').read_bytes())and binding['source_dag_sha256']==sha((BX/'qualification/current-source-dag.json').read_bytes())and binding['base_proof_owners_are_not_dependencies']is True
pins=[('base-executed',48389201775,16329980048,'302100deefd4ac931e732174e2081ee67ed6f142',11863226,'bd649b0c9bf80bba3f5543bc45b0b0aa0071f7bcbcd8c31419f454cd4d9cba6e','.github/workflows/base-breaking-recovery-20261209.yml','base-index-two-breaking-recovery-20261209-48389201775-1'),('old-qualified',47977004173,16132823973,'fbbf32c1d43697557d080f4bb86dd741a955aad2',106344704,'00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d','.github/workflows/jain-f409-base-qualified.yml','jain-f409-base-qualified-evidence-47977004173-1'),('raw-export',47872824380,16088095840,'740d065b5ac7ff05c9ae60d60820421196e7a9a1',1266494339,'47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544','.github/workflows/base-conservation-validation.yml','base-conservation-project-checkpoint-47872824380-1')]
for label,runid,aid,head,size,digest,workflow,name in pins:
 run=j('qualification/provider/'+label+'-run.json');artifact=j('qualification/provider/'+label+'-artifact.json');assert run['id']==runid and run['run_attempt']==1 and run['head_sha']==head and run['path']==workflow and run['status']=='completed'and run['conclusion']=='success'and run['repository']['full_name']==run['head_repository']['full_name']=='gexahedron/unit-vector-flows-lean'and run['repository']['id']==run['head_repository']['id']==1477884363
 assert artifact['id']==aid and artifact['name']==name and artifact['size_in_bytes']==size and artifact['digest']=='sha256:'+digest and artifact['expired']is False and artifact['workflow_run']['id']==runid and artifact['workflow_run']['head_sha']==head and artifact['workflow_run']['repository_id']==artifact['workflow_run']['head_repository_id']==1477884363
# Seven new wildcard metadata rows are separately retained byte-for-byte, with matched official six-part companions.
book=read(T/'independent-bookkeeping-byte-samples.json');assert book['decision']=='PASS_ADDITIONAL_BOOKKEEPING_BYTES_ONLY'and len(book['samples'])==7
for p,row in book['samples'].items():b=base64.b64decode(row['base64'],validate=True);assert len(b)==row['bytes']and sha(b)==row['sha256']
report={'schema':'independent-trine-frozen-input-role-reconciliation-20261209/v1','decision':'PASS','reviewer':'trine_contract_review','action':'ordinary-low-dimensional-compactification--trine-index-two-breaking','source_commit':SOURCE,'run_id':48401085557,'frozen_runtime_input_records':len(f),'exact_reference_hash_records_independently_reconciled':len(known),'per_role_counts':dict(collections.Counter(role.values())),'package_configurations_matched_locked_git_blobs':len(pc),'memory_retry_history_files_reconciled':len(retry),'historical_provider_api_sets_reauthenticated_in_producer_and_independently_reconciled':len(pins),'original_raw_and_qualified_archive_current_bytes_rehashed_without_download_or_reextraction':True,'executed_base_packet99_files_independently_rehashed_again':True,'immutable_support_source_git_api_base_archive_and_current_qualification_bytes_equal':True,'both_current_control_git_bindings_and_all_frozen_qualification_metadata_exact':True,'additional_direct_cache_bookkeeping_byte_samples':7,'untransported_generated_bytecode':{p:f[p]for p in sorted(remaining)},'qualification_of_three_generated_entries':'Exactly three Python3.12 prepare-time bytecode cache entries generated from byte-pinned original controls. No such cache entries exist in the authenticated original provider archive; the actual check phase does not import these original controls. They are stability-only runtime records, not independent source/recipe authority or proof evidence. No untransported-byte identity is claimed.','lake_incremental_claim':False,'mathematical_acceptance':'separate actual axiom/original-contract reviews and separate initial-law graph prerequisite remain required'}
(T/'independent-frozen-input-reconciliation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps(report,indent=2))
