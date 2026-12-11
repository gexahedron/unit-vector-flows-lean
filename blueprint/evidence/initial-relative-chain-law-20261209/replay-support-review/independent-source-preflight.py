import hashlib,json,re,subprocess
from pathlib import Path
repo=Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean')
base=Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean/blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1/extracted')
old=Path('/tmp/jain-pr101-cache-inspection-20261209');logical=Path('/workspace/scratch/33b22a72589c/unit-vector-flows-lean')
existing='JainFirst.Pairwise.NativeAllStageRetainedConservation';audit='JainFirst.Unconditional.InitialRelativeChainLaw.Audit';owners={existing,audit}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def canonical(d):return hashlib.sha256(json.dumps(d,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def git(*args,cwd=repo):return subprocess.check_output(['git',*args],cwd=cwd)
head=git('rev-parse','HEAD').decode().strip();assert head.startswith('c9582cb6')
manifest=read(base/'manifest.json');assert sha(base/'manifest.json')=='97b8144c740c4b113ba16894b0c4ae54bc7d5f2c1632f79936535d807868de61'
inputs={}
for name in ['current-source-dag.json','admission.json','frozen-inputs.json']:
 p=base/'qualification'/name;h=sha(p);assert h==manifest['files']['qualification/'+name]['sha256'];inputs[str(p)]={'sha256':h,'bytes':p.stat().st_size}
dag=read(base/'qualification/current-source-dag.json');admission=read(base/'qualification/admission.json');frozen=read(base/'qualification/frozen-inputs.json')
assert admission['source_commit']=='302100deefd4ac931e732174e2081ee67ed6f142' and admission['project_dependencies']==3570
for relative in ['controls/expected-sources.json','dependency-replay.json','controls/historical-recipes.json','source-dag-final.json','ci-bootstrap/external-artifacts.json']:
 p=old/relative;matches=[h for n,h in frozen.items()if n.endswith('/downloads/old-proof/'+relative)];assert len(matches)==1 and sha(p)==matches[0],relative;inputs[str(p)]={'sha256':matches[0],'bytes':p.stat().st_size}
scope=read(old/'controls/expected-sources.json');original=read(old/'source-dag-final.json');overlay=set(read(old/'dependency-replay.json')['rebuilt']);recipes=set(read(old/'controls/historical-recipes.json')['entries']);external_baseline=read(old/'ci-bootstrap/external-artifacts.json')
assert len(overlay)==22 and len(recipes)==5 and len(external_baseline)==8295
tracked={}
for record in git('ls-tree','-r','-z','HEAD','--','JainFirst').split(b'\0'):
 if record:
  metadata,name=record.split(b'\t',1);mode,kind,oid=metadata.split();tracked[name.decode()]=oid.decode()
def imports(path):
 text=path.read_text();code=[];i=0;depth=0
 while i<len(text):
  if depth:
   if text.startswith('/-',i):depth+=1;i+=2
   elif text.startswith('-/',i):depth-=1;i+=2
   else:code.append('\n'if text[i]=='\n'else' ');i+=1
  elif text.startswith('/-',i):depth=1;i+=2
  elif text.startswith('--',i):
   j=text.find('\n',i);i=len(text)if j<0 else j
  else:code.append(text[i]);i+=1
 assert depth==0
 rows=[]
 for line in ''.join(code).splitlines():
  m=re.fullmatch(r'\s*(public\s+)?import\s+(all\s+)?([A-Za-z_][A-Za-z_0-9.]*)\s*',line)
  if m:rows.append({'module':m[3],'public':bool(m[1]),'all':bool(m[2])})
 return list(dict.fromkeys(r['module']for r in rows)),rows
owned_headers={};source_hashes={};git_blobs={};missing=[];different=[];untracked=[];edges={};effective={};todo=list(owners);visited=set();builtins=set()
while todo:
 name=todo.pop()
 if name in visited:continue
 visited.add(name)
 if name==audit:
  path=repo/(name.replace('.','/')+'.lean');imps,rows=imports(path);effective[name]=imps;owned_headers[name]=rows
 elif name in dag:effective[name]=dag[name]['imports']
 else:builtins.add(name);continue
 if name.startswith('JainFirst.'):
  path=repo/(name.replace('.','/')+'.lean')
  if not path.is_file():missing.append(name);continue
  raw=path.read_bytes();source_hashes[name]=hashlib.sha256(raw).hexdigest();git_blobs[name]=blob(raw)
  if tracked.get(path.relative_to(repo).as_posix())!=git_blobs[name]:untracked.append(name)
  if name in dag and source_hashes[name]!=dag[name]['source_sha256']:different.append(name)
  if name in owners:
   imps,rows=imports(path);owned_headers[name]=rows;assert imps==effective[name],name
 todo.extend(effective[name])
project={name for name in visited if name.startswith('JainFirst.')};deps=project-owners;external={name for name in visited if name in dag and not name.startswith('JainFirst.')}
for name in project:edges[name]=[x for x in effective[name]if x in project]
assert len(project)==3333 and len(deps)==3331 and len(external)==8292
assert builtins<=set(original['builtins']) and all(original['builtins'][n]=={'builtin':n,'compiler':admission['compiler_sha256']} for n in builtins)
assert not missing and not different and not untracked
assert existing in dag and existing in scope['dependencies'] and existing in admission['modules']
assert existing not in deps and audit not in deps
assert deps<=set(scope['dependencies']) and deps<=set(admission['modules'])
assert all(admission['modules'][name]['valid']is True and admission['modules'][name]['source_sha256']==source_hashes[name]for name in deps)
for name in deps:
 assert source_hashes[name]==scope['dependencies'][name]['sha256'] and git_blobs[name]==scope['dependencies'][name]['git_blob'],name
 assert sorted(set(edges[name]))==scope['dependencies'][name]['project_imports'],name
 assert dag[name]==original['nodes'][name],name
assert not any(name.startswith('JainFirst.Unconditional.NativeBaseIndexTwoBreaking.')for name in deps)
assert not deps&overlay and not deps&recipes and external<set(external_baseline)
affected=deps&set(scope['source_replay']['affected']);assert len(affected)==39 and existing in scope['source_replay']['affected']
new_to_original=(project|external)-set(original['nodes']);assert new_to_original=={audit}
configs={}
for name,expected in scope['configuration_files'].items():
 p=repo/name;raw=p.read_bytes();actual=hashlib.sha256(raw).hexdigest();assert actual==expected;assert git('show',head+':'+name)==raw
 configs[name]={'sha256':actual,'git_blob':blob(raw),'matches_original_and_qualified':True}
# Existing local package sources are read only. Never copy/provision a .lake tree.
packages={};package_trees={};lock=read(repo/'lake-manifest.json')
for row in lock['packages']:
 root=repo/'.lake/packages'/row['name'];current=git('rev-parse','HEAD',cwd=root).decode().strip();assert current==row['rev'];packages[row['name']]={'revision':current,'matches_lock':True}
 tree={}
 for record in git('ls-tree','-r','-z','HEAD',cwd=root).split(b'\0'):
  if record:
   metadata,name=record.split(b'\t',1);tree[name.decode()]=metadata.split()[2].decode()
 package_trees[row['name']]=tree
external_different=[];external_missing=[];external_not_git=[];external_checks={}
for name in sorted(external):
 row=dag[name];assert row==original['nodes'][name] and row['source_sha256']==external_baseline[name]['source_sha256'],name
 relative=Path(row['source']).relative_to(logical);p=repo/relative
 if not p.is_file():external_missing.append(name);continue
 raw=p.read_bytes();h=hashlib.sha256(raw).hexdigest();oid=blob(raw)
 if h!=row['source_sha256']:external_different.append(name)
 package_root=Path(row['root']).relative_to(logical);package=package_root.parts[2];within=Path(row['source']).relative_to(Path(row['root'])).as_posix()
 if package_trees[package].get(within)!=oid:external_not_git.append(name)
 external_checks[name]={'sha256':h,'git_blob':oid}
assert not external_different and not external_missing and not external_not_git
assert git('rev-parse','HEAD').decode().strip()==head
report={'schema':'initial-law-qualified-namespace-preflight-20261209/v1','status':'SOURCE_IDENTITY_PREFLIGHT_ONLY_NOT_NAMESPACE_ADMISSION','reviewer':'/root/trine_artifact_review/audit_expectations',
 'source_commit':head,'worktree':str(repo),'base_run':48389201775,'base_attempt':1,'base_source':'302100deefd4ac931e732174e2081ee67ed6f142','authenticated_input_files':inputs,
 'owners':sorted(owners),'owner_source_sha256':{m:source_hashes[m]for m in owners},'owner_git_blobs':{m:git_blobs[m]for m in owners},'owned_header_source_preflight':owned_headers,
 'existing_owned_implementation':{'module':existing,'already_in_original_DAG':True,'already_in_base_qualified_dependencies':True,'exclude_from_inherited_dependency_scope':True,'exclude_from_compiled_namespace_restoration':True,'exclude_from_old_receipt_reuse':True,'exclude_from_inherited_certificate_reuse':True,'fresh_reelaboration_required':True,'old_certificate_for_reference_only':admission['modules'][existing]['certificate'],
 'excluded_companion_paths':[str(logical/'.lake/build/lib/lean'/Path(*existing.split('.')))+p for p in ('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig')]},
 'project_closure_count':len(project),'inherited_dependency_count':len(deps),'external_subset_count':len(external),'original_external_count':len(external_baseline),'forced_inherited_certificate_count':len(affected),
 'new_to_original_DAG':sorted(new_to_original),'builtin_count':len(builtins),'builtin_names':sorted(builtins),'selected_overlay_modules':sorted(deps&overlay),'available_overlay_modules':sorted(overlay),'selected_historical_recipe_modules':sorted(deps&recipes),'available_historical_recipe_modules':sorted(recipes),
 'configs':configs,'locked_package_sources':packages,'missing_sources':missing,'different_qualified_sources':different,'source_files_not_exact_Git_blobs':untracked,
 'external_missing_sources':external_missing,'external_different_sources':external_different,'external_sources_not_exact_Git_blobs':external_not_git,'external_current_source_git_inventory_sha256':canonical(external_checks),
 'dependency_names':sorted(deps),'external_names':sorted(external),'forced_inherited_certificate_modules':sorted(affected),'source_sha256':source_hashes,'git_blobs':git_blobs,'project_edges':edges,
 'method':'For source-identical existing modules, reuse the authenticated actual-parser imported edges from the accepted base DAG. Only the new Audit header uses bounded pure source parsing; the existing owned implementation header is also independently compared to its recorded edges. Every project and all8292 external source bytes are compared with the qualified DAG and their current Git trees; all10 package commits match the lock. The2 owned modules are excluded from inherited dependency/certificate/compiled-output reuse.',
 'actual_Lean_import_parsing_performed':False,'native_or_Linux_compiler_invoked':False,'network_or_workflow_launched':False,'cache_copies_or_mutations':False,'external_compiled_artifacts_checked':False,'mathematical_or_artifact_acceptance':False}
out=Path('/tmp/initial-law-qualified-namespace-preflight-20261209.json');payload=json.dumps(report,sort_keys=True,separators=(',',':')).encode()+b'\n';assert len(payload)<=4*1024**2;out.write_bytes(payload)
print(json.dumps({'report':str(out),'sha256':sha(out),'bytes':len(payload),'source':head,'owners':2,'inherited':len(deps),'external':len(external),'certificates':len(affected),'new_DAG_nodes':sorted(new_to_original),'overlay':len(deps&overlay),'recipes':len(deps&recipes),'all_source_and_git_checks_pass':True},indent=2))
