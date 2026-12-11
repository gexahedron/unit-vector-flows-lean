import hashlib,importlib.util,json,pathlib,re,sys,tempfile,zipfile
sys.dont_write_bytecode=True
R=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean');B=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean/blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1/extracted');LR='/workspace/scratch/33b22a72589c/unit-vector-flows-lean';BASE='/workspace/scratch/33b22a72589c';I='JainFirst.Pairwise.NativeAllStageRetainedConservation';A='JainFirst.Unconditional.InitialRelativeChainLaw.Audit';PARTS=('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig');sha=lambda b:hashlib.sha256(b).hexdigest();checks=[]
def load(name,p):s=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
basebytes=(B/'qualification/current-source-dag.json').read_bytes();assert sha(basebytes)=='9c37b945de3ddae71f0e8c4f18eb65559e468d84d0f881f8128d7bc2b1361485';bd=json.loads(basebytes);assert I in bd and bd[I]['source_sha256']=='f0be22fb3016aa099cc42e1444ec5bcffa9d8cdf3fe8bcba8c4869d8251a2758'
ap=A.replace('.','/')+'.lean';ab=(R/ap).read_bytes();ar={'module':A,'root':LR,'source':LR+'/'+ap,'source_sha256':sha(ab),'packageConfiguration':{},'packageOptions':[],'imports':re.findall(r'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$',ab.decode())};assert ar['source_sha256']=='7da299554862c061fd166df3085c3b4558ac69503a8470b0f1ac3e6b2db76052'
dag={};todo=[I,A]
while todo:
 m=todo.pop()
 if m in dag:continue
 row=ar if m==A else bd.get(m)
 if row is None:continue
 dag[m]=row;todo.extend(row['imports'])
project={m for m,n in dag.items()if n['root']==LR};deps=project-{I,A};external=set(dag)-project
assert len(project)==3333 and len(deps)==3331 and len(external)==8292 and len(dag)==11625;checks.append('independently_derived3331plus2_project8292_external11625_source_nodes')
assert set(dag)-set(bd)=={A}and {I,A}&set(bd)=={I};checks.append('existing_implementation_remains_old_source_node_only_audit_is_new')
with zipfile.ZipFile('/tmp/jain-base-breaking-47977004173-independent/raw-export-provider.zip')as z:raw=z.read('inventory.json')
assert sha(raw)=='2d1f1dff00973d665d4596296c91774c8f407378a8e2ee52589469b52a3a7649';inventory=json.loads(raw);accepted=set(inventory['accepted_modules']);assert deps<=accepted and I in accepted and A not in accepted
# Independent module-file mask: receipt/log and exact six companions only.
def files(m):return {'build/receipts/'+m+'.json','build/logs/'+m+'.log',*('unit-vector-flows-lean/.lake/build/lib/lean/'+m.replace('.','/')+p for p in PARTS)}
wanted=set().union(*(files(m)for m in deps));assert not(wanted&files(I))and not(wanted&files(A))and len(wanted)==3331*8;checks.append('all_eight_old_implementation_receipt_log_and_output_paths_excluded_from_raw_restore_mask')
assert not any(m.startswith('JainFirst.Unconditional.NativeBaseIndexTwoBreaking.')for m in deps);checks.append('no_old_base_proof_owner_in_inherited_dependencies')
# Exercise the unchanged common checker namespace with synthetic cached owners and dependency bytes.
ci=load('independent_initial_common_ci',R/'tools/lean/ci.py')
with tempfile.TemporaryDirectory()as tmp:
 root=pathlib.Path(tmp);repo=root/'repo';run=root/'run';library=repo/'.lake/build/lib/lean';borrow='JainFirst.SyntheticDependency';names={}
 for m in [I,A,borrow]:
  for p in PARTS:
   path=library/(m.replace('.','/')+p);path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(('synthetic '+m+p).encode());names[str(path)]=sha(path.read_bytes())
 with ci.fresh_project_namespace(repo,run,[I,A])as borrowed:
  assert len(borrowed)==6 and all('SyntheticDependency.'in p for p in borrowed);checks.append('common_fresh_namespace_excludes_both_cached_owner_stems')
  assert all(not(run/'strict'/(m.replace('.','/')+p)).exists()for m in [I,A]for p in PARTS);checks.append('no_owned_companion_borrowed_before_synthetic_compile')
  for p in PARTS:
   path=run/'strict'/(I.replace('.','/')+p);path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(b'synthetic newly produced owner output')
 assert all(not(pathlib.Path(p)).exists()for p in borrowed)and all((run/'strict'/(I.replace('.','/')+p)).is_file()for p in PARTS);checks.append('borrowed_links_cleaned_synthetic_fresh_owner_outputs_retained')
 assert all(sha(pathlib.Path(p).read_bytes())==h for p,h in names.items());checks.append('synthetic_fresh_outputs_do_not_overwrite_inherited_cached_owner_bytes')
report={'decision':'PASS_INDEPENDENT_OWNERSHIP_DATA_AND_NAMESPACE_FIXTURES','reviewer':'trine_contract_review','helper_sha256':sha((R/'tools/lean/initial_relative_chain_replay_20261209.py').read_bytes()),'source_commit':'c9582cb65a7071cc947e2654d7a3dbe921a23a90','checks':checks,'fixture_count':len(checks),'counts':{'inherited_project':len(deps),'fresh_owned_roots':2,'project':len(project),'external':len(external),'source_dag':len(dag),'selected_raw_module_files':len(wanted),'inherited_companions':len(deps)*6,'existing_owned_paths_reused':0},'limits':'Independent actual source/DAG/raw-inventory reading plus entirely synthetic common Python namespace fixture. No raw archive extraction, source/cache provisioning, Lean/compiler invocation or Linux/math acceptance.'}
pathlib.Path('/tmp/independent_initial_owner_exclusion_20261209.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps(report,indent=2))
