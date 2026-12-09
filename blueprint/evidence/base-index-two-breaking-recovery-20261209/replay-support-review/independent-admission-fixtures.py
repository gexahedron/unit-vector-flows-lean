import copy, hashlib, importlib.util, json, pathlib, tempfile, types, sys
sys.dont_write_bytecode=True
repo=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean')
old=pathlib.Path('/tmp/jain-pr101-cache-inspection-20261209')
def load(name,path):
 s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
helper=load('independent_base_admission',repo/'tools/lean/base_breaking_recovery_20261209.py')
helper_before=helper.sha(repo/'tools/lean/base_breaking_recovery_20261209.py')
checks=[]
def rejects(label,fn):
 try:fn()
 except (ValueError,FileExistsError): checks.append(label);return
 raise AssertionError('Expected rejection: '+label)
for i,name in enumerate(['../x','x/../y','/x','x//y','x/./y','x\\y','x:y','x\x00y','é','x'*1025]):
 rejects('canonical_negative_'+str(i),lambda n=name:helper.canonical(n))
for name in ['unit-vector-flows-lean/.lake/build/lib/lean/JainFirst/Core.olean.private','build/receipts/history/JainFirst.Core.hash.json']:
 assert helper.canonical(name)==name
checks.append('canonical_real_transport_names')
for text in ['{"x":1,"x":2}','{"x":NaN}','{"x":Infinity}','{"x":-Infinity}']:
 rejects('strict_json_'+text,lambda t=text:helper.loads(t))
assert helper.loads('{"x":[1,true,null]}')=={'x':[1,True,None]};checks.append('strict_json_valid')
with tempfile.TemporaryDirectory() as temp:
 root=pathlib.Path(temp);inside=root/'inside';inside.mkdir();(inside/'ok').write_bytes(b'ok');outside=root/'outside';outside.mkdir();(inside/'linked').symlink_to(outside,target_is_directory=True)
 rejects('physical_parent_symlink',lambda:helper.physical(inside,'linked/file'))
 (inside/'filelink').symlink_to(inside/'ok');rejects('sha_file_symlink',lambda:helper.sha(inside/'filelink'))
 helper.write(inside/'receipt.json',{'x':1});rejects('write_refuses_reuse',lambda:helper.write(inside/'receipt.json',{'x':2}))
# Full original-data test of the new batch certificate implementation.
dag=json.loads((old/'source-dag-final.json').read_text());spec=json.loads((old/'controls/expected-sources.json').read_text());replay=json.loads((old/'dependency-replay.json').read_text());rebuilt=set(replay['rebuilt'])
certs=helper.snapshot_certificates(dag['nodes'],dag['root_configuration'])
for module in spec['source_replay']['affected']:
 q=json.loads((old/('dependency-receipts' if module in rebuilt else 'original-receipts')/(module+'.json')).read_text())
 assert q['sourceReplay']['before']==q['sourceReplay']['after']==certs[module],module
checks.append('all_81_real_affected_certificates_exact')
# Independent tiny-DAG reference: preserve duplicate imports/order, count unique sources.
def fixture_node(m,imports):return {'source':'/r/'+m+'.lean','source_sha256':hashlib.sha256(m.encode()).hexdigest(),'imports':imports,'packageConfiguration':{},'packageOptions':[]}
small={'A':fixture_node('A',['B','B','Init']), 'B':fixture_node('B',[])};cfg={'/r/lean-toolchain':'a'*64}
def reference(m):
 if m not in small:return hashlib.sha256(json.dumps({'builtin':m,'compiler':helper.COMPILER},sort_keys=True,separators=(',',':')).encode()).hexdigest()
 n=small[m];payload={'module':m,'source':n['source'],'source_sha256':n['source_sha256'],'configuration':cfg,'packageConfiguration':n['packageConfiguration'],'packageOptions':n['packageOptions'],'compiler':helper.COMPILER,'imports':[[d,reference(d)]for d in n['imports']]}
 return hashlib.sha256(json.dumps(payload,sort_keys=True,separators=(',',':')).encode()).hexdigest()
a=helper.snapshot_certificates(small,cfg);assert a['A']['sha256']==reference('A') and a['A']['source_modules']==2;checks.append('duplicate_import_order_and_unique_count')
changed=copy.deepcopy(small);changed['B']['source_sha256']='f'*64;assert helper.snapshot_certificates(changed,cfg)['A']['sha256']!=a['A']['sha256'];checks.append('changed_transitive_source_invalidates_parent')
changed=copy.deepcopy(small);changed['A']['imports']=['B','Init'];assert helper.snapshot_certificates(changed,cfg)['A']['sha256']!=a['A']['sha256'];checks.append('changed_duplicate_import_list_invalidates_parent')
cyclic={'A':fixture_node('A',['B']),'B':fixture_node('B',['A'])};rejects('source_cycle',lambda:helper.snapshot_certificates(cyclic,cfg))
# Exercise the exact pinned historical recipe classifier against all five real receipts.
legacy=load('independent_legacy_receipts',old/'controls/original_receipts.py');recipes=load('independent_historical_recipes',old/'controls/historical_recipes.py');scope=json.loads((old/'controls/original-producer-scope.json').read_text())
legacy.REPO=helper.LOGICAL_REPO;legacy.LEAN=helper.TOOLCHAIN/'bin/lean';legacy.COMPILER_SHA=helper.COMPILER
legacy.OWNED_STRICT_MODULES=set(scope['targets']);legacy.FROZEN_FRONTIER_RESOURCE_MODULES=set(scope['resource_adjustments']);legacy.FROZEN_FRESH_RESOURCE_MODULES=set(scope['fresh_resource_adjustments'])
with tempfile.TemporaryDirectory() as temp:
 legacy.RECEIPTS=pathlib.Path(temp)
 table=json.loads((old/'controls/historical-recipes.json').read_text())
 for m in table['entries']:(legacy.RECEIPTS/(m+'.json')).write_bytes((old/'original-receipts'/(m+'.json')).read_bytes())
 authority=recipes.HistoricalRecipeAuthority(legacy,old/'controls/historical-recipes.json',expected_sha256=helper.RECIPES_SHA,expected_current_proof=helper.OLD_SOURCE)
 for m in table['entries']:
  row=dag['nodes'][m];node={'root':pathlib.Path(row['root']),'source':pathlib.Path(row['source']),'output':helper.LOGICAL_REPO/'.lake/build/lib/lean'/pathlib.Path(*m.split('.')).with_suffix('.olean')}
  q=json.loads((legacy.RECEIPTS/(m+'.json')).read_text());assert authority.classification(m,node,q)['memory_mib']==10000
 assert len(authority.observations)==5;checks.append('all_five_exact_real_historical_resource_recipes')
 m=next(iter(table['entries']));row=dag['nodes'][m];node={'root':pathlib.Path(row['root']),'source':pathlib.Path(row['source']),'output':helper.LOGICAL_REPO/'.lake/build/lib/lean'/pathlib.Path(*m.split('.')).with_suffix('.olean')};q=json.loads((legacy.RECEIPTS/(m+'.json')).read_text());changed_q=copy.deepcopy(q);changed_q['command'][2]='-M12000'
 rejects('historical_in_memory_command_mutation',lambda:authority.classification(m,node,changed_q))
 path=legacy.RECEIPTS/(m+'.json');path.write_bytes(path.read_bytes()+b'\n');assert authority.classification(m,node,q) is None;checks.append('historical_changed_receipt_bytes_not_classified')
 rejects('historical_wrong_table_hash',lambda:recipes.HistoricalRecipeAuthority(legacy,old/'controls/historical-recipes.json',expected_sha256='0'*64,expected_current_proof=helper.OLD_SOURCE))
 rejects('historical_wrong_proof_pin',lambda:recipes.HistoricalRecipeAuthority(legacy,old/'controls/historical-recipes.json',expected_sha256=helper.RECIPES_SHA,expected_current_proof='0'*40))
assert helper.sha(repo/'tools/lean/base_breaking_recovery_20261209.py')==helper_before
out={'decision':'PASS_INDEPENDENT_PURE_AND_ORIGINAL_DATA_FIXTURES','reviewer':'trine_contract_review','helper_sha256':helper_before,'checks':checks,'fixture_count':len(checks),'historical_dag_source_modules':len(dag['nodes']),'real_affected_certificates':len(spec['source_replay']['affected']),'historical_recipes':5,'limits':'Pure fixture/data review only; no provider download, namespace materialization, Lean compilation or mathematical acceptance.'}
pathlib.Path('/tmp/independent_base_admission_fixtures_20261209.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
