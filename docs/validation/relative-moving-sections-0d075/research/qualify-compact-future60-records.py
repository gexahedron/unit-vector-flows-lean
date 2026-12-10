from pathlib import Path
import hashlib,json,zipfile,sys,io,re
P=Path('/tmp/jain-0d075/future60'); F=Path('/tmp/jain-0d075/recovery-three/extracted/evidence')
sys.dont_write_bytecode=True;sys.path.insert(0,str(F/'executed-helper'));import extract,stream_json_tables
S=extract.transport.SUFFIXES;C=extract.transport.COMPILER
def need(x,m):
 if not x:raise ValueError(m)
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def read(p):return json.loads(p.read_bytes())
need(digest(P/'frontier.json')=='332d81b4add502ca8fd107f4a631aa0dbeb621b20815631f2b4045fb1b3f95d7','Frontier changed')
need(digest(P/'baseline.json')==extract.transport.REQUIREMENTS,'Baseline changed')
need(digest(P/'extension.json')=='3bf880dc43994715f7fe97623a9e43a01cb5cda38462c2c5fb1115d974cad590','Existing extension changed')
need(digest(P/'regularity.zip')=='bd3ddc66500c0f7429e1c29c294154cb04abb93e0790bc245b0fa7dcffac129a','Original ZIP changed')
frontier=read(P/'frontier.json');baseline=read(P/'baseline.json');extension=read(P/'extension.json');selection=read(Path('/tmp/jain-0d075/claims-review/future60-original-inventory-selection.json'));catalog=read(P/'zip-receipt-catalog.json')
need(selection['inventory_sha256']=='5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216' and not any(selection[k] for k in ['missing_members','missing_modules','source_mismatches','header_import_set_mismatches']),'Original selection unresolved')
need(set(selection['modules'])==set(frontier['additional_sources']) and len(selection['modules'])==60,'Sixty module scope differs')
external_wanted={x['module'] for x in frontier['unresolved']};need(len(external_wanted)==4,'External scope differs')
raws={};manifest=None
with zipfile.ZipFile(P/'regularity.zip') as z:
 mraw=z.read('manifest.json');need(hashlib.sha256(mraw).hexdigest()=='61702f806b56178f3d6cda36e7387cfaa09b8717c1715d3325b5fec3c6dc4eda','Original member manifest differs');manifest=json.loads(mraw)
 need(manifest['compiler_sha256']==C,'Original manifest ABI differs')
 def get(name):
  b=z.read(name);identity=manifest['files'][name]
  need(len(b)==identity['bytes'] and hashlib.sha256(b).hexdigest()==identity['sha256'],'Original ZIP member identity differs '+name)
  return b
 epath=P/'external-artifacts.json';h=hashlib.sha256();n=0
 with z.open('ci-bootstrap/external-artifacts.json') as f,epath.open('xb') as out:
  for b in iter(lambda:f.read(1048576),b''):n+=len(b);h.update(b);out.write(b)
 need({'bytes':n,'sha256':h.hexdigest()}==manifest['files']['ci-bootstrap/external-artifacts.json'],'Complete external inventory differs')
 for m,row in selection['modules'].items():
  need(len(catalog[m])==1,'Ambiguous receipt source');rp=catalog[m][0];rb=get(rp)
  need(hashlib.sha256(rb).hexdigest()==row['receipt_identity']['sha256'] and len(rb)==row['receipt_identity']['bytes'],'Raw original receipt does not match5ffa')
  candidates=[x for x in z.namelist() if x.endswith('/'+m+'.log') or x==m+'.log'];need(len(candidates)==1,'Ambiguous original log');lb=get(candidates[0])
  need(hashlib.sha256(lb).hexdigest()==row['log_identity']['sha256'] and len(lb)==row['log_identity']['bytes'],'Raw original log does not match5ffa')
  for kind,b,suffix in [('receipts',rb,'.json'),('logs',lb,'.log')]:
   dest=P/'original'/kind/(m+suffix);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
  raws[m]=json.loads(rb)
external={};external_count=0
with (P/'external-artifacts.json').open('r',encoding='utf8') as f:
 reader=stream_json_tables.Reader(f)
 for name in reader.keys():
  row=reader.value();external_count+=1
  if name in external_wanted:external[name]=row
 reader.finish()
need(set(external)==external_wanted,'A required original external family is absent')
parts=dict(baseline['expected_artifacts']);source={m:r['source_sha256'] for m,r in baseline['selected_modules'].items()};source.update({m:r['source_sha256'] for m,r in baseline['external_boundaries'].items()})
for m,row in extension['additional_modules'].items():parts[m]=row['expected_artifacts'];source[m]=row['source_sha256']
for m,row in extension['additional_external_boundaries'].items():parts[m]=row['artifacts'];source[m]=row['source_sha256']
for m,row in selection['modules'].items():parts[m]={s:x['sha256'] for s,x in row['artifact_identities'].items()};source[m]=frontier['additional_sources'][m]['source_sha256']
for m,row in external.items():
 need(set(row['artifacts'])==set(S),'New external family is incomplete');parts[m]={s:x['sha256'] for s,x in row['artifacts'].items()};source[m]=row['source_sha256']
configs={k:v for k,v in extension['configurations'].items() if k in ['lean-toolchain','lakefile.toml','lake-manifest.json']}
records={};union={};input_errors=[];part_conflicts=[];recipe_errors=[]
for m,r in raws.items():
 selected=selection['modules'][m];current=frontier['additional_sources'][m]
 need(r['module']==m and r['exit_code']==0 and r['stable'] is True and r['all_six_artifacts'] is True,'Original compiler did not succeed stably '+m)
 need(r['compilerDistribution']['lean_binary_sha256']==C and r['compilerDistribution']['release']=='v4.36.0' and r['packageOptions']==[] and r['packageConfiguration']=={} and isinstance(r['warningAsError'],bool),'Original compiler/recipe options differ '+m)
 need(r['source_and_imports_before']==r['source_and_imports_after']==selected['original_inputs'],'Exact original input inventory differs '+m)
 need(r['log_sha256']==selected['log_identity']['sha256'],'Original compiler log differs '+m)
 outputs={};output_paths={}
 for path,h in r['artifacts'].items():
  matches=[s for s in S if path.endswith('/'+m.replace('.','/')+s)]
  need(len(matches)==1 and matches[0] not in outputs,'Ambiguous original output path');outputs[matches[0]]=h;output_paths[matches[0]]=path
 need(outputs==parts[m],'Original output family is not the selected5ffa variant '+m)
 inputs={}
 for path,h in r['source_and_imports_before'].items():
  key=extract.input_id(path);need(key not in inputs,'Normalized input collision');inputs[key]=h
  if key in union and union[key]!=h:part_conflicts.append({'module':m,'input':key,'first':union[key],'second':h})
  union[key]=h
 imports={x['module'] for x in current['imports']}
 expected={'source:'+m:current['source_sha256'],**{'config:'+k:v for k,v in configs.items()}}
 for name in imports:
  need(name in parts and name in source,'Import outside the closed expected hash graph '+name)
  expected['source:'+name]=source[name]
  expected.update({'artifact:'+name+s:h for s,h in parts[name].items()})
 if inputs!=expected:
  input_errors.append({'module':m,'missing':sorted(set(expected)-set(inputs)),'extra':sorted(set(inputs)-set(expected)),'different':{k:{'recorded':inputs[k],'expected':expected[k]} for k in inputs.keys()&expected.keys() if inputs[k]!=expected[k]}})
 own_paths=[p for p in r['source_and_imports_before'] if p.endswith('/'+m.replace('.','/')+'.lean')];need(len(own_paths)==1,'Own source identity ambiguous')
 memory=[x for x in r['command'] if re.fullmatch('-M[1-9][0-9]*',x)]
 need(len(memory)==1,'Original memory resource flag ambiguous')
 command=[r['command'][0]]+(['-DwarningAsError=true'] if r['warningAsError'] else [])+['-j1',memory[0],'-o',output_paths['.olean'],'-i',output_paths['.ilean'],own_paths[0]]
 if Path(r['command'][0]).name!='lean' or r['command']!=command:recipe_errors.append({'module':m,'actual':r['command'],'expected':command})
 records[m]={'source_git_blob':current['git_blob'],'source_sha256':current['source_sha256'],'receipt_sha256':selected['receipt_identity']['sha256'],'log_sha256':selected['log_identity']['sha256'],'original_command':r['command'],'warningAsError':r['warningAsError'],'source_imports_stable':True,'normalized_original_inputs':inputs,'expected_artifacts':outputs,'artifact_identities':selected['artifact_identities'],'receipt_identity':selected['receipt_identity'],'log_identity':selected['log_identity'],'receipt_member':selected['receipt_member'],'log_member':selected['log_member'],'artifact_member_stem':selected['artifact_member_stem'],'current_direct_imports':sorted(imports)}
status='original-record-source-import-output-closure-passed' if not(input_errors or part_conflicts or recipe_errors) else 'blocked-original-record-incompatibility'
report={'schema':'jain-0d075-future-sixty-original-record-qualification/v1','status':status,'scope':'Original records and exact hash constraints only. The360 project output bodies and24 new external output bodies have not been physically admitted by this pass.','source_commit':'dc0622104da5c7c87f05c5b869f4b43d0650fbe2','frontier_sha256':digest(P/'frontier.json'),'baseline_requirements_sha256':digest(P/'baseline.json'),'existing22_extension_sha256':digest(P/'extension.json'),'original_provider':{'artifact':16033766630,'run':47754854023,'zip_bytes':32855829,'zip_sha256':digest(P/'regularity.zip'),'manifest_sha256':hashlib.sha256(mraw).hexdigest(),'manifest_candidate_complete':manifest['candidate_complete'],'limitation':'Only individually successful original inherited records are selected; no whole producer-candidate acceptance is inferred.'},'original_checkpoint_inventory_sha256':selection['inventory_sha256'],'compiler_sha256':C,'counts':{'project_modules':60,'project_parts':360,'project_part_bytes':sum(x['bytes'] for r in selection['modules'].values() for x in r['artifact_identities'].values()),'raw_receipt_log_pairs':60,'normalized_original_inputs':len(union),'new_external_families':4,'new_external_parts':24,'external_inventory_modules':external_count,'all_existing_plus_added_project_families':2538,'all_existing_plus_added_external_families':1059,'all_existing_plus_added_parts':21582},'input_mismatches':input_errors,'output_hash_conflicts':part_conflicts,'recipe_mismatches':recipe_errors,'new_external_inventory_sha256':digest(P/'external-artifacts.json'),'new_external_boundaries':external,'modules':records,'dependency_order':frontier['additional_dependency_order'],'limits':['No cache installation, Lean invocation or action/audit acceptance.','Pinned package source hashes in original external records must still be checked against actual immutable package checkouts.','All original360 bodies must be recovered with exact member hashes; a later consumer must requalify its actual source/configuration/compiler/full import namespace.']}
(P/'record-qualification.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');(P/'normalized-original-input-union.json').write_text(json.dumps(union,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':status,'counts':report['counts'],'input_mismatches':input_errors,'recipe_mismatches':recipe_errors,'conflicts':part_conflicts}));print('report',digest(P/'record-qualification.json'),(P/'record-qualification.json').stat().st_size)
