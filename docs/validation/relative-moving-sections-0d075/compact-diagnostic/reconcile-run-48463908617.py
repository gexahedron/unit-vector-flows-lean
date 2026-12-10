from pathlib import Path
import hashlib,json,ast
R=Path('/tmp/jain-0d075/downloads/latestfive'); E=R/'extracted/evidence'; A=Path('/tmp/jain-0d075/downloads/accepted10/extracted/evidence')
SUFFIXES=('.olean.private','.olean.server','.ir.sig','.olean','.ilean','.ir')
COMPILER='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'; COMMON='8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be'; PROOF='63c1cc1882e06dd64e0ed695a8526b888dc01300'; HELPER='a4a3e7b415ad1249180c809aed38e9d9d620a86b'
def need(ok,msg):
 if not ok:raise ValueError(msg)
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def read(p):return json.loads(p.read_bytes())
def family(relative):
 for s in SUFFIXES:
  if relative.endswith(s):return relative[:-len(s)].replace('/','.'),s
 raise ValueError('Unknown six-part suffix')
source=Path('/tmp/jain-0d075/atlas-helper/validate_compact.py').read_text();tree=ast.parse(source)
owned=next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='OWNED' for t in n.targets))
need(digest(E/'executed-validator.py')==hashlib.sha256(source.encode()).hexdigest(),'Executed validator differs from exact helper')
need(digest(E/'exact-inherited-cohort-requirements.json')=='95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c','Baseline requirement bytes differ')
need(digest(E/'inherited-qualification.json')==digest(A/'inherited-qualification.json')=='b27169fc71b5d48023731456814a21de6c6aedb98008dc0a85e4dbb948fb9ed5','Actual inherited qualification differs from accepted original cohort')
req=read(E/'exact-inherited-cohort-requirements.json');qual=read(E/'inherited-qualification.json');ctx=read(E/'context.json');plan=read(E/'common-strict-run/plan.json');strict=read(E/'common-strict-run/strict-results.json');borrowed=read(E/'common-strict-run/strict-inherited.json');summary=read(E/'strict-summary.json')
need(ctx['proof_source_commit']==PROOF and ctx['producer']['GITHUB_SHA']==HELPER and ctx['producer']['GITHUB_RUN_ID']=='48463908617' and ctx['owned_roots_sha256']==owned,'Producer/source binding differs')
need(ctx['compiler_sha256']==COMPILER and ctx['audit_executed'] is False,'Diagnostic context differs')
need(plan['source_commit']==PROOF and plan['source_sha256']==owned and plan['roots']==sorted(owned) and plan['audits']==[] and not plan['whole_project'] and plan['action'] is None,'Explicit five-root common plan differs')
need(summary['status']=='passed' and summary['exit_code']==0 and summary['source_commit']==PROOF and summary['audit_executed'] is False and summary['common_helper_sha256']==COMMON,'Diagnostic summary differs')
need(len(strict['records'])==5 and strict['audits']==[],'Unexpected strict inventory')
source_snapshot={}
for m,h in owned.items():
 p=E/'proof-source'/(m.replace('.','/')+'.lean');need(digest(p)==h,'Frozen source snapshot differs');source_snapshot[m]=h
configs={'lean-toolchain':'582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a','lakefile.toml':'112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d','lake-manifest.json':'540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10','tools/lean/ci.py':COMMON}
for p,h in configs.items():need(digest(E/'proof-source'/p)==h,'Frozen config/common helper differs')
originals={}
for m,row in req['selected_modules'].items():
 rp=E/'inherited'/row['origin']/'receipts'/(m+'.json');lp=E/'inherited'/row['origin']/'logs'/(m+'.log')
 need(digest(rp)==row['receipt_sha256'],'Original receipt bytes differ');r=read(rp)
 need(r['module']==m and r['exit_code']==0 and r['stable'] is True and r['all_six_artifacts'] is True and r['source_and_imports_before']==r['source_and_imports_after'] and r['compilerDistribution']['lean_binary_sha256']==COMPILER,'Original receipt success/ABI/stability differs')
 need(digest(lp)==r['log_sha256'],'Original log differs')
 output={}
 for path,h in r['artifacts'].items():
  matches=[s for s in SUFFIXES if path.endswith('/'+m.replace('.','/')+s)]
  need(len(matches)==1 and matches[0] not in output,'Ambiguous original family');output[matches[0]]=h
 need(output==req['expected_artifacts'][m],'Original output family differs')
 originals[m]={'receipt_sha256':row['receipt_sha256'],'log_sha256':r['log_sha256']}
need(len(originals)==2456 and len(qual['original_inputs'])==24524,'Inherited original record counts differ')
need(borrowed['inputs_stable'] is True and sorted(borrowed['owned_roots'])==sorted(owned),'Borrowed input stability differs')
need(len(borrowed['borrowed'])==14736,'Borrowed part count differs')
for path,row in borrowed['borrowed'].items():
 need('/strict/' in path,'Unexpected borrowed namespace');m,s=family(path.split('/strict/',1)[1]);need(m not in owned and m in req['selected_modules'] and row['sha256']==req['expected_artifacts'][m][s],'Wrong or owned borrowed part')
 need(row['source'] in qual['physical_artifacts'] and qual['physical_artifacts'][row['source']]==row['sha256'],'Borrowed part does not match admitted original physical bytes')
prior_records=read(A/'common-strict-run/strict-results.json')['records'];core={family(p.split('/lib/lean/',1)[1]):h for row in prior_records for p,h in row.get('imports_sha256',{}).items() if '/lib/lean/Init.' in p}
need(len(core)==6,'Accepted standard-toolchain family absent')
fresh={};records={};imports_count={'Init':0,'inherited':0,'fresh_owned':0}
for row in strict['records']:
 m=row['module'];need(m in owned and m not in records and row['source_sha256']==owned[m] and row['compiler_sha256']==COMPILER,'Fresh source/compiler identity differs')
 need(row['status']=='passed' and row['exit_code']==0 and row['inputs_stable'] is True,'Fresh strict record did not pass')
 command=row['command'];need(command==row['compiler_command'] and command[1:4]==['-DwarningAsError=true','-j1','-M6000'] and command[4]=='-o' and command[6]=='-i' and len(command)==9 and command[0]=='/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean','Strict compiler command differs')
 stem=m.replace('.','/');need(command[5].endswith('/strict/'+stem+'.olean') and command[7].endswith('/strict/'+stem+'.ilean') and command[8].endswith('/proof/'+stem+'.lean'),'Fresh strict output/source scope differs')
 for path,h in row['imports_sha256'].items():
  if '/strict/' in path:
   module,suffix=family(path.split('/strict/',1)[1])
   if module in owned:need((module,suffix) in fresh and fresh[module,suffix]==h,'Fresh dependent import was not an earlier successful output');imports_count['fresh_owned']+=1
   else:need(req['expected_artifacts'][module][suffix]==h,'Inherited direct input differs');imports_count['inherited']+=1
  elif '/lib/lean/' in path:
   key=family(path.split('/lib/lean/',1)[1]);need(key in core and core[key]==h,'Unexpected standard toolchain input');imports_count['Init']+=1
  else:raise ValueError('Unrecognized fresh input namespace')
 need(set(row['outputs_sha256'])=={'strict/'+stem+s for s in SUFFIXES},'Six fresh output inventory differs')
 for path,h in row['outputs_sha256'].items():need(digest(E/'common-strict-run'/path)==h,'Actual fresh output bytes differ');fresh[family(path.removeprefix('strict/'))]=h
 log=E/'common-strict-run/logs'/(m+'.log');need(digest(log)==row['log_sha256'] and log.stat().st_size==0,'Fresh compiler log differs or is nonempty')
 records[m]={'source_sha256':row['source_sha256'],'status':row['status'],'command':command,'log_sha256':row['log_sha256'],'outputs_sha256':row['outputs_sha256'],'imports_sha256':row['imports_sha256'],'elapsed_seconds':row['elapsed_seconds']}
need(set(records)==set(owned) and len(fresh)==30,'Incomplete strict record/output scope')
report={'schema':'jain-0d075-compact-five-diagnostic-author-record-review/v1','status':'all-five-fresh-strict-records-and-output-bytes-reconciled','run':48463908617,'job':148870912726,'artifact':16361883878,'proof':PROOF,'helper':HELPER,'compiler_sha256':COMPILER,'provider_zip_bytes':16945982,'provider_zip_sha256':digest(R/'provider.zip'),'inner_tar_sha256':digest(R/'evidence.tar.gz'),'raw_tar_sha256':digest(R/'evidence.tar'),'regular_archive_members':4976,'original_receipt_log_pairs':len(originals),'original_qualified_input_entries':len(qual['original_inputs']),'borrowed_project_parts':len(borrowed['borrowed']),'owned_outputs':len(fresh),'passed':5,'failed':0,'blocked':0,'audit_executed':False,'direct_import_part_counts':imports_count,'records':records,'evidence_files':{p:digest(E/p) for p in ['executed-validator.py','context.json','strict-summary.json','diagnostic-roots.json','common-strict-run/plan.json','common-strict-run/strict-results.json','common-strict-run/strict-inherited.json','exact-inherited-cohort-requirements.json','inherited-qualification.json']},'limits':['These five fresh diagnostics do not constitute exhaustive audit acceptance or action acceptance.','Inherited actual-body admission is the exact original validator record, independently matched to the accepted moving cohort; unchanged inherited bodies are not re-embedded in this artifact.','This author reconciliation does not replace a separate independent review.']}
(R/'author-record-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps({k:report[k] for k in ['status','passed','failed','blocked','audit_executed','original_receipt_log_pairs','owned_outputs','direct_import_part_counts']}));print('report',digest(R/'author-record-review.json'),(R/'author-record-review.json').stat().st_size)
