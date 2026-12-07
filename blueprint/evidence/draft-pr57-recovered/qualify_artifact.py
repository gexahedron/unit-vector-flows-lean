#!/usr/bin/env python3
"""Independent read-only qualification of provider-bound PR27/29 compiler archives.
Does not execute archive helpers, invoke Lean, modify a checkout, or grant math acceptance.
"""
import collections,hashlib,io,json,pathlib,subprocess,zipfile,stat,re,base64,math
ROOT=pathlib.Path('/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1')
OUT=ROOT/'research/agents/draft_pr_resume_20261207/pr57_review/provenance';OUT.mkdir(exist_ok=True)
PINS={57:dict(artifact=16060512876,sha='25d8f924e6d22336df8ba227a0c71cfa1950415385bd070fb25b499488c24549',size=36785661,run='47818911528',helper='34ad734adda2228f90b96dfdacfaa171779a235e',workflow='32971407661cc113e50b7dc348373de474fe225b',source='96be1686e4efc73778bd77c122d1d2a6cccbaabd',kind='regularity',declarations=662,private=350,public=60,theorems=44,definitions=14,inductives=2)}
def sha(b):return hashlib.sha256(b).hexdigest()
def unique_json(b):
 def pairs(items):
  d={}
  for k,v in items:
   assert k not in d,('duplicate JSON key',k)
   d[k]=v
  return d
 return json.loads(b,object_pairs_hook=pairs,parse_constant=lambda v:(_ for _ in ()).throw(ValueError(v)))
def git_blobs(ref,paths):
 paths=list(dict.fromkeys(paths));p=subprocess.run(['git','cat-file','--batch'],input=b''.join((ref+':'+x+'\n').encode() for x in paths),cwd=ROOT,stdout=subprocess.PIPE,check=True);s=io.BytesIO(p.stdout);out={}
 for path in paths:
  hdr=s.readline().split();assert len(hdr)==3,(ref,path,hdr);assert hdr[1]==b'blob',(ref,path,hdr)
  b=s.read(int(hdr[2]));assert s.read(1)==b'\n';out[path]=b
 assert not s.read();return out
for number,pin in PINS.items():
 errors=[];checks=collections.Counter();details={};archive=pathlib.Path('/private/tmp/pr57-completed-evidence-47818911528.zip');data=archive.read_bytes()
 def check(ok,msg):
  checks['assertions']+=1
  if not ok:errors.append(msg)
 check(len(data)==pin['size'],'provider ZIP size');check(sha(data)==pin['sha'],'provider ZIP digest')
 z=zipfile.ZipFile(io.BytesIO(data));names=z.namelist();check(len(names)==len(set(names)),'unique ZIP entries')
 for i in z.infolist():
  check(not i.is_dir() and not pathlib.PurePosixPath(i.filename).is_absolute() and '..' not in pathlib.PurePosixPath(i.filename).parts,'safe ZIP path '+i.filename)
  check(not stat.S_ISLNK(i.external_attr>>16),'no ZIP symlink '+i.filename)
 manifest=unique_json(z.read('manifest.json'));check(set(names)==set(manifest['files'])|{'manifest.json'},'complete manifest inventory')
 for path,entry in manifest['files'].items():
  b=z.read(path);check(len(b)==entry['bytes'] and sha(b)==entry['sha256'],'manifest bytes '+path)
 checks['manifest_files']=len(manifest['files']);details['manifest_sha256']=sha(z.read('manifest.json'))
 spec=unique_json(z.read('helpers/expected-sources.json'));cand=unique_json(z.read('continuation-regularity-acceptance-candidate.json'));prep=unique_json(z.read('ci-prepare.json'));status=unique_json(z.read('replay-status.json'));closure=unique_json(z.read('current-closure.json'));summary=unique_json(z.read('audit-summary.json'))[0]
 for obj,key in [(manifest,'source_commit'),(spec,'source_commit'),(cand,'proof_source_commit'),(prep,'proof_source_commit')]:check(obj[key]==pin['source'],'exact source identity '+key)
 for obj in [manifest,cand]:check(str(obj['run_id'])==pin['run'] and str(obj['run_attempt'])=='1','run identity')
 check(cand['workflow_sha']==pin['workflow'] and prep['workflow_sha']==pin['workflow'],'executed workflow identity')
 check(manifest['candidate_complete'] and cand['status']=='strict-checks-complete-independent-review-required','candidate completion')
 check(status['failed'] is False and status['pending']==0 and status['done']==status['total']==len(closure),'closure completion')
 check(set(status['strict_roots_done'])==set(spec['targets'])==set(cand['targets']),'fresh root inventory')
 # Authenticate packaged helper bytes to the exact public helper commit, without executing helpers.
 helper_prefix='.github/scripts/continuation-regularity/'
 helper_paths={n:('.github/workflows/continuation-regularity-validation.yml' if n=='helpers/workflow.yml' else helper_prefix+n.removeprefix('helpers/')) for n in names if n.startswith('helpers/')}
 helper_blobs=git_blobs(pin['helper'],helper_paths.values())
 for archive_path,repo_path in helper_paths.items():check(z.read(archive_path)==helper_blobs[repo_path],'helper commit binding '+archive_path)
 checks['authenticated_helpers']=len(helper_paths)
 dependency_blobs=git_blobs(spec['dependency_source_commit'],spec['dependency_files'])
 proof_dependency_blobs=git_blobs(pin['source'],spec['dependency_files'])
 for path,h in spec['dependency_files'].items():check(sha(dependency_blobs[path])==h and dependency_blobs[path]==proof_dependency_blobs[path]==z.read('proof-source/'+path),'explicit dependency source/snapshot binding '+path)
 project={m:v for m,v in closure.items() if v['root']==prep['logical_repo']};relpaths=[v['source'].removeprefix(prep['logical_repo']+'/') for v in project.values()]+list(spec['configuration_files']);sources=git_blobs(pin['source'],relpaths)
 def actual_imports(raw):
  text=raw.decode();out=[];depth=0;i=0
  while i<len(text):
   if text[i:i+2]=='/-':depth+=1;i+=2
   elif depth and text[i:i+2]=='-/':depth-=1;i+=2
   elif depth:i+=1
   elif text[i:i+2]=='--':
    end=text.find('\n',i);i=len(text) if end<0 else end
   else:out.append(text[i]);i+=1
  result=[]
  for line in ''.join(out).splitlines():
   if not line.strip() or line.strip() in ('module','prelude'):continue
   match=re.fullmatch(r'\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*',line)
   if not match:break
   tokens=match.group(1).split();assert all(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',t) for t in tokens),tokens
   result.extend(tokens)
  return result
 for module,node in project.items():
  path=node['source'].removeprefix(prep['logical_repo']+'/');check(actual_imports(sources[path])==node['imports'],'actual source import header '+module)
 checks['project_source_headers']=len(project)
 for path,expected in (spec['files']|spec['configuration_files']).items():
  check(sha(sources[path])==expected,'source pin '+path);check(z.read('proof-source/'+path)==sources[path],'proof snapshot '+path)
 snapshot=unique_json(z.read('ci-bootstrap/source-config-before.json'));check(snapshot==unique_json(z.read('ci-bootstrap/source-config-after.json')),'stable full bootstrap source/config snapshot')
 external=unique_json(z.read('ci-bootstrap/external-artifacts.json'));provenance=unique_json(z.read('ci-bootstrap/provenance.json'))
 check(provenance['status']=='ready' and provenance['external_proof_build_fallback'] is False,'official external bootstrap ready without proof fallback')
 check(provenance['repository']['head']==pin['source'] and provenance['root_configs']==spec['configuration_files'],'bootstrap repository/config pin')
 check(provenance['closure_sha256']==sha(z.read('current-closure.json')) and provenance['closure_count']==len(closure),'bootstrap full closure binding')
 check(provenance['external_artifact_inventory_sha256']==sha(z.read('ci-bootstrap/external-artifacts.json')),'external artifact inventory binding')
 check(provenance['compiler']['lean_sha256']==manifest['compiler_sha256']==cand['compiler_sha256']==prep['compiler_sha256'],'compiler binary SHA binding')
 check(provenance['builder_sha256']==sha(z.read('helpers/lean_build.py')) and provenance['helper_sha256']==sha(z.read('helpers/bootstrap_external.py')),'bootstrap helper bindings')
 check(provenance['ci']['GITHUB_RUN_ID']==pin['run'] and provenance['ci']['GITHUB_SHA']==pin['workflow'],'bootstrap run identity')
 lock=unique_json(sources['lake-manifest.json']);locked={p['name']:p for p in lock['packages']}
 for package,identity in provenance['packages'].items():
  check(identity['head']==identity['revision']==locked[package]['rev'],'locked package identity '+package)
 for path,b in sources.items():check(snapshot.get(prep['logical_repo']+'/'+path)==sha(b),'bootstrap snapshot exact project/config source '+path)
 external_output_map={part['path']:part['sha256'] for entry in external.values() for part in entry['artifacts'].values()}
 check(set(external)==set(closure)-set(project),'complete official external module inventory')
 check(len(external_output_map)==len(external)*6==provenance['artifact_part_count'],'all official external output metadata parts')
 for module in external:
  check(external[module]['source_sha256']==snapshot[closure[module]['source']],'official external source snapshot '+module)
 for command in provenance['commands']:
  check(command['exit_code']==0,'bootstrap command success '+command['name']);check(sha(z.read('ci-bootstrap/'+command['log']))==command['log_sha256'],'bootstrap command log binding '+command['name'])
 checks['official_external_output_metadata_parts']=len(external_output_map)
 exact=unique_json(z.read('exact-import-closure.json'));check(exact['compiler_sha256']==manifest['compiler_sha256'] and exact['parser_sha256']==sha(z.read('helpers/ImportHeaders.lean')),'actual Lean header parser/compiler binding');check(set(exact['modules'])==set(closure),'exact actual-header source inventory')
 for module,node in closure.items():
  parsed=exact['modules'][module];check(parsed['source_sha256']==snapshot[node['source']],'actual header source identity '+module);check([r[0] for r in parsed['imports'] if r[0] in closure]==[d for d in node['imports'] if d in closure],'actual non-core header edges '+module);check(all(len(r)==4 and all(type(b) is bool for b in r[1:]) for r in parsed['imports']),'actual import visibility/all/meta flags '+module)
 checks['actual_lean_import_records']=len(exact['modules'])
 receipts={m:unique_json(z.read('receipts/'+m+'.json')) for m in project};output_map={path:dig for r in receipts.values() for path,dig in r['artifacts'].items()}
 source_map={prep['logical_repo']+'/'+path:sha(b) for path,b in sources.items()}
 for module,receipt in receipts.items():
  check(receipt['compilerDistribution']['lean_binary_sha256']==manifest['compiler_sha256'] and receipt['compilerDistribution']['release']=='v4.36.0','selected receipt compiler identity '+module)
  check(receipt['module']==module,'receipt module '+module);check(receipt['exit_code']==0 and receipt['stable'] is True,'successful stable receipt '+module);check(receipt['source_and_imports_before']==receipt['source_and_imports_after'],'unchanged receipt inputs '+module)
  check(sha(z.read('logs/'+module+'.log'))==receipt['log_sha256'],'compiler log binding '+module)
  inputs=receipt['source_and_imports_before'];check(inputs.get(closure[module]['source'])==source_map[closure[module]['source']],'source-commit receipt binding '+module)
  for path,digest in inputs.items():
   if path in source_map:check(digest==source_map[path],'current source/config input '+module+' '+path);checks['source_config_bindings']+=1
   elif path in output_map:check(digest==output_map[path],'project import/output binding '+module+' '+path);checks['project_import_output_bindings']+=1
   elif path in external_output_map:check(digest==external_output_map[path],'external import/output metadata binding '+module+' '+path);checks['external_import_output_metadata_bindings']+=1
   elif path in snapshot:check(digest==snapshot[path],'external source/config binding '+module+' '+path);checks['external_source_config_bindings']+=1
   else:check(False,'unbound imported input '+module+' '+path)
  # Every declared direct project import binds both its literal source and actual artifact map.
  for imported in closure[module]['imports']:
   if imported in project:
    producer=receipts[imported];check(inputs.get(closure[imported]['source'])==source_map[closure[imported]['source']],'direct imported source '+module+' <- '+imported)
    for path,digest in producer['artifacts'].items():check(inputs.get(path)==digest,'direct imported artifact '+module+' <- '+imported+' '+path)
 checks['selected_project_receipts']=len(receipts);checks['official_external_modules']=len(closure)-len(project)
 retry_count=0
 for module,q in receipts.items():
  if 'memoryRetry' not in q:continue
  e=q['memoryRetry'];retry_count+=1;raw=base64.b64decode(e['failed_receipt_b64'],validate=True);log=base64.b64decode(e['failed_log_b64'],validate=True);f=unique_json(raw)
  check(e['schema']=='gexahedron.lean-memory-retry/v1' and e['retry_number']==1 and e['baseline_memory_mib']==4096 and e['retry_memory_mib']==10000,'bounded retry schema/budgets '+module)
  check(len(raw)<=4*1024*1024 and len(log)<=4096 and sha(raw)==e['failed_receipt_sha256'] and sha(log)==e['failed_log_sha256'],'embedded retry failure bytes '+module)
  check(log==b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter' (potential solution: increase memory consumption threshold)\n",'exact eligible memory diagnostic '+module)
  check(f['module']==module and f['exit_code']==-6 and f['stable'] is True and f['warningAsError'] is False and q['warningAsError'] is False,'eligible non-strict memory failure '+module)
  check(f['command'][2]=='-M4096' and q['command']==f['command'][:2]+['-M10000']+f['command'][3:],'memory-only retry recipe change '+module)
  for field in ('cwd','packageOptions','packageConfiguration','compilerDistribution','environment_sha256'):check(q[field]==f[field],'retry stable '+field+' '+module)
  check(f['source_and_imports_before']==f['source_and_imports_after']==q['source_and_imports_before']==q['source_and_imports_after'],'retry unchanged exact inputs '+module)
  check(e['failed_ci']==f['ciExecution'] and e['retry_ci']==q['ciExecution'],'retry original execution envelope '+module)
  check(all(f['ciExecution'][k]==q['ciExecution'][k] for k in ('GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA','CONSERVATION_CI_WORKFLOW_SHA')),'same retry producer/run/attempt '+module)
  adm=e['admission'];check(adm['other_workers']==0 and adm['available_memory_mib']>=12048 and f['ciExecution']['finished_unix_time']<=adm['unix_time']<=q['ciExecution']['started_unix_time'],'isolated retry admission/timing '+module)
  for field,b in [('receipt',raw),('log',log)]:
   row=e['history'][field];path='receipts/history/'+pathlib.PurePosixPath(row['path']).name;check(z.read(path)==b and sha(b)==row['sha256'],'exact archived bounded retry history '+module+' '+field)
  if 'sourceReplay' in f:
   check(f['sourceReplay']['kind']=='fresh-compiler' and f['sourceReplay']['strictInvocation'] is False and f['sourceReplay']['before']==f['sourceReplay']['after']==q['sourceReplay']['before']==q['sourceReplay']['after'],'retry unchanged source DAG certificate '+module)
 checks['independent_memory_retry_envelopes']=retry_count

 for module in spec['targets']:
  r=receipts[module];cmd=r['command'];check('memoryRetry' not in r and module not in status['memory_retry_attempted'],'no owned root retry '+module);check(cmd==[prep['logical_lean'],'-j1','-M10000','-DwarningAsError=true','-o',closure[module]['output'],'-i',closure[module]['output'].removesuffix('.olean')+'.ilean',closure[module]['source']],'exact owned compiler command '+module);check(all(x in cmd for x in ['-j1','-M10000','-DwarningAsError=true']),'strict invocation '+module);check(r['warningAsError'] is True and r['packageOptions']==[] and r['packageConfiguration']=={},'strict package options '+module)
  check(r['sourceReplay']['kind']=='fresh-compiler' and r['sourceReplay']['strictInvocation'] is True and r['sourceReplay']['before']==r['sourceReplay']['after'],'fresh source replay '+module)
  check(r['ciExecution']['GITHUB_RUN_ID']==pin['run'] and r['ciExecution']['GITHUB_RUN_ATTEMPT']=='1' and r['ciExecution']['GITHUB_SHA']==pin['workflow'],'fresh execution identity '+module)
  check(sha(z.read('receipts/'+module+'.json'))==cand['target_receipts'][module],'candidate receipt binding '+module)
  check(len(r['artifacts'])==6 and r['all_six_artifacts'] is True,'six owned outputs '+module)
  for path,digest in r['artifacts'].items():
   rel='target-artifacts/'+path.split('/.lake/build/lib/lean/',1)[1];check(sha(z.read(rel))==digest,'actual owned binary '+rel);checks['actual_owned_outputs']+=1
  log=z.read('logs/'+module+'.log').decode();check('sorry' not in log and 'warning:' not in log and 'error:' not in log,'clean strict log '+module)
 # Reconstruct the complete recursive source-DAG fingerprints from authenticated project Git blobs,
 # stable external source/config metadata, ordered imports and the pinned compiler.
 policy=unique_json(z.read('transitive-source-replay-policy.json'));baseline=policy['baseline_immutable_source']
 changed=subprocess.check_output(['git','diff','--name-only','--diff-filter=AM',baseline,pin['source'],'--','JainFirst'],cwd=ROOT,text=True).splitlines();changed={p[:-5].replace('/','.') for p in changed if p.endswith('.lean')}
 check(set(policy['changed_project_sources'])==changed,'changed-source policy exact Git diff');check(set(policy['seeds'])==changed|set(spec['targets']),'forced source replay seed inventory')
 affected_cache={}
 def affected(m):
  if m not in closure:return False
  if m not in affected_cache:affected_cache[m]=m in policy['seeds'] or any(affected(d) for d in closure[m]['imports'])
  return affected_cache[m]
 affected_modules={m for m in closure if affected(m)};replay=cand['source_replay_validation'];check(replay['affected_count']==len(affected_modules) and set(row['module'] for row in replay['validated'])==affected_modules,'all affected source descendants freshly replayed');check(replay['policy_sha256']==sha(z.read('transitive-source-replay-policy.json')),'source replay policy binding')
 rootconfigs={prep['logical_repo']+'/'+p:v for p,v in spec['configuration_files'].items()};memo={};visiting=set()
 mathopts=['-Dpp.unicode.fun=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3','-Dweak.linter.unreachableTactic=false','-Dweak.linter.unnecessarySeqFocus=false','-Dweak.linter.mathlibStandardSet=true','-Dweak.linter.style.header=true','-Dweak.linter.checkInitImports=true','-Dweak.linter.allScriptsDocumented=true','-Dweak.linter.style.longFile=1500']
 tauopts=['-Dweak.linter.mathlibStandardSet=true','-Dweak.linter.unusedVariables.analyzeTactics=true','-Dweak.linter.style.longFile=1500','-Dweak.linter.style.longFileDefValue=1500','-Dweak.linter.style.header=true','-DwarningAsError=true']
 def digest(m):
  if m in memo:return memo[m]
  if m not in closure:payload={'builtin':m,'compiler':manifest['compiler_sha256']}
  else:
   assert m not in visiting;visiting.add(m);node=closure[m];root=node['root'];package={root+'/'+file:snapshot[root+'/'+file] for file in ['lakefile.lean','lakefile.toml','lean-toolchain','lake-manifest.json'] if root+'/'+file in snapshot} if root!=prep['logical_repo'] else {};opts=mathopts if root.endswith('/mathlib') and m.split('.')[0] in ('Mathlib','Archive','Counterexamples') else tauopts if root.endswith('/TauCeti') and m.split('.')[0]=='TauCeti' else []
   payload={'module':m,'source':node['source'],'source_sha256':snapshot[node['source']],'configuration':rootconfigs,'packageConfiguration':package,'packageOptions':opts,'compiler':manifest['compiler_sha256'],'imports':[[d,digest(d)] for d in node['imports']]};visiting.remove(m)
  memo[m]=sha(json.dumps(payload,sort_keys=True,separators=(',',':')).encode());return memo[m]
 def reachable(m,seen):
  if m in seen:return
  seen.add(m)
  if m in closure:
   for dep in closure[m]['imports']:reachable(dep,seen)
 for row in replay['validated']:
  m=row['module'];seen_reachable=set();reachable(m,seen_reachable);expected={'schema':'recursive-source-dag-sha256-v1','module':m,'sha256':digest(m),'source_modules':len(seen_reachable & set(closure))};receipt=receipts[m]
  check(row['certificate']==expected==receipt['sourceReplay']['before']==receipt['sourceReplay']['after'],'recursive source certificate '+m);check(row['receipt_sha256']==sha(z.read('receipts/'+m+'.json')),'replayed receipt binding '+m);check(receipt['sourceReplay']['kind']=='fresh-compiler' and not receipt.get('verificationKind'),'replayed real compiler invocation '+m)
 checks['recursive_source_certificates']=len(replay['validated'])
 # Independently parse the v2 exhaustive originating declaration, summary and total records.
 audit_spec=spec['audits'][0];log=z.read('logs/'+audit_spec['audit_module']+'.log').decode();rows=[];origins={};totals=[];seen=set();allowed={'propext','Classical.choice','Quot.sound'}
 for line in log.splitlines():
  if audit_spec['audit_record_prefix']+' ' in line:
   row=unique_json(line.split(audit_spec['audit_record_prefix']+' ',1)[1]);check(set(row)=={'name','module','kind','private','required_public','axioms'},'actual-origin record schema');check(row['name'] not in seen,'unique originating declaration '+row['name']);seen.add(row['name']);check(set(row['axioms'])<=allowed,'standard recursive axioms '+row['name']);check(type(row['private']) is bool and type(row['required_public']) is bool,'audit boolean flags');rows.append(row)
  elif audit_spec['audit_origin_prefix']+' ' in line:
   o=unique_json(line.split(audit_spec['audit_origin_prefix']+' ',1)[1]);check(o['module'] not in origins,'unique origin summary');origins[o['module']]=o
  elif audit_spec['audit_total_prefix']+' ' in line:totals.append(unique_json(line.split(audit_spec['audit_total_prefix']+' ',1)[1]))
 expected_heads=audit_spec['required_heads'];check(len(origins)==14 and set(origins)==set(expected_heads),'fourteen exact implementation origins')
 required={(o,n):kind for o,heads in expected_heads.items() for n,kind in heads.items()};found={}
 for row in rows:
  key=(row['module'],row['name']);kind=required.get(key);check(row['module'] in origins,'valid actual origin');check(row['required_public']==(kind is not None),'required-public record classification')
  if kind is not None:check(row['kind']==kind and row['private'] is False,'required public declaration kind/visibility');found[key]=row
 check(set(found)==set(required),'every required public head present')
 for origin,o in origins.items():
  rr=[r for r in rows if r['module']==origin];rrq=[r for r in rr if r['required_public']];expected={'module':origin,'declarations':len(rr),'private':sum(r['private'] for r in rr),'required_public':len(rrq)};check(o==expected,'origin counts match actual declarations '+origin)
 for key,value in [('declarations',len(rows)),('private',sum(r['private'] for r in rows)),('public',len(required)),('theorems',sum(k=='theorem' for k in required.values())),('definitions',sum(k=='definition' for k in required.values())),('inductives',sum(k=='inductive' for k in required.values()))]:check(value==pin[key],'pinned '+key+' count');details[key]=value
 check(len(totals)==1,'one compiled exhaustive total');total=totals[0];check({k:total[k] for k in ('declarations','private','required_public','origins')}=={'declarations':662,'private':350,'required_public':60,'origins':14} and set(total['distinct_axioms'])==allowed,'compiled total/axiom consistency')
 check(summary['origins']==[origins[m] for m in sorted(origins)],'recorded summary per-origin binding');check(cand['actual_origin_audit']==[summary],'candidate compiled audit binding');check(cand['audit_summary_sha256']==sha(z.read('audit-summary.json')),'candidate audit hash')
 details['required_public_heads']=expected_heads;details['owned_root_receipts']={m:dict(sha256=sha(z.read('receipts/'+m+'.json')),log_sha256=receipts[m]['log_sha256'],seconds=receipts[m]['seconds'],outputs=receipts[m]['artifacts']) for m in spec['targets']}
 details['source_dependency_pin']={'source_commit':spec['dependency_source_commit'],'files':spec['dependency_files'],'scope':'All additionally pinned snapshots authenticated; current-main comparison concerns the consumed closure only. Three unconsumed wrappers must retain current-main versions.'}
 report={'schema':'independent-recovered-draft-compiler-evidence-qualification/v1','pr':number,'provider':pin,'archive':str(archive),'local_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),'remote_main_pin':'8d038b7208b6f985ee15cac840affe5f0378e6ef','checks':dict(checks),'details':details,'errors':errors,'status':'qualified-compiler-evidence' if not errors else 'rejected','limits':['No fresh compiler run was performed by this reviewer.','Inherited project binaries omitted from ZIP are receipt/output bound, not rehashed here.','Official external cache binaries are identified by provenance, not independently rehashed here.','Mathematical original-contract, manuscript and current-main integration acceptance are separate.']}
 merge=unique_json((OUT/'executed-merge.json').read_bytes());workflow=(OUT/'executed-workflow.yml').read_bytes();check(workflow==z.read('helpers/workflow.yml'),'executed workflow bytes equal authenticated helper');check([p['sha'] for p in merge['parents']]==['48c4bbb51990a2b20e8be64b5822c5d1267c3d03',pin['helper']],'executed merge parent binding')
 report['checks']=dict(checks);report['errors']=errors;report['status']='qualified-compiler-evidence' if not errors else 'rejected'
 report['executedWorkflowBinding']={'merge':merge['sha'],'parents':[p['sha'] for p in merge['parents']],'workflowSHA256':sha(workflow),'workflowMatchesAuthenticatedHelper':True}
 report['currentMainCompatibility']={'report':'current-main-compatibility.json','sha256':sha((OUT/'current-main-compatibility.json').read_bytes()),'sourceHashes':'consumed-project-sources.json','sourceHashesSHA256':sha((OUT/'consumed-project-sources.json').read_bytes()),'status':'PASS','projectModules':3020,'inheritedModules':3005,'rootConfigurations':3,'note':'Only15 absent owned modules are added. Preserve current main unused Actual/Audit/Targets wrappers; no consumed dependency drift or ancestor rebuild is justified.'}
 report['providerJob']={'id':146628063068,'runId':47818911528,'attempt':1,'conclusion':'success','strictOwnedStep':'Verify actual imports and compile all fifteen roots freshly','source':pin['source'],'helper':pin['helper']}
 dest=OUT/f'pr{number}-artifact-qualification.json';dest.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps({'pr':number,'status':report['status'],'errors':len(errors),'first_errors':errors[:15],'checks':dict(checks),'report':str(dest),'report_sha256':sha(dest.read_bytes())}))
