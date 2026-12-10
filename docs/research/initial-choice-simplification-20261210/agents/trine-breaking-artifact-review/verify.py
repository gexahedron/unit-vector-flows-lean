#!/usr/bin/env python3
"""Independent PR162 actual-data audit; stdlib/Git reads only, never Lean or artifact code."""
import base64,collections,functools,hashlib,io,json,re,subprocess,tarfile,time,zipfile
from pathlib import Path,PurePosixPath
R=Path('/Users/n.ulyanov/.codex/worktrees/reconstruct-open-obligation-reduction-20261210/unit-vector-flows-lean')
AUTHOR=Path('/Users/n.ulyanov/.codex/worktrees/trine-profile-breaking-20261209/unit-vector-flows-lean')
P=AUTHOR/'blueprint/evidence/trine-profile-breaking-20261209/accepted/run-48401085557-attempt1';E=P/'extracted'
B=Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean/blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1/extracted')
OLD=Path('/private/tmp/jain-base-breaking-47977004173-independent')
OUT=R/'docs/research/initial-choice-simplification-20261210/agents/trine-breaking-artifact-review'
S='1446add9bc0c4ef7c1ef123d4e1aa8cea727f53d';W='488a38e7bfe5fbed47827c0c4536af4e9d84fd3b';MAIN='5248247e1a24878df4f141b0153b37a42d0ecb72';HEAD='a50feaf683c5dc5673163447e6b49ac19f1d650d'
COMP='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00';LR='/workspace/scratch/33b22a72589c/unit-vector-flows-lean';BASE='/workspace/scratch/33b22a72589c';TC='/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux'
PARTS=('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig');PREFIX='JainFirst.Unconditional.NativeTrineIndexTwoBreaking.';OWN={PREFIX+n for n in ('Input','Profiles','Isolation','Breaking','Check','Audit')};CONFIGS=['lean-toolchain','lakefile.toml','lake-manifest.json'];checks=[];facts={}
def sha(b):return hashlib.sha256(b).hexdigest()
def filehash(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for b in iter(lambda:f.read(4*1024*1024),b''):h.update(b)
 return h.hexdigest()
def unique(pairs):
 d={}
 for k,v in pairs:
  if k in d:raise ValueError('duplicate JSON key '+k)
  d[k]=v
 return d
def loads(b):return json.loads(b,object_pairs_hook=unique,parse_constant=lambda x:(_ for _ in ()).throw(ValueError(x)))
def js(p):return loads(Path(p).read_bytes())
def save():
 (OUT/'verification.json').write_text(json.dumps({'schema':'independent-pr162-actual-evidence-review/v1','source':S,'workflow':W,'currentMain':MAIN,'authorHead':HEAD,'checks':checks,'facts':facts,'artifact_pass':facts.get('completed') is True and 'fatal' not in facts and all(x['pass'] for x in checks),'initialLaw185':facts.get('initialLaw185','HOLD: separate authoritative prerequisite verdict not yet received; no active promotion')},ensure_ascii=False,indent=2)+'\n')
def require(ok,message):
 if not ok:raise AssertionError(message)
def check(name,ok,details=None):
 checks.append({'check':name,'pass':bool(ok),'details':details});save();require(ok,name)
def git(*args,cwd=R):return subprocess.check_output(['git',*args],cwd=cwd)
def blobs(ref,paths,cwd=R):
 paths=list(paths);raw=subprocess.check_output(['git','cat-file','--batch'],cwd=cwd,input=''.join(ref+':'+p+'\n' for p in paths).encode());pos=0;out={}
 for p in paths:
  end=raw.index(b'\n',pos);head=raw[pos:end].decode().split();require(len(head)==3 and head[1]=='blob',ref+':'+p+' missing');size=int(head[2]);payload=raw[end+1:end+1+size];pos=end+size+2;out[p]=(sha(payload),head[0],payload)
 return out
def safe(name):return bool(name) and not name.startswith('/') and PurePosixPath(name).as_posix()==name and '..' not in PurePosixPath(name).parts
try:
 artifact=js(OUT/'actual-artifact-api.json');job=js(OUT/'actual-job-api.json');ziphash=filehash(P/'provider.zip')
 check('live authenticated GitHub artifact/job records bind exact run/source and success',artifact['id']==16336875753 and artifact['digest']=='sha256:'+ziphash and artifact['workflow_run']['id']==48401085557 and artifact['workflow_run']['head_sha']==S and artifact['workflow_run']['repository_id']==1477884363 and artifact['size_in_bytes']==(P/'provider.zip').stat().st_size and job['id']==148650668775 and job['run_id']==48401085557 and job['run_attempt']==1 and job['head_sha']==S and job['conclusion']=='success',{'zipSha256':ziphash,'job':job['html_url']})
 with zipfile.ZipFile(P/'provider.zip') as z:
  require(set(z.namelist())=={'evidence.tar.gz','evidence.sha256','manifest.json'} and len(z.infolist())==3,'outer ZIP inventory');inner=z.read('evidence.tar.gz');require(inner==(P/'evidence.tar.gz').read_bytes(),'inner archive bytes');manifest_raw=z.read('manifest.json');require(manifest_raw==(P/'manifest.json').read_bytes(),'manifest bytes');manifest=loads(manifest_raw);require(z.read('evidence.sha256').decode()==sha(inner)+'  evidence.tar.gz\n','inner checksum')
 seen=set();payload_count=0;payload_bytes=0
 with tarfile.open(fileobj=io.BytesIO(inner),mode='r:gz') as t:
  for member in t:
   require(safe(member.name) and member.name not in seen and member.isfile(),'unsafe/duplicate/nonregular member '+member.name);seen.add(member.name);raw=t.extractfile(member).read();require(raw==(E/member.name).read_bytes(),'extracted member changed '+member.name)
   if member.name=='manifest.json':require(raw==manifest_raw,'inner manifest differs')
   else:require(manifest['files'][member.name]=={'bytes':len(raw),'sha256':sha(raw)},'member binding '+member.name);payload_count+=1;payload_bytes+=len(raw)
 check('actual provider/inner archive paths and all 90 payload byte bindings verified',seen==set(manifest['files'])|{'manifest.json'} and payload_count==90 and payload_bytes==manifest['uncompressed_bytes'] and set(manifest['owned_roots'])==OWN and manifest['fresh_run_not_invalidated'] is True and not manifest['recorded_failures'],{'innerSha256':sha(inner),'payloadFiles':payload_count,'payloadBytes':payload_bytes})
 dag=js(E/'qualification/current-source-dag.json');exact=js(E/'qualification/exact-imports.json');admission=js(E/'qualification/admission.json');frozen=js(E/'qualification/frozen-inputs.json');plan=js(E/'run/plan.json');summary=js(E/'run/summary.json');records=js(E/'run/strict-results.json')['records'];inherited=js(E/'run/strict-inherited.json');project={m for m,r in dag.items() if r['root']==LR};deps=project-OWN;external=set(dag)-project
 paths={m:m.replace('.','/')+'.lean' for m in project};control=js(E/'qualification/current-controls.json');control_paths=list(control['files']);original=blobs(S,list(paths.values())+CONFIGS+control_paths);main_tree={line.split('\t',1)[1]:line.split('\t',1)[0].split()[2] for line in git('ls-tree','-r',MAIN).decode().splitlines()};main_diff=[m for m in deps if main_tree.get(paths[m])!=original[paths[m]][1]]
 check('all 3338 original project source bytes match immutable Git; all 3332 inherited sources/configs exact current main',len(project)==3338 and len(deps)==3332 and len(external)==8292 and all(original[p][0]==dag[m]['source_sha256']==frozen[dag[m]['source']] for m,p in paths.items()) and not main_diff and all(main_tree[p]==original[p][1] for p in CONFIGS),{'missingOrDifferentInherited':main_diff,'ownedAbsentFromMain':sorted(m for m in OWN if paths[m] not in main_tree)})
 heads=blobs(HEAD,[paths[m] for m in OWN]);proof=blobs('d173fa6248efd3ef8172ee947bdb5d3ed31ee0ae',[paths[m] for m in OWN]);check('all six executed owned sources equal original proof, current PR head and retained source files',all(original[paths[m]][0]==heads[paths[m]][0]==proof[paths[m]][0]==sha((E/'source'/paths[m]).read_bytes())==manifest['source_sha256'][paths[m]] for m in OWN))
 workflow='.github/workflows/trine-profile-breaking-replay-20261209.yml';api_workflow=js(OUT/'actual-executed-workflow-api.json');wb=base64.b64decode(api_workflow['content'],validate=False);executed=(sha(wb),hashlib.sha1(b'blob '+str(len(wb)).encode()+b'\0'+wb).hexdigest(),wb);commit=js(OUT/'actual-executed-commit-api.json');require(commit['sha']==W and S in {p['sha'] for p in commit['parents']} and executed[1]==api_workflow['sha'],'executed workflow GitHub commit/blob identity');roles=js(E/'qualification/executed-workflow-identity.json');check('executed workflow is actual merge-commit blob; all six controls Git-bound in source and logical copies',executed[0]==roles['workflow_sha256'] and executed[1]==roles['workflow_git_blob'] and roles['executed_workflow_commit']==W and roles['source_commit']==S and manifest['producer']['GITHUB_WORKFLOW_SHA']==W and all(original[p][0]==v['sha256']==sha((E/'source'/p).read_bytes()) and original[p][1]==v['git_blob'] and frozen[v['path']]==v['sha256'] for p,v in control['files'].items()) and all(v['sha256']==control['files'][p]['sha256']==frozen[v['path']] for p,v in js(E/'qualification/logical-controls.json')['files'].items()),{'sourceRole':S,'executedWorkflowRole':W,'workflowBlob':executed[1]})
 base_dag=js(B/'qualification/current-source-dag.json');expected={};todo=list(OWN)
 while todo:
  m=todo.pop()
  if m in expected:continue
  row=dag[m] if m in OWN else base_dag.get(m)
  if row is not None:expected[m]=row;todo.extend(row['imports'])
 check('entire 11630-node closure independently follows six actual source headers and exact accepted base DAG',expected==dag and len(dag)==11630 and all([x[0] for x in exact['modules'][m]['imports'] if x[0] in dag]==[d for d in r['imports'] if d in dag] and exact['modules'][m]['source_sha256']==r['source_sha256'] for m,r in dag.items()) and all(re.findall(r'(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$',original[paths[m]][2].decode())==dag[m]['imports'] for m in OWN))
 lock={p['name']:p for p in loads(original['lake-manifest.json'][2])['packages']};packageids=js(E/'qualification/package-identities.json');groups=collections.defaultdict(dict);package_configs={}
 for m in external:
  row=dag[m];name=PurePosixPath(row['root']).name;require(packageids[name]=={'revision':lock[name]['rev'],'url':lock[name]['url']},'package lock '+name);groups[name][row['source'][len(row['root'])+1:]]=m
  for path,h in row['packageConfiguration'].items():require(path not in package_configs or package_configs[path]==h,'conflicting package config');package_configs[path]=h
 count=0
 for name,mods in groups.items():
  source_blobs=blobs(lock[name]['rev'],mods,AUTHOR/'.lake/packages'/name)
  for path,m in mods.items():require(source_blobs[path][0]==dag[m]['source_sha256']==frozen[dag[m]['source']],'external source '+m);count+=1
 for path,h in package_configs.items():
  name,p=path[len(LR+'/.lake/packages/'):].split('/',1);require(blobs(lock[name]['rev'],[p],AUTHOR/'.lake/packages'/name)[p][0]==h==frozen[path],'package config '+path)
 check('all 8292 external source Git blobs and 27 package configurations match actual locked commits',count==8292 and len(package_configs)==27,{'externalSourceCount':count,'packageConfigurations':len(package_configs)})
 oldzip=zipfile.ZipFile(OLD/'provider.zip');old_inventory=loads(oldzip.read('inventory.json'))
 def oldbytes(name):
  b=oldzip.read(name);require(old_inventory['files'][name]=={'bytes':len(b),'sha256':sha(b)},'old provider member '+name);return b
 def oldjson(name):return loads(oldbytes(name))
 check('original raw/receipt provider ZIP bytes independently rehashed against exact executed source pins',filehash(OLD/'raw-export-provider.zip')=='47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544' and filehash(OLD/'provider.zip')=='00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d',{'rawBytes':(OLD/'raw-export-provider.zip').stat().st_size,'receiptProviderBytes':(OLD/'provider.zip').stat().st_size})
 base_root=B.parent
 require(filehash(base_root/'provider.zip')=='bd649b0c9bf80bba3f5543bc45b0b0aa0071f7bcbcd8c31419f454cd4d9cba6e','base executed provider ZIP digest')
 bm=js(base_root/'manifest.json');base_bad=[]
 for name,row in bm['files'].items():
  raw=(B/name).read_bytes()
  if len(raw)!=row['bytes'] or sha(raw)!=row['sha256']:base_bad.append(name)
 binding=js(E/'qualification/base-executed-binding.json')
 check('all accepted base packet payload bytes and exact admission/DAG provenance bindings current',not base_bad and sha((base_root/'manifest.json').read_bytes())==binding['manifest_sha256'] and sha((B/'qualification/current-source-dag.json').read_bytes())==binding['source_dag_sha256'] and sha((B/'qualification/admission.json').read_bytes())==binding['admission_sha256'],{'basePayloadFiles':len(bm['files']),'bad':base_bad,'baseSource':binding['source_commit'],'baseRun':binding['run']})
 rawzip=zipfile.ZipFile(OLD/'raw-export-provider.zip');raw_inventory_bytes=rawzip.read('inventory.json');raw_inventory=loads(raw_inventory_bytes)
 # Stream every original archived member without materializing a namespace or executing any artifact code.
 raw_seen=set();raw_count=0;raw_bytes=0;raw_bad=[];started=time.monotonic()
 with rawzip.open('project-checkpoint.tar.gz') as gz:
  with tarfile.open(fileobj=gz,mode='r|gz') as archive:
   for member in archive:
    if member.isdir():continue
    require(member.isfile() and safe(member.name) and member.name not in raw_seen,'unsafe/duplicate raw checkpoint member '+member.name);raw_seen.add(member.name);digest=hashlib.sha256();stream=archive.extractfile(member)
    for block in iter(lambda:stream.read(1024*1024),b''):digest.update(block)
    entry={'bytes':member.size,'sha256':digest.hexdigest()}
    if member.name=='inventory.json':
     require(entry=={'bytes':len(raw_inventory_bytes),'sha256':sha(raw_inventory_bytes)},'embedded inventory differs from provider inventory');continue
    if raw_inventory['files'].get(member.name)!=entry:raw_bad.append(member.name)
    raw_count+=1;raw_bytes+=member.size
 check('ALL actual 33157 raw checkpoint member bytes/path/link/duplicate checks independently streamed',not raw_bad and raw_seen==set(raw_inventory['files'])|{'inventory.json'} and raw_count==33157 and raw_bytes==3802860333,{'rawMembers':raw_count,'rawBytes':raw_bytes,'bad':raw_bad,'seconds':round(time.monotonic()-started,2),'noNamespaceExtracted':True})
 configs={LR+'/'+p:h for p,h in oldjson('controls/expected-sources.json')['configuration_files'].items()};official=oldjson('ci-bootstrap/external-artifacts.json');compiled={}
 for m in deps:
  for part in PARTS:
   p='unit-vector-flows-lean/.lake/build/lib/lean/'+m.replace('.','/')+part;compiled[BASE+'/'+p]=raw_inventory['files'][p]['sha256']
 for m in external:
  require(official[m]['source_sha256']==dag[m]['source_sha256'],'official external source '+m)
  for part in PARTS:
   a=official[m]['artifacts'][part];compiled[a['path']]=a['sha256']
 check('all 69744 project/external compiled companion hashes bind original raw or official inventories',len(compiled)==69744 and all(frozen.get(p)==h for p,h in compiled.items()) and set(admission['project_namespace_files'])=={p for p in compiled if p.startswith(LR+'/.lake/build/lib/lean/')} and len(admission['project_namespace_files'])==19992 and not admission['historical_recipe_modules'] and not admission['old_dependency_overlay_modules'],{'inheritedProjectModules':len(deps),'projectCompanions':19992,'externalCompanions':len(compiled)-19992})
 # Recompute certificates directly; do not import/execute old or producer control code.
 @functools.lru_cache(None)
 def recursive(m):
  if m not in dag:payload={'builtin':m,'compiler':COMP}
  else:
   r=dag[m];payload={'module':m,'source':r['source'],'source_sha256':r['source_sha256'],'configuration':configs,'packageConfiguration':r['packageConfiguration'],'packageOptions':r['packageOptions'],'compiler':COMP,'imports':[[d,recursive(d)] for d in r['imports']]}
  return sha(json.dumps(payload,sort_keys=True,separators=(',',':')).encode())
 def certificate(m):
  seen=set();todo=[m]
  while todo:
   x=todo.pop()
   if x in seen or x not in dag:continue
   seen.add(x);todo.extend(dag[x]['imports'])
  return {'schema':'recursive-source-dag-sha256-v1','module':m,'sha256':recursive(m),'source_modules':len(seen)}
 certs={};base_admission=js(B/'qualification/admission.json');scope=oldjson('controls/original-producer-scope.json');memory_scoped=set(scope['resource_adjustments'])|set(scope['fresh_resource_adjustments']);retry_files={};memory_counts=collections.Counter();receipts_bad=[]
 for m in sorted(deps):
  r=dag[m];qb=oldbytes('original-receipts/'+m+'.json');q=loads(qb);log=oldbytes('original-logs/'+m+'.log');inputs={r['source']:r['source_sha256'],**configs}
  for d in r['imports']:
   if d not in dag:continue
   dr=dag[d];inputs[dr['source']]=dr['source_sha256']
   for part in PARTS:inputs[dr['root']+'/.lake/build/lib/lean/'+d.replace('.','/')+part]=compiled[dr['root']+'/.lake/build/lib/lean/'+d.replace('.','/')+part]
  outputs={LR+'/.lake/build/lib/lean/'+m.replace('.','/')+part:compiled[LR+'/.lake/build/lib/lean/'+m.replace('.','/')+part] for part in PARTS};mm=[a for a in q['command'] if a.startswith('-M')];require(len(mm)==1 and mm[0] in ['-M4096','-M6144','-M10000'],'memory recipe '+m);memory=int(mm[0][2:]);memory_counts[memory]+=1
  command=[TC+'/bin/lean','-j1',mm[0]]+(['-DwarningAsError=true'] if q['warningAsError'] else [])+['-o',LR+'/.lake/build/lib/lean/'+m.replace('.','/')+'.olean','-i',LR+'/.lake/build/lib/lean/'+m.replace('.','/')+'.ilean',r['source']]
  ok=q['module']==m and q['command']==command and q['cwd']==LR and type(q['exit_code']) is int and q['exit_code']==0 and q['stable'] is True and q['all_six_artifacts'] is True and q['source_and_imports_before']==q['source_and_imports_after']==inputs and q['artifacts']==outputs and q['log_sha256']==sha(log) and q['compilerDistribution']=={'release':'v4.36.0','lean_binary_sha256':COMP} and q['packageOptions']==r['packageOptions']==[] and q['packageConfiguration']==r['packageConfiguration']=={} and sha(qb)==raw_inventory['files']['build/receipts/'+m+'.json']['sha256']
  normal_memory=10000 if m in memory_scoped or m in set(scope['targets']) or m in {'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision','JainFirst.Floer.Cards.TorusAlgebraBaseChange','JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives','JainFirst.Floer.V4.PairExistence.StationaryStripTrace'} else 6144 if m=='JainFirst.DiscRotatingFredholm' else 4096
  ok &= memory==(10000 if 'memoryRetry' in q else normal_memory)
  cert=None
  if m in admission['forced_source_certificate_modules']:
   cert=certificate(m);certs[m]=cert;sr=q['sourceReplay'];ok &= sr['kind']=='fresh-compiler' and sr['before']==sr['after']==cert==base_admission['modules'][m]['certificate']
  if 'memoryRetry' in q:
   retry=q['memoryRetry'];ok &= retry['schema']=='gexahedron.lean-memory-retry/v1' and retry['retry_number']==1 and retry['baseline_memory_mib']==4096 and retry['retry_memory_mib']==10000
   for kind in ['receipt','log']:
    bb=base64.b64decode(retry['failed_'+kind+'_b64'],validate=True);path=retry['history'][kind]['path'];ok &= sha(bb)==retry['failed_'+kind+'_sha256']==frozen[path]==raw_inventory['files'][path[len(BASE)+1:]]['sha256'];retry_files[path]=sha(bb)
  expected_row={'receipt_sha256':sha(qb),'log_sha256':sha(log),'source_sha256':r['source_sha256'],'certificate':cert,'origin':'authenticated-original','memory_mib':memory,'valid':True};ok &= admission['modules'][m]==expected_row and all(base_admission['modules'][m][k]==expected_row[k] for k in ['receipt_sha256','log_sha256','source_sha256','certificate','valid'])
  if not ok:receipts_bad.append(m)
 check('all 3332 ORIGINAL receipt/log/source/options/import/output chains and 40 recursive certificates independently revalidated',not receipts_bad and len(certs)==40,{'badModules':receipts_bad,'certificates':len(certs),'memoryRecipes':dict(memory_counts),'preservedRetryFiles':len(retry_files)})
 # Fresh consumer inputs must refer either to an earlier owned result, qualified borrowed output, official external, or the same pinned runtime.
 require(set(inherited['owned_roots'])==OWN and inherited['inputs_stable'] is True and len(inherited['borrowed'])==19992,'private borrowed namespace');runpath=js(E/'consumer/latest.json')['run'];strictroot=runpath+'/strict';namespace={}
 for p,row in inherited['borrowed'].items():require(row['source'] in admission['project_namespace_files'] and row['sha256']==compiled[row['source']] and p==strictroot+'/'+row['source'][len(LR+'/.lake/build/lib/lean/'):],'borrowed namespace');namespace[p]=row['sha256']
 produced={};fresh_links=[];runtime={};extra_bookkeeping={};record_order=[]
 for rec in records:
  m=rec['module'];require(m not in record_order and m in OWN,'fresh module scope');command=[TC+'/bin/lean','-DwarningAsError=true','-j1','-M10000','-o',strictroot+'/'+m.replace('.','/')+'.olean','-i',strictroot+'/'+m.replace('.','/')+'.ilean',LR+'/'+paths[m]]
  require(rec['command']==rec['compiler_command']==command and rec['exit_code']==0 and rec['inputs_stable'] is True and rec['compiler_sha256']==COMP and rec['source_sha256']==dag[m]['source_sha256'] and rec['status']=='passed','fresh invocation '+m)
  outputs=rec['outputs_sha256'];require(set(outputs)=={'strict/'+m.replace('.','/')+part for part in PARTS},'fresh six companion scope '+m)
  for p,h in outputs.items():require(sha((E/'run'/p).read_bytes())==h,'fresh output bytes '+p);produced[runpath+'/'+p]=h
  require(sha((E/'run/logs'/(m+'.log')).read_bytes())==rec['log_sha256'],'fresh log '+m)
  for p,h in rec['imports_sha256'].items():
   if p in produced:
    require(not p.startswith(strictroot+'/'+m.replace('.','/')) and produced[p]==h,'owned self/stale import');fresh_links.append((m,p,h))
   elif p in namespace:require(namespace[p]==h,'borrowed direct import')
   elif p in compiled:require(compiled[p]==h,'official direct import')
   elif p.startswith(TC+'/'):require(frozen[p]==h,'pinned runtime direct import');runtime[p]=h
   else:extra_bookkeeping[p]=h
  for d in dag[m]['imports']:
   if d in OWN:require(d in record_order,'owned import not compiled first '+d)
  record_order.append(m)
 sample=js(P/'independent-bookkeeping-byte-samples.json')['samples'];require(set(extra_bookkeeping)==set(sample),'unexpected direct artifact role')
 for p,h in extra_bookkeeping.items():bb=base64.b64decode(sample[p]['base64'],validate=True);require(sha(bb)==h==sample[p]['sha256'] and len(bb)==sample[p]['bytes'],'additional bookkeeping bytes')
 base_runtime={}
 for prior in js(B/'run/strict-results.json')['records']:
  for p,h in prior['imports_sha256'].items():
   if p.startswith(TC+'/'):require(p not in base_runtime or base_runtime[p]==h,'conflicting base runtime');base_runtime[p]=h
 require(all(base_runtime.get(p)==h for p,h in runtime.items()),'pinned runtime differs from original accepted producer')
 check('all six actual strict commands/36 output bytes/logs and fresh-owned import topology verified',set(record_order)==OWN and len(records)==6 and len(produced)==36 and len(fresh_links)==60 and len(extra_bookkeeping)==7 and summary['exit_code']==0 and summary['status']=='strict-roots-passed-review-required',{'compileOrder':record_order,'freshOwnedImportLinks':len(fresh_links),'runtimeFiles':len(runtime),'nonsemanticWildcardBookkeeping':len(extra_bookkeeping),'auditFreshOwnerLinks':sum(m==PREFIX+'Audit' for m,p,h in fresh_links)})
 # Parse actual emitted data independently of the shipped transcript verifier.
 rawlog=(E/'run/logs'/(PREFIX+'Audit.log')).read_text();events=collections.defaultdict(list)
 for line in rawlog.splitlines():
  match=re.fullmatch(r'TRINE_INDEX_TWO_BREAKING_(PUBLIC|AXIOMS|ORIGIN|TOTAL) (.*)',line);require(match is not None,'unaccounted audit output line');events[match[1]].append(loads(match[2]))
 public=events['PUBLIC'];axioms=events['AXIOMS'];origins=events['ORIGIN'];totals=events['TOTAL'];allowed={'propext','Classical.choice','Quot.sound'};audit_source=original[paths[PREFIX+'Audit']][2].decode();block=audit_source.split('let required :',1)[1].split('unless owners.size',1)[0];required_rows=re.findall(r'\(`([^,]+),\s*`([^,]+),\s*"([^"]+)"\)',block);decls={a['name']:a for a in axioms};pubs={a['name']:a for a in public};sourceheads={n:(m,k) for n,m,k in required_rows};owners=OWN-{PREFIX+'Audit'}
 require(len(required_rows)==len(sourceheads)==19 and len(decls)==len(axioms)==121 and len(pubs)==len(public)==19 and len(origins)==5 and len(totals)==1,'audit cardinality')
 for name,(owner,kind) in sourceheads.items():
  q=pubs[name];d=decls[name];require((q['module'],q['kind'])==(owner,kind) and q['type_fingerprint']==d['type_fingerprint'] and not d['private'] and d['exported'] and d['required_public'] and d['kind']==kind,'required public origin/kind/type '+name)
 require(all(set(a['axioms'])<=allowed and a['module'] in owners for a in axioms),'unexpected recursive axiom/owner')
 for row in origins:
  subset=[a for a in axioms if a['module']==row['module']];require(row['declarations']==len(subset) and row['private']==sum(a['private'] for a in subset) and row['exported']==sum(a['exported'] for a in subset) and set(row['distinct_axioms'])==set().union(*(set(a['axioms']) for a in subset)),'origin count/union')
 total=totals[0];check('ACTUAL exhaustive origin/private/public/kind/closed-type/recursive-axiom transcript reconciled to source guards',total['declarations']==121 and total['private']==16 and total['exported']==105 and total['required_public']==19 and total['required_theorems']==15 and total['required_definitions']==1 and total['required_inductives']==3 and set(total['allowed_axioms'])==set(total['distinct_axioms'])==allowed and sum(a['private'] for a in axioms)==16,{'actualOrigins':len(origins),'actualDeclarations':121,'private':16,'publicHeads':19,'recursiveAxioms':sorted(allowed),'prettyTypeViewsWithEllipsis':sum('…' in q['type'] or '⋯' in q['type'] for q in public)})
 law_path='docs/research/native-proof-simplification-round2-20261210/agents/relative-law-referee/independent-acceptance.json';law_bytes=(R/law_path).read_bytes();law=loads(law_bytes);authority=blobs('26c3ec3effb25e564baaa902f09cf9de01ff4a90',[law_path])[law_path]
 law_checks={p:sha((R/law_path).parent.joinpath(p).read_bytes())==h for p,h in law['verificationFiles'].items()}
 advanced={line.split('\t',1)[1]:line.split('\t',1)[0].split()[2] for line in git('ls-tree','-r','26c3ec3effb25e564baaa902f09cf9de01ff4a90').decode().splitlines()};delta_bad=[m for m in deps if advanced.get(paths[m])!=original[paths[m]][1]]
 check('PR185 explicit initial-law HOLD released by frozen independent actual acceptance; additive unimported main delta bound',sha(law_bytes)==authority[0]=='0e25d509a55fd04b6370cfd8c5ff0fed96cef4e75c19c5820f88cf98074b8526' and law['decision']=='ACCEPTED_ORIGINAL_INITIAL_SELECTION_CONTRACT_AND_ACTUAL_SCOPED_LINUX_EVIDENCE' and law['mainCompatibilityCommit']==MAIN and all(law_checks.values()) and not delta_bad and all(advanced[p]==original[p][1] for p in CONFIGS) and 'JainFirst.Unconditional.InitialRelativeChainLaw.Audit' not in dag,{'acceptanceSha256':sha(law_bytes),'reviewRun':law['run'],'reviewAttempt':law['attempt'],'reviewJob':law['job'],'reviewChecksBound':len(law_checks),'compatibleMain':'26c3ec3effb25e564baaa902f09cf9de01ff4a90','changedInheritedModules':delta_bad,'newAuditNotImportedByThisProof':True,'claimBoundary':law['claimBoundary']})
 facts['initialLaw185']={'status':'RELEASED','independentAcceptanceSha256':sha(law_bytes),'mainDelta':'26c3ec3effb25e564baaa902f09cf9de01ff4a90','scope':'One original initial selection with all same returned witnesses, not an arbitrary preselected packet; no imported source/config change'}
 facts.update({'completed':True,'sourceClosure':{'qualifiedInheritedProject':3332,'freshOwnedProject':6,'external':8292},'ownedSourceHashes':manifest['source_sha256'],'certificateHashes':{m:q['sha256'] for m,q in certs.items()},'freshOutputAndImportRoles':'All owned consumers, including Audit, load preceding fresh owned companions; none is restored in borrowed namespace. Seven wildcard .hash/.trace records are bookkeeping, not a mathematical premise.','conditionalContractSourceReview':'Same supplied sigma/c/p and RetainedInput: source energy derived from relative law; positivity and exact index sum give 1<=N<=2; returned levels retain original maps/ends/energy/classes, same centers/subsequence and original weight; no concentration-free or residual control conclusion assumed beyond explicitly supplied hSmall/hZ inputs.'});save();print(json.dumps({'artifact_pass':True,'checks':len(checks),'decision':'PASS_ACTUAL_ARTIFACT_AND_ORIGINAL_CONTRACT','initialLaw':'RELEASED_BY_FROZEN_INDEPENDENT_ACCEPTANCE'}))
except BaseException as exc:
 facts['fatal']={'type':type(exc).__name__,'message':str(exc)};save();print(json.dumps({'artifact_pass':False,'fatal':facts['fatal'],'checks':len(checks)}));raise
