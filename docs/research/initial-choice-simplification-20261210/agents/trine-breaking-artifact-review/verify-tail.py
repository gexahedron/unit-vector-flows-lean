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
 (OUT/'verification-tail.json').write_text(json.dumps({'schema':'independent-pr162-actual-evidence-review/v1','source':S,'workflow':W,'currentMain':MAIN,'authorHead':HEAD,'checks':checks,'facts':facts,'artifact_pass':facts.get('completed') is True and 'fatal' not in facts and all(x['pass'] for x in checks),'initialLaw185':facts.get('initialLaw185','HOLD: separate authoritative prerequisite verdict not yet received; no active promotion')},ensure_ascii=False,indent=2)+'\n')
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

prior_bytes=(OUT/'primary-data-verification.json').read_bytes();prior=loads(prior_bytes);require(len(prior['checks'])==12 and all(x['pass'] for x in prior['checks']),'prior actual data checks incomplete');checks=list(prior['checks']);facts={'priorDataVerifierSha256':sha((OUT/'verify.py').read_bytes()),'priorDataVerificationSha256':sha(prior_bytes),'priorDiagnosticResolved':'prepare frozen-input inventory does not include runtime Init.ilean; tail binds all seven runtime companions to actual accepted base fresh-compiler input receipts instead. No original data check bypassed.'}
manifest=js(E/'manifest.json');dag=js(E/'qualification/current-source-dag.json');admission=js(E/'qualification/admission.json');frozen=js(E/'qualification/frozen-inputs.json');records=js(E/'run/strict-results.json')['records'];inherited=js(E/'run/strict-inherited.json');summary=js(E/'run/summary.json');project={m for m,r in dag.items() if r['root']==LR};deps=project-OWN;external=set(dag)-project;paths={m:m.replace('.','/')+'.lean' for m in project}
require(filehash(P/'provider.zip')=='e9497350dcd4d5e7c309369fbd8c7d30c6e9fff0bbcb3f6211f3b0f9f20e63b4' and filehash(OLD/'raw-export-provider.zip')=='47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544' and filehash(OLD/'provider.zip')=='00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d','prior authenticated archive inputs changed')
for name,row in manifest['files'].items():require(filehash(E/name)==row['sha256'] and (E/name).stat().st_size==row['bytes'],'retained current payload changed '+name)
source_tree={line.split('\t',1)[1]:line.split('\t',1)[0].split()[2] for line in git('ls-tree','-r',S).decode().splitlines()};original=blobs(S,[paths[m] for m in OWN]+CONFIGS)
for m in deps:original[paths[m]]=(dag[m]['source_sha256'],source_tree[paths[m]],b'')
with zipfile.ZipFile(OLD/'raw-export-provider.zip') as z:raw_inventory=loads(z.read('inventory.json'))
with zipfile.ZipFile(OLD/'provider.zip') as z:official=loads(z.read('ci-bootstrap/external-artifacts.json'))
compiled={}
for m in deps:
 for part in PARTS:
  p='unit-vector-flows-lean/.lake/build/lib/lean/'+m.replace('.','/')+part;compiled[BASE+'/'+p]=raw_inventory['files'][p]['sha256']
for m in external:
 for part in PARTS:
  item=official[m]['artifacts'][part];compiled[item['path']]=item['sha256']
require(len(compiled)==69744 and all(frozen.get(p)==h for p,h in compiled.items()),'qualified compiled inventory changed')
certs={m:admission['modules'][m]['certificate'] for m in admission['forced_source_certificate_modules']}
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
  elif p.startswith(TC+'/'):runtime[p]=h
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
