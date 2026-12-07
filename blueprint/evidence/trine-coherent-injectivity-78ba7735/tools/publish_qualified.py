#!/usr/bin/env python3
"""Apply the Root-approved two-action PR34 publication in its isolated checkout."""
import base64,collections,copy,hashlib,io,json,lzma,pathlib,re,shutil,subprocess,zipfile
ROOT=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/jain-pr34-publication-20261207/unit-vector-flows-lean')
CANON=pathlib.Path('/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1')
BASE='f3407dc10bed3752031f2597d5a086facb45fb56'
REVIEWED_MAIN='55af71be04b820333c47a8c10f0c72a66b7f269b'
PROOF='78ba7735e7ef72d5437bfd1da2a2e3970e44155a'
HELPER='163bc28b566721ed9d03d46906a924e4939e4b65'
ACTION='gluing-uniqueness--trine-injectivity';DERIVED='gluing-uniqueness--trine-local-fullness';IDS={ACTION,DERIVED}
STEM='trine-coherent-injectivity-78ba7735';PACK=ROOT/'blueprint/evidence'/STEM
HIST=ROOT/'blueprint/atomic/history'/(STEM+'-before')
REVIEWROOT=CANON/'research/agents/draft_pr_resume_20261207'
GATES=[('artifact','pr34_review/provenance/pr34-artifact-qualification.json','38d8e50dc129e91c99fb8c7b8df76595dae8e59417457528459ea93b5780fdad'),('math','pr34_review/math/referee-verdict.json','724b1e257bb50b1a8ee436bb23a7f72952d799c87cab8a9a3d41b55b4c61fc55'),('derived','derived_local_fullness/pr34/verdict.json','da1f472e1e703c76ae9fd67c4905e4656c996f97d2853083117809d68d303245')]
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def dump(p,d):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def need(ok,msg):
 if not ok:raise RuntimeError(msg)
def git(*args):return subprocess.check_output(['git','-C',str(ROOT),*args],text=True).strip()
def nodehash(n):return sha(json.dumps({k:v for k,v in n.items() if k not in {'sources','mathReferences','mathContext','mathReferenceNote'}},ensure_ascii=False,sort_keys=True).encode())
need(git('rev-parse','main')==BASE,'Current main moved; sync and requalify the publication epoch first')
need(git('merge-base','--is-ancestor',PROOF,'HEAD')=='','Proof is not retained')
need(git('merge-base','--is-ancestor',BASE,'HEAD')=='','Current main is not retained')
need(not PACK.exists() and not HIST.exists(),'Refuse an earlier publication packet')
gates={}
for role,rel,h in GATES:
 p=REVIEWROOT/rel;b=p.read_bytes();need(sha(b)==h,'Independent gate hash differs: '+role);gates[role]=json.loads(b)
need(gates['artifact']['status']=='qualified-compiler-evidence' and not gates['artifact']['errors'],'Full compiler/artifact qualification is not terminal success')
need(gates['artifact']['provider']['source']==PROOF and gates['artifact']['providerJob']['conclusion']=='success','Wrong qualified producer')
need(gates['math']['mathematicalScopeAccepted'] and not gates['math']['narrowerSubstituteAccepted'] and gates['math']['proofCommit']==PROOF,'Original injectivity contract not accepted')
need(gates['derived']['verdict']=='PASS' and gates['derived']['wholeOriginalContractAccepted'] and not gates['derived']['narrowerSubstituteAccepted'] and gates['derived']['injectivityProof']==PROOF,'Original derived fullness contract not accepted')
raw=pathlib.Path(gates['artifact']['archive']).read_bytes();need(len(raw)==27454135 and sha(raw)=='478d47203d47fe39c06f12bfb4bdf01f2523b00f6b89040af560c1c305be8232','Qualified evidence ZIP bytes differ')
z=zipfile.ZipFile(io.BytesIO(raw));members=[i for i in z.infolist() if not i.is_dir()];need(len({i.filename for i in members})==len(members),'Duplicate ZIP member')
manifest=json.loads(z.read('manifest.json'));need(manifest['candidate_complete'] is True and manifest['source_commit']==PROOF,'Not the complete successful proof candidate')
need({i.filename for i in members}==set(manifest['files'])|{'manifest.json'},'Evidence member set differs')
for i in members:
 p=pathlib.PurePosixPath(i.filename);need(not p.is_absolute() and '..' not in p.parts and '\\' not in i.filename,'Unsafe durable member');b=z.read(i.filename)
 if i.filename!='manifest.json':need({'bytes':len(b),'sha256':sha(b)}==manifest['files'][i.filename],'Bad signed member '+i.filename)
spec=json.loads(z.read('helpers/expected-sources.json'));need(len(spec['targets'])==8,'Wrong fresh root scope')
closure=json.loads(z.read('current-closure.json'));project={m:n for m,n in closure.items() if n['root']=='/workspace/scratch/33b22a72589c/unit-vector-flows-lean'}
epoch={}
for m,n in project.items():
 q=json.loads(z.read('receipts/'+m+'.json'));rel=str(pathlib.PurePosixPath(n['source']).relative_to('/workspace/scratch/33b22a72589c/unit-vector-flows-lean'));expected=q['source_and_imports_after'][n['source']];p=ROOT/rel;need(p.is_file() and sha(p.read_bytes())==expected,'Consumed source epoch changed: '+rel);epoch[rel]=expected
for rel,h in spec['configuration_files'].items():need(sha((ROOT/rel).read_bytes())==h,'Compiler configuration changed: '+rel);epoch[rel]=h
need(len(project)==2116 and len(epoch)==2119,'Consumed source/configuration scope differs')
# Preserve both original records before any update. No builder has run yet.
mp=ROOT/'blueprint/milestones.json';cp=ROOT/'blueprint/atomic/catalogue.json';ap=ROOT/'blueprint/evidence/complete-source-audit.json'
md=read(mp);cd=read(cp);ad=read(ap);beforeM=copy.deepcopy(md);beforeC=copy.deepcopy(cd);beforeA=copy.deepcopy(ad)
mn={n['id']:n for n in md['nodes']};cn={n['id']:n for n in cd['nodes']}
need(mn[ACTION]['status']=='open' and mn[DERIVED]['status']=='conditional','The publication actions changed')
need(all(mn[i]==cn[i] for i in IDS),'Live/catalogue action mismatch')
need(all(mn[d]['status']=='proved' for d in mn[ACTION]['needs']),'An injectivity prerequisite is not Formalized')
need({d for d in mn[DERIVED]['needs'] if mn[d]['status']!='proved'}=={ACTION},'Unexpected unfinished derived prerequisite')
protected=['blueprint/frozen.json','blueprint/frozen_layout.json','blueprint/frozen.lock.json','blueprint/layout_areas.json','blueprint/math-references.json','blueprint/template.html']
protected_before={p:sha((ROOT/p).read_bytes()) for p in protected}
need(subprocess.check_output(['git','-C',str(ROOT),'show',REVIEWED_MAIN+':blueprint/math-references.json'])==(ROOT/'blueprint/math-references.json').read_bytes(),'55af manuscript reference maintenance differs')
HIST.mkdir(parents=True);dump(HIST/'node-records.json',{'baseMain':BASE,'nodes':{i:mn[i] for i in sorted(IDS)}});dump(HIST/'source-review-records.json',{'baseMain':BASE,'activeContracts':{i:ad['activeContracts'][i] for i in sorted(IDS)}})
PACK.mkdir(parents=True);(PACK/'readable').mkdir()
# Keep every signed evidence member, including all 48 owned binary outputs, in a
# lossless text-record bundle. Readable aliases retain raw text bytes.
records={};streamhash=hashlib.sha256();streambytes=0
with lzma.open(PACK/'producer-records.jsonl.xz','wb',format=lzma.FORMAT_XZ,preset=6) as out:
 for i in sorted(members,key=lambda q:q.filename):
  b=z.read(i.filename);line=(json.dumps({'path':i.filename,'base64':base64.b64encode(b).decode()},separators=(',',':'))+'\n').encode();out.write(line);streamhash.update(line);streambytes+=len(line);records[i.filename]={'bytes':len(b),'sha256':sha(b)}
readable=set(['manifest.json','helpers/expected-sources.json','helpers/targets.txt','helpers/workflow.yml','trine-injectivity-acceptance-candidate.json','audit-summary.json','current-closure.json','exact-import-closure.json','transitive-source-replay-policy.json','replay-status.json','ci-prepare.json','checkpoint-adoption.json','ci-cache-pin.json','ci-console.log','ci-bootstrap/provenance.json'])
readable.update(i.filename for i in members if i.filename.startswith(('proof-source/','helpers/')))
for m in spec['targets']:readable.update(['receipts/'+m+'.json','logs/'+m+'.log'])
alias={}
for name in sorted(readable & records.keys()):
 dest='readable/'+name+('.txt' if name.endswith(('.lean','.py')) else '');p=PACK/dest;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(z.read(name));alias[name]=dest
# Preserve all review bytes, with text aliases for source snapshots.
review_files={}
for prefix,source in [('artifact',REVIEWROOT/'pr34_review/provenance'),('math',REVIEWROOT/'pr34_review/math'),('derived-fullness',REVIEWROOT/'derived_local_fullness/pr34')]:
 for p in sorted(source.rglob('*')):
  if not p.is_file():continue
  rel=str(p.relative_to(source));dest='qualification/'+prefix+'/'+rel+('.txt' if p.suffix=='.lean' else '');q=PACK/dest;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(p.read_bytes());review_files[prefix+'/'+rel]={'durablePath':dest,'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())}
dump(PACK/'source-epoch.json',{'proofSource':PROOF,'baseMain':BASE,'publicationParent':git('rev-parse','HEAD'),'projectSources':2116,'rootConfigurations':3,'unchanged':True,'files':epoch})
progress=read(pathlib.Path('/private/tmp/jain-draft-resume-pr34-20261207/pr33-receiver-proposal/ci-progress.json'));dump(PACK/'checkpoint-handoff.json',progress)
# Preserve the old accepted derived-kernel packet identity rather than claiming a
# new fullness compiler pass.
old_fullness=ROOT/'blueprint/evidence/native-coherent-local-fullness.json';dump(PACK/'derived-kernel-reuse.json',{'evidence':'evidence/native-coherent-local-fullness.json','sha256':sha(old_fullness.read_bytes()),'proofSourceCommit':read(old_fullness)['proofSourceCommit'],'sourceFiles':read(old_fullness)['sourceSha256'],'freshFullnessCompilerRun':False,'qualification':'qualification/derived-fullness/verdict.json'})
durable_files={str(p.relative_to(PACK)):{'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())} for p in sorted(PACK.rglob('*')) if p.is_file()}
index={'schema':'trine-injectivity-durable-evidence/v1','status':'qualified-producer-and-independent-reviews','proofSource':PROOF,'helper':HELPER,'run':47829441320,'attempt':1,'job':146664147139,'artifact':{'id':16065990343,'bytes':len(raw),'sha256':sha(raw),'manifestSha256':sha(z.read('manifest.json'))},'bundle':{'path':'producer-records.jsonl.xz','records':len(records),'jsonlBytes':streambytes,'jsonlSha256':streamhash.hexdigest(),'allOriginalFilesIncluded':True,'ownedPhysicalOutputsIncluded':48},'originalFiles':records,'readableAliases':alias,'independentReviewFiles':review_files,'files':durable_files,'fileInventoryScope':'Every producer/review durable file except index.json and the later publication postflight. All signed evidence bytes are preserved losslessly; original ZIP container bytes are identified rather than reproduced.','trustBoundary':gates['artifact']['limits']};dump(PACK/'index.json',index)
# Explicit dual-action transaction: no statement, hypothesis, witness, edge or
# visual metadata changes. Store value proved corresponds to UI Formalized.
primary=copy.deepcopy(mn[ACTION]);primary['status']='proved';primary['files']=['JainFirst/Pairwise/NativeTrineCoherentInjectivity.lean','JainFirst/Pairwise/NativeTrineCoherentInjectivityAudit.lean'];primary['evidence']='For the same original coherent local-S family C, finite-window separation and full-exterior C0 control first localize any identifying translation. The two retained physical phases then force equality of both original necks; the calibrated quotient neck readout is constructed. One common later ray covers the complete original finite carrier with the original datum, positive weight, full chords, offsets, inverses, phase slices and literal native recoveries unchanged. Exact fresh source 78ba7735e7ef72d5437bfd1da2a2e3970e44155a passed eight strict roots, 48 owned outputs and the exhaustive seven-origin/120-declaration/86-private/26-public-head Std3 audit. Independent full original-contract, complete provider/source/import/artifact qualification and durable raw records: evidence/trine-coherent-injectivity.json.'
derived=copy.deepcopy(mn[DERIVED]);derived['status']='proved';derived.pop('conditionalOn',None);old='Conditional exactly on the linked prerequisites still unfinished at publication and listed in conditionalOn.';need(old in derived['evidence'],'Original derived evidence changed');derived['evidence']=derived['evidence'].replace(old,'All linked inputs are now Formalized. The independently reviewed original whole local-fullness conclusion uses the same C and retained cap, with its one existential injective ray restricted past the original class and nonstationarity thresholds; the exact spatial index-two/native coordinate/IVT assembly is recorded in evidence/trine-coherent-injectivity-78ba7735/qualification/derived-fullness/verdict.json.')
changes={ACTION:primary,DERIVED:derived}
immutable=['id','title','statement','assumptions','needs','group','paper','paperLabel','legacyId']
for i,new in changes.items():
 for k in immutable:need(new.get(k)==mn[i].get(k),'Mathematical contract changed '+i+'/'+k)
for d in [md,cd]:
 for j,n in enumerate(d['nodes']):
  if n['id'] in changes:d['nodes'][j]=copy.deepcopy(changes[n['id']])
evidence={'date':'2026-12-07','action':ACTION,'derivedInputDischarge':DERIVED,'proofSourceCommit':PROOF,'helperCommit':HELPER,'workflowCommit':'79c291a8395b7a1013798f9a93b72514147f8ac5','compilerRun':47829441320,'runAttempt':1,'jobId':146664147139,'providerArtifact':{'id':16065990343,'bytes':len(raw),'sha256':sha(raw)},'validation':{'freshStrictRoots':8,'actualOwnedOutputParts':48,'origins':7,'originatingDeclarations':120,'privateDeclarations':86,'requiredPublicHeads':26,'requiredTheorems':25,'requiredDefinitions':1,'recursiveSourceCertificates':33,'sourceClosureModules':10390,'consumedProjectSources':2116,'rootConfigurations':3,'newRootBuilds':8,'cachedModuleReuses':10382,'allowedRecursiveAxioms':['Classical.choice','Quot.sound','propext']},'durableEvidence':'evidence/'+STEM+'/index.json','durableIndexSha256':sha((PACK/'index.json').read_bytes()),'originalContractReview':{'path':'evidence/'+STEM+'/qualification/math/referee-verdict.json','sha256':GATES[1][2]},'independentArtifactQualification':{'path':'evidence/'+STEM+'/qualification/artifact/pr34-artifact-qualification.json','sha256':GATES[0][2]},'independentDerivedFullnessReview':{'path':'evidence/'+STEM+'/qualification/derived-fullness/verdict.json','sha256':GATES[2][2]},'originalRecords':'atomic/history/'+STEM+'-before/node-records.json','publicationChecks':'evidence/'+STEM+'/publication-checks.json','existingFullnessKernelEvidence':'evidence/native-coherent-local-fullness.json','boundary':gates['artifact']['limits']};ep=ROOT/'blueprint/evidence/trine-coherent-injectivity.json';dump(ep,evidence)
cd['sourceEvidence']['trineCoherentInjectivity78ba7735']={'date':'2026-12-07','evidence':'evidence/trine-coherent-injectivity.json','evidenceSha256':sha(ep.read_bytes()),'actions':[ACTION],'current':True,'records':[{'path':p,'sourceSha256':h,'activeSupport':[ACTION]} for p,h in spec['files'].items()]}
key='nativeTrineCoherentInjectivity34';ad[key]=evidence
for i,n in changes.items():
 review=ad['activeContracts'][i];review['nodeSha256']=nodehash(n)
 if key not in review['reviewBasis']:review['reviewBasis'].append(key)
# Replace the obsolete interface-only source checks with the independently read
# implementation/audit bindings. All former checks are archived above.
ad['activeContracts'][ACTION]['sourceChecks']=[{'path':p,'sourceSha256':h,'declaration':('run_cmd exhaustive seven-origin/26-head actual-origin recursive axiom audit' if p.endswith('Audit.lean') else ', '.join(spec['audits'][0]['required_heads'][p[:-5].replace('/','.')])), 'materialHypotheses':'Same original coherent local-S family, datum, positive weight, full carrier, phases, offsets, inverses and native recoveries; hypotheses and whole statement accepted by the independent original-contract review.', 'role':('audit' if p.endswith('Audit.lean') else 'proof')} for p,h in spec['files'].items()]
for p,h in spec['files'].items():
 if p in ad['sourceSha256']:need(ad['sourceSha256'][p]==h,'Reviewed source fingerprint drift '+p)
 ad['sourceSha256'][p]=h
ad['statusCounts']=dict(collections.Counter(n['status'] for n in md['nodes']));ad['activeNodeCount']=len(md['nodes']);ad['activeEdgeCount']=sum(len(n['needs']) for n in md['nodes'])
for before,after in [(beforeM,md),(beforeC,cd)]:
 oldmap={n['id']:n for n in before['nodes']};newmap={n['id']:n for n in after['nodes']};need(oldmap.keys()==newmap.keys(),'Node set changed');need({i for i in oldmap if oldmap[i]!=newmap[i]}==IDS,'An unrelated action changed')
# Update only this completed lane's coordination paragraph; peers remain exact.
co=ROOT/'blueprint/coordination.md';cob=co.read_text();pat=r'^Active Codex coherent local-S neck-injectivity lane[^\n]*';matches=re.findall(pat,cob,re.M);need(len(matches)==1,'Own coordination claim changed');dump(HIST/'coordination-claim.json',{'original':matches[0]});replacement='Completed coherent local-S neck-injectivity lane (PR #34; original session 60ff, claim RELEASED): gluing-uniqueness--trine-injectivity is Formalized after proof '+PROOF+', fresh eight-root run 47829441320, the seven-origin/120-declaration/86-private/26-public-head Std3 audit and separate original-contract/provider-artifact acceptance. The independent same-C/cap/threshold review discharges only gluing-uniqueness--trine-local-fullness in the same atomic publication. All original statements, hypotheses, prerequisite arrows and frozen positions are unchanged. Durable evidence: evidence/trine-coherent-injectivity.json. Checkpoint: https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47829441320/artifacts/16064568264 (attempt 1, source '+PROOF+'); no remaining failing owned root. Other owners, ordinary fullness and collars are unchanged.';conew=cob.replace(matches[0],replacement);need(conew.replace(replacement,matches[0])==cob,'Peer coordination changed')
dump(cp,cd);dump(mp,md);dump(ap,ad);co.write_text(conew)
dump(PACK/'publication-inputs.json',{'baseMain':BASE,'publicationParent':git('rev-parse','HEAD'),'originalRecords':str(HIST.relative_to(ROOT)),'changedActions':sorted(IDS),'protectedFiles':protected_before,'oldMilestonesSha256':sha(json.dumps(beforeM,ensure_ascii=False,indent=2).encode()),'contractFieldsUnchanged':immutable,'rootApproval':'Root explicitly approved actual apply/build/normal PR34-only publication after all three independently hashed terminal gates passed. No main merge or ready transition is authorized here.'})
print(json.dumps({'appliedActions':sorted(IDS),'nodes':len(md['nodes']),'edges':sum(len(n['needs']) for n in md['nodes']),'statusCounts':ad['statusCounts'],'durableRecords':len(records),'bundleBytes':(PACK/'producer-records.jsonl.xz').stat().st_size,'sourceEpochUnchanged':True},indent=2))
