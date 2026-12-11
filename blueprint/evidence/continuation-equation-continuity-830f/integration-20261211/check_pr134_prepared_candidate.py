import collections,hashlib,json,pathlib,subprocess,xml.etree.ElementTree as ET
OUT=pathlib.Path('/private/tmp/jain-merge-goal-20261211/contract')
WORK=pathlib.Path('/private/tmp/jain-pr134-integration-20261211')
BASE='bb4df67c3a8c4d4aa726b09c281c45eec1db7e19'
PROOF='ce64be11f681e2d7f4a14d503af8c8fc723df174'
TARGET='continuation-maps--breaking-equation-continuity'
git=lambda *a:subprocess.check_output(['git',*a],cwd=WORK)
sha=lambda b:hashlib.sha256(b).hexdigest()
canon=lambda v:json.dumps(v,ensure_ascii=False,sort_keys=True).encode()
read=lambda p:(WORK/p).read_bytes()
old=lambda p:git('show',BASE+':'+p)
load=lambda b:json.loads(b)
node_list=lambda v:v if isinstance(v,list) else v['nodes']
before=load(old('blueprint/milestones.json'));after=load(read('blueprint/milestones.json'))
a={x['id']:x for x in node_list(before)};b={x['id']:x for x in node_list(after)}
assert set(a)==set(b);changes=[k for k in a if a[k]!=b[k]];assert changes==[TARGET]
fields=[k for k in set(a[TARGET])|set(b[TARGET]) if a[TARGET].get(k)!=b[TARGET].get(k)]
assert set(fields)=={'status','files','evidence'}
assert a[TARGET]['status']=='open' and b[TARGET]['status']=='proved'
assert a[TARGET]['needs']==b[TARGET]['needs'] and all(b[x]['status']=='proved' for x in b[TARGET]['needs'])
archived=load(read('blueprint/evidence/continuation-equation-continuity-830f/integration-20261211/before-action.json'))
assert archived['base']==BASE and archived['node']==a[TARGET]
edges=lambda ix:sorted((s,x['id']) for x in ix.values() for s in x.get('needs',[]))
assert edges(a)==edges(b) and len(edges(a))==1654
catalogue_before=load(old('blueprint/atomic/catalogue.json'));catalogue_after=load(read('blueprint/atomic/catalogue.json'))
ca={x['id']:x for x in catalogue_before['nodes']};cb={x['id']:x for x in catalogue_after['nodes']}
assert set(ca)==set(cb) and [k for k in ca if ca[k]!=cb[k]]==[TARGET]
assert cb[TARGET]==b[TARGET]
audit=load(read('blueprint/evidence/complete-source-audit.json'));audit_before=load(old('blueprint/evidence/complete-source-audit.json'))
assert audit['activeContracts'][TARGET]['nodeSha256']==sha(canon(b[TARGET]))
assert [k for k in set(audit_before['activeContracts'])|set(audit['activeContracts']) if audit_before['activeContracts'].get(k)!=audit['activeContracts'].get(k)]==[TARGET]
review_path='blueprint/evidence/continuation-equation-continuity-830f/integration-20261211/current-contract-review.md'
assert read(review_path)==(OUT/'pr134-current-original-contract-review.md').read_bytes()
assert audit['reviewFiles'][review_path.removeprefix('blueprint/')]==sha(read(review_path))
closure=load((OUT/'pr134-current-main-source-closure.json').read_bytes())['acceptedProofHead'];source_mismatches=[]
for m,r in closure.items():
 if sha(read(r['path']))!=r['sha256']:source_mismatches.append(r['path'])
assert len(closure)==3144 and not source_mismatches
source_inventory={m:r['sha256'] for m,r in closure.items()};assert sha(json.dumps(source_inventory,sort_keys=True,separators=(',',':')).encode())=='43df8baba17a90f3877a8e6ce8d5b4f31d02e9a90ef46dff7f38b552d6ba523f'
manifest_path='ci/lean/contributions/continuation-equation-continuity-20261209-830f.json';manifest=load(read(manifest_path));owned=manifest['roots']+manifest['audits'];assert len(owned)==57
for m in owned:
 p=m.replace('.','/')+'.lean';assert read(p)==git('show',PROOF+':'+p)==old(p)
 assert audit['sourceSha256'][p]==sha(read(p))
new_source_pins=[p for p in set(audit['sourceSha256'])|set(audit_before['sourceSha256']) if audit['sourceSha256'].get(p)!=audit_before['sourceSha256'].get(p)]
assert set(new_source_pins)=={m.replace('.','/')+'.lean' for m in owned}
frozen_paths=['blueprint/frozen.json','blueprint/frozen_layout.json','blueprint/frozen.lock.json','blueprint/layout_areas.json','blueprint/build.py','blueprint/template.html','blueprint/organized_layout.py','blueprint/route_layout.py','blueprint/geometry.py','blueprint/arrow_geometry.py','AGENTS.md']
frozen={}
for p in frozen_paths:
 assert read(p)==old(p),p
 frozen[p]=sha(read(p))
svg_paths=lambda raw:[(e.attrib.get('id'),e.attrib['d']) for e in ET.fromstring(raw).iter() if e.tag.rsplit('}',1)[-1]=='path' and 'd' in e.attrib]
assert svg_paths(read('blueprint/dependency_graph.svg'))==svg_paths(old('blueprint/dependency_graph.svg'))
core_paths=['lean-toolchain','lake-manifest.json','lakefile.toml','tools/lean/ci.py','tools/lean/lean_gate.py']
for p in core_paths:assert read(p)==old(p)==git('show',PROOF+':'+p)
helpers=['.github/workflows/continuation-equation-continuity-check-830f.yml','tools/lean/continuation_equation_continuity_evidence_830f.py','tools/lean/continuation_equation_continuity_verify_830f.py']
snapshot_prefix='docs/validation/continuation-equation-continuity-20261209-830f/integration-20261211/executed-helper-snapshot/'
helper_rows=[]
for p in helpers:
 assert not (WORK/p).exists(),p
 assert read(snapshot_prefix+p)==git('show',PROOF+':'+p),p
 helper_rows.append({'originalPath':p,'snapshotPath':snapshot_prefix+p,'sha256':sha(read(snapshot_prefix+p)),'livePathAbsent':True})
replay_path='docs/validation/continuation-equation-continuity-20261209-830f/integration-20261211/original-provider-replay.json';replay=load(read(replay_path))
assert replay['run_id']==48302958398 and replay['run_attempt']==1 and replay['artifact_id']==16288050965
assert replay['status']=='successful-original-fresh-evidence-consistent' and replay['fresh_evidence_consistent'] and replay['independent_git_source_bindings_consistent']
source_bindings=[]
for p,r in replay['source_bindings'].items():
 actual=snapshot_prefix+p if p in helpers else p
 assert sha(read(actual))==r['sha256'],p
 source_bindings.append({'path':p,'actualCandidatePath':actual,'sha256':r['sha256']})
assert len(source_bindings)==65
archive='docs/validation/continuation-equation-continuity-20261209-830f/integration-20261211/original-provider.zip'
archive_bytes=read(archive);assert len(archive_bytes)==29499366 and sha(archive_bytes)=='8db05124dc0728c3e11c62868eb9bbb6d7bded7151f653d616c0022421de4482'
plan=load(read('docs/validation/continuation-equation-continuity-20261209-830f/integration-20261211/publication-plan.json'))
assert plan['prior_automatic_rejection_respected'] and not plan['raw_publication_performed'] and plan['candidate_status_only']
rows=git('diff','--name-status',BASE).decode().splitlines();modified=[];added=[]
for row in rows:
 status,path=row.split('\t',1)
 (added if status=='A' else modified).append(path)
assert set(modified)=={'blueprint/atomic/catalogue.json','blueprint/dependency_graph.svg','blueprint/evidence/complete-source-audit.json','blueprint/index.html','blueprint/layout-audit.json','blueprint/milestones.json'},modified
assert not any(p.endswith('.lean') for p in modified+added)
assert not git('diff','--name-only').strip(), 'unstaged candidate changes'
counts=collections.Counter(x['status'] for x in b.values());assert counts=={'proved':607,'open':70,'conditional':1}
report={
 'verdict':'APPROVED for prepared mathematical/source/blueprint integration; publication decision remains separate',
 'candidateDirectory':str(WORK),'baseMain':BASE,'acceptedProofHead':PROOF,
 'bindingScope':'Node, source closure, controls and frozen hashes only. No self-referential final-tree digest is asserted; final review documents may be added without affecting these bindings.',
 'target':TARGET,'changedActiveNodes':changes,'changedTargetFields':sorted(fields),
 'candidateTargetCanonicalSha256':sha(canon(b[TARGET])),'milestonesSha256':sha(read('blueprint/milestones.json')),
 'originalTitleStatementAssumptionsInputsExact':True,'allOtherActiveNodesExact':True,'catalogueTargetMirrorExact':True,
 'nodes':len(b),'unchangedEdges':len(edges(b)),'statusCounts':dict(counts),
 'wholeUsedProjectClosureModules':len(closure),'sourceMismatches':source_mismatches,
 'acceptedAndCandidateInventorySha256':sha(json.dumps(source_inventory,sort_keys=True,separators=(',',':')).encode()),
 'ownedRootsAlreadyOnMainAndUnchanged':57,'newOrModifiedLeanFiles':0,
 'ownedSourceHashes':{m.replace('.','/')+'.lean':closure[m]['sha256'] for m in owned},
 'sourceControlArchiveBindingsChecked':65,'sourceControlArchiveBindings':source_bindings,
 'coreControlSha256':{p:sha(read(p)) for p in core_paths+[manifest_path]},
 'frozenLayoutAndControllerSha256':frozen,'allSvgPathIdentifiersAndGeometryExact':True,
 'removedLiveHelpersPreservedExactly':helper_rows,
 'currentReviewSha256':sha(read(review_path)),'reviewAuditReferenceHashExact':True,
 'originalZipBytes':len(archive_bytes),'originalZipSha256':sha(archive_bytes),'originalReplayReportSha256':sha(read(replay_path)),
 'publicationNotPerformedByThisReview':True,'existingPublicationGuardPreserved':True,
 'mathAcceptanceScope':'The previously accepted all-nine-case finite-neck original native/C1 action, with the same full-fibre choice, original weight, tracks, true trace planes, complete chords and generally nonzero residual. Separate correction/phase/inverse/coverage actions remain unchanged.',
 'reviewPerformed':'Read-only exact candidate delta/source/metadata binding. No new compilation, cache copying, network operation or repeated full365 review.'}
(OUT/'pr134-prepared-candidate-acceptance.json').write_text(json.dumps(report,indent=2,ensure_ascii=False,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['ownedSourceHashes','sourceControlArchiveBindings','frozenLayoutAndControllerSha256','removedLiveHelpersPreservedExactly','coreControlSha256']},indent=2,ensure_ascii=False))
