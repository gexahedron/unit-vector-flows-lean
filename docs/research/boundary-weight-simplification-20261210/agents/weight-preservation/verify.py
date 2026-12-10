#!/usr/bin/env python3
"""Independent immutable-58abe structural/source/render audit. No migration, builder or Lean."""
import collections,copy,hashlib,json,os,pathlib,re,stat,subprocess,sys,time,traceback,xml.etree.ElementTree as ET
ROOT=pathlib.Path(__file__).resolve().parents[5];HERE=pathlib.Path(__file__).resolve().parent
BASE='58abe02da7f225570adffc57046f083269e20a33';REVIEW='docs/research/boundary-weight-simplification-20261210/agents/weight-cuts-referee/verification.json';NS='{http://www.w3.org/2000/svg}'
read=lambda f:json.loads((ROOT/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest();cache={}
def basebytes(f):
 if f not in cache:cache[f]=subprocess.check_output(['git','show',BASE+':'+f],cwd=ROOT)
 return cache[f]
def old(f):return json.loads(basebytes(f))
out={'schema':'independent-boundary-weight-preservation/v1','result':'RUNNING','baseCommit':BASE,'authorMigrationOrBuilderInvoked':False,'LeanOrModelsOrArtifactStream':False,'checks':{}}
def check(name,condition,detail=None):
 assert condition,(name,detail)
 out['checks'][name]={'result':'PASS',**({'detail':detail} if detail is not None else {})};(HERE/'verification.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS '+name,flush=True)
def fail(kind,value,tb):
 out['result']='FAIL';out['failure']={'type':kind.__name__,'message':str(value),'traceback':''.join(traceback.format_exception(kind,value,tb))};(HERE/'verification.json').write_text(json.dumps(out,indent=2)+'\n');sys.__excepthook__(kind,value,tb)
sys.excepthook=fail
assert (HERE/'status.json').is_file() and read(str((HERE/'status.json').relative_to(ROOT)))['state']=='ROOT_CANONICAL_READY','Root must explicitly authorize candidate checking first'
start=time.monotonic();review=read(REVIEW);check('independent_referee_bound',sha((ROOT/REVIEW).read_bytes())=='071bff261b274404eabe11694427b8e6a95b7ec7fd1cac9a2457a525ef153bc4')
removed=set(review['removedOpen'])|set(review['removedProvedOnly']);changed=set(review['changedSurvivingNodeIds']);affected=removed|changed
b0=old('blueprint/milestones.json');b=read('blueprint/milestones.json');B={n['id']:n for n in b0['nodes']};N={n['id']:n for n in b['nodes']}
check('exact_two_changed_ten_retired',len(removed)==10 and len(changed)==2 and B.keys()-N.keys()==removed and not N.keys()-B.keys() and {k for k in N if N[k]!=B[k]}==changed and all(N[k]==review['proposedConsumerRecords'][k] for k in changed) and all(B[k]==review['oldRecords'][k] for k in removed),{'removedOpen':review['removedOpen'],'removedFormalized':review['removedProvedOnly'],'changed':sorted(changed),'unchangedSurvivors':len(N)-2})
check('exact_counts_no_new_Open_or_promotions',len(N)==751 and collections.Counter(n['status'] for n in N.values())=={'proved':610,'open':132,'conditional':9} and all(N[k]['status']==B[k]['status'] for k in N) and sum(len(n['needs']) for n in N.values())==2008)
for k in review['unchangedRequiredGeometricInputs']:assert N[k]==B[k],k
check('all_required_geometry_and_original_scope_records_unchanged',N['strip-gluing']==review['unchangedStripGluing'] and all(N[k]['status']=='open' for k in changed))
def ancestors(nodes):
 memo={};visiting=set()
 def visit(k):
  assert k in nodes and k not in visiting,('missing/cyclic',k)
  if k not in memo:
   visiting.add(k);memo[k]=set()
   for dep in nodes[k]['needs']:memo[k].add(dep);memo[k].update(visit(dep))
   visiting.remove(k)
  return memo[k]
 for k in nodes:visit(k)
 return memo
anc0=ancestors(B);anc=ancestors(N);target=b['meta'].get('proofRoot','target');E0={d+'->'+n['id'] for n in B.values() for d in n['needs']};E={d+'->'+n['id'] for n in N.values() for d in n['needs']}
check('DAG_exact_target_closure_no_new_edges',anc[target]|{target}==N.keys() and E<=E0 and len(E)==2008)
check('every_old_surviving_ancestor_preserved',all(anc0[k]-removed<=anc[k] for k in N))
for k,n in N.items():
 assert len(n['needs'])==len(set(n['needs']))
 if n['status']=='proved':assert all(N[d]['status']=='proved' for d in n['needs'])
 cond=n.get('conditionalOn',[])
 if n['status']=='conditional':assert cond and any(N[c['node']]['status']!='proved' for c in cond) and all(c['node'] in n['needs'] and c['hypothesis'].strip() for c in cond)
 else:assert not cond
 for role,w in n.get('witnesses',{}).items():
  assert w==k or w in anc[k]
  for dep in n['needs']:assert role not in N[dep].get('witnesses',{}) or N[dep]['witnesses'][role]==w
check('honest_statuses_conditions_and_shared_witnesses',True)
for alias,targets in b['meta'].get('aliases',{}).items():assert targets and all(t in N for t in targets)
for alias,targets in b0['meta'].get('aliases',{}).items():
 live=set(targets)-removed
 if live:assert alias in b['meta']['aliases'] and live<=set(b['meta']['aliases'][alias])
check('aliases_retain_all_old_live_targets',True)
cat0=old('blueprint/atomic/catalogue.json');cat=read('blueprint/atomic/catalogue.json');C0={n['id']:n for n in cat0['nodes']};C={n['id']:n for n in cat['nodes']}
check('catalogue_originals_and_active_records',C.keys()==C0.keys() and all(C[k]==B[k] for k in removed) and all(C[k]==N[k] for k in N) and all(C[k]==C0[k] for k in C if k not in changed))
expected=copy.deepcopy(cat0.get('sourceEvidence',{}))
for packet in expected.values():
 if packet.get('current'):
  for rec in packet.get('records',[]):
   if 'activeSupport' in rec:rec['activeSupport']=[v for v in rec['activeSupport'] if v not in removed]
check('source_evidence_preserved_except_retired_support',expected==cat.get('sourceEvidence',{}))
dec0=old('blueprint/atomic/decisions.json');dec=read('blueprint/atomic/decisions.json');ref0=old('blueprint/math-references.json');ref=read('blueprint/math-references.json');audit0=old('blueprint/evidence/complete-source-audit.json');audit=read('blueprint/evidence/complete-source-audit.json')
check('decisions_refs_review_keysets',dec['nodes'].keys()==dec0['nodes'].keys() and all(dec['nodes'][k]['action']=='preserve-only' for k in removed) and all(dec['nodes'][k]['action']=='keep' for k in N) and ref['nodes'].keys()==N.keys() and audit['activeContracts'].keys()==N.keys())
check('all_other_refs_decisions_and_reviews_unchanged',all(dec['nodes'][k]==dec0['nodes'][k] and ref['nodes'][k]==ref0['nodes'][k] and audit['activeContracts'][k]==audit0['activeContracts'][k] for k in N if k not in changed) and {k:v for k,v in ref.items() if k!='nodes'}=={k:v for k,v in ref0.items() if k!='nodes'})
histories=[]
for p in (ROOT/'blueprint/atomic/history').glob('*.json'):
 if p.name.startswith('boundary-weight'):
  h=json.loads(p.read_bytes())
  if set(h.get('originalNodes',{}))==affected:histories.append((p,h))
assert len(histories)==1,[str(p) for p,h in histories];hp,hist=histories[0]
check('deep_copied_all_twelve_originals',hist['originalAliases']==b0['meta'].get('aliases',{}) and all(hist['originalNodes'][k]==B[k] and hist['originalDecisions'][k]==dec0['nodes'][k] and hist['originalMathReferences'][k]==ref0['nodes'][k] and hist['originalSourceReviews'][k]==audit0['activeContracts'][k] for k in affected),{'history':str(hp.relative_to(ROOT)),'records':12})
for k,n in N.items():
 d=sha(json.dumps({x:v for x,v in n.items() if x not in {'sources','mathReferences','mathContext','mathReferenceNote'}},ensure_ascii=False,sort_keys=True).encode());row=audit['activeContracts'][k];assert row['nodeSha256']==d and row['reviewBasis'] and row['sourceChecks']
 for p in n['files']+[c['path'] for c in row['sourceChecks']]:assert p in audit['sourceSha256']
for p,h in audit0['sourceSha256'].items():assert audit['sourceSha256'].get(p)==h
for p,h in audit['sourceSha256'].items():assert sha((ROOT/p).read_bytes())==h,p
check('all_active_digests_and_old_current_source_pins',True,{'sourcePins':len(audit['sourceSha256']),'activeContracts':len(N)})
for p,row in review['sourceBindings'].items():
 data=(ROOT/p).read_bytes();assert sha(data)==row['sha256'] and hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==row['gitBlob'] and data==basebytes(p)
 if row['existingGlobalSourcePin'] is not None:assert row['existingGlobalSourcePin']==sha(data)
 else:assert row['matchesExistingGlobalPin'] is None and not row['newAcceptanceClaimed']
for p,row in review['acceptedFullClassPotentialAuthorities'].items():assert sha((ROOT/p).read_bytes())==row['sha256'] and (ROOT/p).read_bytes()==basebytes(p)
check('thirty_source_bindings_and_separate_fullclass_potential_authorities',len(review['sourceBindings'])==30 and review['unqualifiedPositiveWeightHeadUsed'] is False)
def walk(x):
 yield x
 for c in x.get('children',[]):yield from walk(c)
def groups(x,kind):return {g['attributes']['id']:g for g in walk(x) if g.get('attributes',{}).get('class')==kind}
f0=old('blueprint/frozen_layout.json');f=read('blueprint/frozen_layout.json');fn0,fn=groups(f0,'node'),groups(f,'node');fe0,fe=groups(f0,'edge'),groups(f,'edge')
check('all_frozen_nodes_and_retained_edges_exact',len(fn)==751 and set(fn0)-set(fn)=={'node-'+k for k in removed} and all(fn[k]==fn0[k] for k in fn) and len(fe)==2008 and fe.keys()<=fe0.keys() and all(fe[k]==fe0[k] for k in fe))
check('areas_viewport_no_relayout',groups(f0,'proof-area')==groups(f,'proof-area') and f0['attributes']==f['attributes'])
a0=old('blueprint/layout_areas.json');areas=read('blueprint/layout_areas.json');expect=copy.deepcopy(a0)
for ar in expect['areas']:
 for panel in ar['panels']:panel['nodeIds']=[k for k in panel['nodeIds'] if k not in removed]
check('panel_membership_only_pruning',expect==areas)
lock=read('blueprint/frozen.lock.json');inventory=read('blueprint/frozen.json');check('all_frozen_inventories_locks',lock['nodes']==751 and lock['edges']==2008 and all(sha((ROOT/'blueprint'/p).read_bytes())==h for p,h in lock['files'].items()) and inventory['groups']==b['meta']['groups'] and inventory['nodes']==[{k:n[k] for k in ['id','title','group','needs']} for n in b['nodes']])
for p,h in read('blueprint/atomic/manifest.json')['preserved'].items():assert sha((ROOT/'blueprint'/p).read_bytes())==h,p
check('all_atomic_preserved_hashes',True)
# Actual rendered payload, nodes, edges, readiness and all retained numeric geometry.
svg=ET.parse(ROOT/'blueprint/dependency_graph.svg').getroot();oldsvg=ET.fromstring(basebytes('blueprint/dependency_graph.svg'));html=(ROOT/'blueprint/index.html').read_text();m=re.search(r'const data =\s*',html);payload,_=json.JSONDecoder().raw_decode(html[m.end():]);hm=re.search(r'<svg\b.*?</svg>',html,re.S);assert hm;embedded=ET.fromstring(hm.group(0))
def sg(root,kind):return {g.get('id'):g for g in root.iter(NS+'g') if g.get('class')==kind}
def titles(gs):return {g.find(NS+'title').text:g for g in gs.values()}
sn,se=sg(svg,'node'),sg(svg,'edge');en,ee=sg(embedded,'node'),sg(embedded,'edge');on,oe=sg(oldsvg,'node'),sg(oldsvg,'edge')
check('actual_HTML_SVG_exact_inventory',len(sn)==len(en)==751 and len(se)==len(ee)==2008 and set(titles(se))==set(titles(ee))==E and {n['id'] for n in payload['nodes']}==N.keys() and all(all(pn[k]==v for k,v in N[pn['id']].items()) for pn in payload['nodes']))
coords={'cx','cy','rx','ry','x','y','x1','x2','y1','y2','points','d','transform'}
def geometry(g):return [(e.tag,{k:v for k,v in e.attrib.items() if k in coords}) for e in g.iter() if any(k in e.attrib for k in coords)]
check('all_actual_retained_geometry_exact',all(geometry(sn[k])==geometry(on[k])==geometry(en[k]) for k in sn) and all(geometry(se[k])==geometry(oe[k])==geometry(ee[k]) for k in se))
ready=[]
for k,n in N.items():
 expected=n['status']=='open' and all(N[d]['status']=='proved' for d in n['needs']);g=sn['node-'+k];assert g.get('data-inputs-formalized')==str(expected).lower(),k
 widths={x.get('stroke-width') for x in g.iter() if x.tag in {NS+'ellipse',NS+'polygon',NS+'path'}};assert widths=={'3' if expected else '2' if k=='target' else '1'}
 if expected:ready.append(k)
check('actual_Open_readiness_and_border_widths',True,{'readyOpen':ready})
panel={k:p['id'] for ar in areas['areas'] for p in ar['panels'] for k in p['nodeIds']}
def cy(g):
 e=next(g.iter(NS+'ellipse'),None)
 if e is not None:return float(e.get('cy'))
 e=next(g.iter(NS+'polygon'));ys=[float(p.split(',')[1]) for p in e.get('points').split()];return (min(ys)+max(ys))/2
for name in E:
 u,v=name.split('->')
 if panel[u]==panel[v]:assert cy(sn['node-'+u])<cy(sn['node-'+v]),name
check('all_same_panel_edges_top_to_bottom',True)
# Do not stream old binary archives. Rehash production and frozen proof RECORDS only.
rawtree=subprocess.check_output(['git','ls-tree','-rz','--full-tree',BASE],cwd=ROOT);tree={}
for row in rawtree.split(b'\0'):
 if row:
  meta,path=row.split(b'\t',1);mode,kind,oid=meta.decode().split();tree[path.decode()]=(mode,kind,oid)
proofprefix=('blueprint/evidence/native-interior-charts-d032/','blueprint/evidence/initial-relative-chain-law-20261209/','blueprint/evidence/trine-profile-breaking-20261209/accepted/','docs/research/native-proof-simplification-round2-20261210/agents/relative-law-referee/','docs/research/initial-choice-simplification-20261210/agents/trine-breaking-artifact-review/')
def protected(p):
 return p.startswith(('JainFirst/','tools/','ci/','.github/','paper/')) or p in ['AGENTS.md','lakefile.toml','lake-manifest.json','lean-toolchain','blueprint/build.py','blueprint/template.html','blueprint/organized_layout.py'] or p.startswith(proofprefix) and p.endswith(('.json','.md','.py','.lean','.txt','.sha256'))
rows=[]
for p,(mode,kind,oid) in tree.items():
 if not protected(p) or kind!='blob':continue
 path=ROOT/p;st=path.lstat();data=os.readlink(path).encode() if stat.S_ISLNK(st.st_mode) else path.read_bytes();assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==oid,p
 if mode=='100755':assert st.st_mode&stat.S_IXUSR,p
 rows.append((p,mode,kind,oid))
for top in ['JainFirst','tools','ci','.github','paper']:
 for p in (ROOT/top).rglob('*'):
  if p.is_file():assert p.relative_to(ROOT).as_posix() in tree,('new production file',p)
check('production_pinned_tools_paper_frozen_proof_records_exact',True,{'files':len(rows),'inventorySha256':sha(json.dumps(sorted(rows),separators=(',',':')).encode()),'binaryArtifactStreaming':False})
d032='blueprint/evidence/native-interior-charts-d032/acceptance.json';p185='blueprint/evidence/initial-relative-chain-law-20261209/acceptance.json';p162='docs/research/initial-choice-simplification-20261210/agents/trine-breaking-artifact-review/acceptance.json'
check('185_162_D032_acceptance_records_and_roles_unchanged',all((ROOT/p).read_bytes()==basebytes(p) for p in [d032,p185,p162]) and read(p185)['independentChecks']==32 and read(p162)['artifact_pass'] is True)
activepaths={p for n in N.values() for p in n['files']}|{c['path'] for row in audit['activeContracts'].values() for c in row['sourceChecks']}|set(audit['sourceSha256']);drafts=[]
for folder in [ROOT/'docs/research/boundary-weight-simplification-20261210',ROOT/'docs/research/initial-choice-simplification-20261210/agents/weighted-boundary-draft']:
 if folder.exists():drafts.extend(p.relative_to(ROOT).as_posix() for p in folder.rglob('*') if p.is_file() and (p.suffix=='.lean' or p.name.endswith('.lean.fragment')))
check('prospective_uncompiled_base_weighted_properray_no_credit',not activepaths&set(drafts) and all(N[k]['status']==B[k]['status'] for k in N),{'uncompiledDraftPathsChecked':drafts,'newStatusPromotions':0})
out.update(result='PASS',elapsedSeconds=time.monotonic()-start,nodes=751,counts={'proved':610,'open':132,'conditional':9},arrows=2008,changedSurvivingNodes=sorted(changed),retiredOpen=review['removedOpen'],retiredFormalized=review['removedProvedOnly'],graphSha256=sha((ROOT/'blueprint/milestones.json').read_bytes()),htmlSha256=sha((ROOT/'blueprint/index.html').read_bytes()),frozenLayoutSha256=sha((ROOT/'blueprint/frozen_layout.json').read_bytes()))
(HERE/'verification.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k!='checks'},indent=2))
