#!/usr/bin/env python3
"""Independent d855 graph/render/source-preservation audit. Runs no migration, builder or Lean."""
import collections,copy,hashlib,json,math,os,pathlib,re,stat,subprocess,sys,time,traceback,xml.etree.ElementTree as ET
ROOT=pathlib.Path(__file__).resolve().parents[5];HERE=pathlib.Path(__file__).resolve().parent
BASE='d855dd8be64e623de20c7cb925f95946f21bb452';RETIRED='ordinary-low-dimensional-compactification--trine-compactness-selection'
REVIEW='docs/research/initial-choice-simplification-20261210/agents/interior-choice-review/full-choice-ledger-review.json'
HISTORY='blueprint/atomic/history/initial-choice-simplification-20261210-before.json';NS='{http://www.w3.org/2000/svg}'
sha=lambda b:hashlib.sha256(b).hexdigest();read=lambda f:json.loads((ROOT/f).read_bytes());cache={}
def basebytes(f):
 if f not in cache:cache[f]=subprocess.check_output(['git','show',BASE+':'+f],cwd=ROOT)
 return cache[f]
def old(f):return json.loads(basebytes(f))
out={'schema':'independent-initial-choice-final-preservation/v1','baseCommit':BASE,'result':'RUNNING','checks':{},'authorMigrationOrBuilderInvoked':False,'newLeanExecution':False}
def record(k,condition,detail=None):
 assert condition,(k,detail)
 out['checks'][k]={'result':'PASS',**({'detail':detail} if detail is not None else {})};(HERE/'verification.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS '+k,flush=True)
def failed(kind,value,tb):
 out['result']='FAIL';out['failure']={'type':kind.__name__,'message':str(value),'traceback':''.join(traceback.format_exception(kind,value,tb))};(HERE/'verification.json').write_text(json.dumps(out,indent=2)+'\n');sys.__excepthook__(kind,value,tb)
sys.excepthook=failed;start=time.monotonic()
review=read(REVIEW);record('independent_full_choice_review_bound',sha((ROOT/REVIEW).read_bytes())=='4a8a3a2ff2e8d1ecf4cf57acfbf0f600bb14a425fc9cb856c21ec09f96de4bbf')
a0=old('blueprint/milestones.json');a=read('blueprint/milestones.json');B={n['id']:n for n in a0['nodes']};N={n['id']:n for n in a['nodes']};changed=set(review['proposedRecords']);affected=changed|{RETIRED}
record('exact_changed_retired_records',len(N)==761 and set(B)-set(N)=={RETIRED} and not set(N)-set(B) and {k for k in N if B[k]!=N[k]}==changed and all(N[k]==review['proposedRecords'][k] for k in changed) and B[RETIRED]==review['retireRecord'],{'changed':sorted(changed),'retired':RETIRED,'unchangedSurvivors':len(N)-len(changed)})
counts=collections.Counter(n['status'] for n in N.values());record('exact_net_status_ledger',counts=={'proved':618,'open':134,'conditional':9} and collections.Counter(n['status'] for n in B.values())=={'proved':616,'open':136,'conditional':10} and sum(len(n['needs']) for n in N.values())==2038,{'after':dict(counts),'nodes':761,'arrows':2038,'newActions':0})
def ancestors(nodes):
 memo={};active=set()
 def visit(k):
  assert k in nodes and k not in active,('missing/cyclic',k)
  if k not in memo:
   active.add(k);memo[k]=set()
   for dep in nodes[k]['needs']:memo[k].add(dep);memo[k].update(visit(dep))
   active.remove(k)
  return memo[k]
 for k in nodes:visit(k)
 return memo
anc0=ancestors(B);anc=ancestors(N);target=a['meta'].get('proofRoot','target');record('dag_target_all_old_surviving_ancestors',anc[target]|{target}==N.keys() and all(anc0[k]-{RETIRED}<=anc[k] for k in N))
for k,n in N.items():
 assert len(n['needs'])==len(set(n['needs']))
 if n['status']=='proved':assert all(N[d]['status']=='proved' for d in n['needs'])
 cond=n.get('conditionalOn',[])
 if n['status']=='conditional':assert cond and any(N[c['node']]['status']!='proved' for c in cond) and all(c['node'] in n['needs'] and c['hypothesis'].strip() for c in cond)
 else:assert not cond
 for role,w in n.get('witnesses',{}).items():
  assert w==k or w in anc[k]
  for dep in n['needs']:assert role not in N[dep].get('witnesses',{}) or N[dep]['witnesses'][role]==w
record('honest_statuses_conditions_and_same_witness_roles',True)
for k in ['varying-vertex-data','mixed-regularity--selected-weight']:assert N[k]['needs']==B[k]['needs']
text=' '.join(N[k].get('evidence','')+' '+N[k].get('assumptions','') for k in ['varying-vertex-data','mixed-regularity--selected-weight'])
record('critical_cap_contextual_beta_no_new_producer_edge','exists_trineHeight_family_uniform_indexTwo_concentration_alternative' in text and 'min(originalBeta, kappaCritical)' in text and ('before F' in text or 'precede F' in text) and 'No arbitrary previously chosen packet' in text)
for key,targets in a['meta'].get('aliases',{}).items():assert targets and all(t in N for t in targets)
for key,targets in a0['meta'].get('aliases',{}).items():
 live=[t for t in targets if t!=RETIRED]
 if live:assert key in a['meta']['aliases'] and all(t in a['meta']['aliases'][key] for t in live)
record('aliases_have_only_active_targets_and_keep_old_live_targets',True)
cat0=old('blueprint/atomic/catalogue.json');cat=read('blueprint/atomic/catalogue.json');C0={n['id']:n for n in cat0['nodes']};C={n['id']:n for n in cat['nodes']}
record('catalogue_all_originals_and_active_records',C.keys()==C0.keys() and C[RETIRED]==B[RETIRED] and all(C[k]==N[k] for k in N) and all(C[k]==C0[k] for k in C if k not in changed))
dec0=old('blueprint/atomic/decisions.json');dec=read('blueprint/atomic/decisions.json');ref0=old('blueprint/math-references.json');ref=read('blueprint/math-references.json');aud0=old('blueprint/evidence/complete-source-audit.json');aud=read('blueprint/evidence/complete-source-audit.json')
record('decisions_refs_and_review_keysets',dec['nodes'].keys()==dec0['nodes'].keys() and dec['nodes'][RETIRED]['action']=='preserve-only' and all(dec['nodes'][k]['action']=='keep' for k in N) and set(ref['nodes'])==set(N) and set(aud['activeContracts'])==set(N))
record('unchanged_surviving_refs_decisions_reviews',all(dec['nodes'][k]==dec0['nodes'][k] and ref['nodes'][k]==ref0['nodes'][k] and aud['activeContracts'][k]==aud0['activeContracts'][k] for k in N if k not in changed))
hist=read(HISTORY);record('deep_original_history',set(hist['originalNodes'])==affected and hist['originalAliases']==a0['meta'].get('aliases',{}) and all(hist['originalNodes'][k]==B[k] and hist['originalDecisions'][k]==dec0['nodes'][k] and hist['originalMathReferences'][k]==ref0['nodes'][k] and hist['originalSourceReviews'][k]==aud0['activeContracts'][k] for k in affected) and hist['referee']=={'path':REVIEW,'sha256':sha((ROOT/REVIEW).read_bytes())})
d032='blueprint/evidence/native-interior-charts-d032/acceptance.json';record('original_D032_acceptance_exact',(ROOT/d032).read_bytes()==basebytes(d032) and hist['originalD032Acceptance']=={'path':d032,'sha256':sha(basebytes(d032))})
for k,n in N.items():
 digest=sha(json.dumps({x:v for x,v in n.items() if x not in {'sources','mathReferences','mathContext','mathReferenceNote'}},ensure_ascii=False,sort_keys=True).encode());rec=aud['activeContracts'][k];assert rec['nodeSha256']==digest and rec['reviewBasis'] and rec['sourceChecks']
 for p in n['files']+[c['path'] for c in rec['sourceChecks']]:assert p in aud['sourceSha256']
for p,h in aud0['sourceSha256'].items():assert aud['sourceSha256'].get(p)==h
for p,h in aud['sourceSha256'].items():assert sha((ROOT/p).read_bytes())==h,p
record('all_source_pins_and_active_contract_digests',True,{'sourcePins':len(aud['sourceSha256']),'activeContracts':len(N)})
f0=old('blueprint/frozen_layout.json');f=read('blueprint/frozen_layout.json')
def walk(x):
 yield x
 for c in x.get('children',[]):yield from walk(c)
def groups(x,kind):return {g['attributes']['id']:g for g in walk(x) if g.get('attributes',{}).get('class')==kind}
fn0,fn=groups(f0,'node'),groups(f,'node');fe0,fe=groups(f0,'edge'),groups(f,'edge');record('every_frozen_node_and_old_shared_edge_exact',set(fn0)-set(fn)=={'node-'+RETIRED} and all(fn[k]==fn0[k] for k in fn) and len(fn)==761 and len(fe.keys()&fe0.keys())==2035 and all(fe[k]==fe0[k] for k in fe.keys()&fe0.keys()) and len(fe.keys()-fe0.keys())==3,{'survivingNodes':761,'sharedEdges':2035,'newEdges':3})
record('proof_areas_and_viewport_unchanged',groups(f0,'proof-area')==groups(f,'proof-area') and f0['attributes']==f['attributes'])
areas0=old('blueprint/layout_areas.json');areas=read('blueprint/layout_areas.json');expect=copy.deepcopy(areas0)
for ar in expect['areas']:
 for panel in ar['panels']:panel['nodeIds']=[k for k in panel['nodeIds'] if k!=RETIRED]
record('panels_membership_only_pruning',expect==areas)
lock=read('blueprint/frozen.lock.json');record('frozen_locks_match',lock['nodes']==761 and lock['edges']==2038 and all(sha((ROOT/'blueprint'/p).read_bytes())==h for p,h in lock['files'].items()))
frozen=read('blueprint/frozen.json');record('frozen_mathematical_inventory_exact',frozen['groups']==a['meta']['groups'] and frozen['nodes']==[{k:n[k] for k in ['id','title','group','needs']} for n in a['nodes']])
for p,h in read('blueprint/atomic/manifest.json')['preserved'].items():assert sha((ROOT/'blueprint'/p).read_bytes())==h,p
record('all_atomic_preserved_hashes_match',True)
# Actual SVG/HTML, independently parsed; geometry comparisons exclude runtime colours/readiness.
svg=ET.parse(ROOT/'blueprint/dependency_graph.svg').getroot();oldsvg=ET.fromstring(basebytes('blueprint/dependency_graph.svg'));html=(ROOT/'blueprint/index.html').read_text();m=re.search(r'const data =\s*',html);payload,_=json.JSONDecoder().raw_decode(html[m.end():]);hm=re.search(r'<svg\b.*?</svg>',html,re.S);assert hm
embedded=ET.fromstring(hm.group(0))
def svggroups(root,kind):return {g.get('id'):g for g in root.iter(NS+'g') if g.get('class')==kind}
def titles(gs):return {g.find(NS+'title').text:g for g in gs.values()}
sn=svggroups(svg,'node');se=svggroups(svg,'edge');en=svggroups(embedded,'node');ee=svggroups(embedded,'edge');on=svggroups(oldsvg,'node');oe=svggroups(oldsvg,'edge');prescribed={d+'->'+n['id'] for n in N.values() for d in n['needs']}
record('actual_html_svg_inventories',len(sn)==len(en)==761 and len(se)==len(ee)==2038 and set(titles(se))==set(titles(ee))==prescribed and {n['id'] for n in payload['nodes']}==N.keys() and all(all(pn[k]==v for k,v in N[pn['id']].items()) for pn in payload['nodes']))
geometry_attrs={'cx','cy','rx','ry','x','y','x1','x2','y1','y2','points','d','transform'}
def geometry(g):return [(e.tag,{k:v for k,v in e.attrib.items() if k in geometry_attrs}) for e in g.iter() if any(k in e.attrib for k in geometry_attrs)]
record('actual_surviving_render_geometry_exact',all(geometry(sn[k])==geometry(on[k])==geometry(en[k]) for k in sn) and all(geometry(se[k])==geometry(oe[k])==geometry(ee[k]) for k in se.keys()&oe.keys()) and all(geometry(se[k])==geometry(ee[k]) for k in se))
ready=[]
for k,n in N.items():
 g=sn['node-'+k];expected=n['status']=='open' and all(N[d]['status']=='proved' for d in n['needs']);assert g.get('data-inputs-formalized')==str(expected).lower(),k
 widths={x.get('stroke-width') for x in g.iter() if x.tag in {NS+'ellipse',NS+'polygon',NS+'path'}};assert widths=={'3' if expected else '2' if k=='target' else '1'},(k,widths)
 if expected:ready.append(k)
record('ready_Open_exact_and_original_statuses_retained',True,{'readyOpen':ready})
panel={k:p['id'] for ar in areas['areas'] for p in ar['panels'] for k in p['nodeIds']}
def center(g):
 e=next((x for x in g.iter(NS+'ellipse')),None)
 if e is not None:return float(e.get('cx')),float(e.get('cy'))
 e=next(g.iter(NS+'polygon'));pts=[tuple(map(float,p.split(','))) for p in e.get('points').split()];return (min(x for x,y in pts)+max(x for x,y in pts))/2,(min(y for x,y in pts)+max(y for x,y in pts))/2
for name,g in titles(se).items():
 u,v=name.split('->')
 if panel[u]==panel[v]:assert center(sn['node-'+u])[1]<center(sn['node-'+v])[1],name
record('every_same_panel_dependency_runs_top_to_bottom',True)
# Full immutable production/paper/CI protection, plus frozen acceptance/evidence packet bytes.
rawtree=subprocess.check_output(['git','ls-tree','-rz','--full-tree',BASE],cwd=ROOT);tree={}
for row in rawtree.split(b'\0'):
 if row:
  head,p=row.split(b'\t',1);mode,kind,oid=head.decode().split();tree[p.decode()]=(mode,kind,oid)
def protected(p):
 return p.startswith(('JainFirst/','tools/','ci/','.github/','paper/','blueprint/evidence/native-interior-charts-d032/','blueprint/evidence/initial-relative-chain-law-20261209/','blueprint/evidence/trine-profile-breaking-20261209/accepted/','docs/research/native-proof-simplification-round2-20261210/agents/relative-law-referee/','docs/research/initial-choice-simplification-20261210/agents/trine-breaking-artifact-review/')) or p in ['AGENTS.md','lakefile.toml','lake-manifest.json','lean-toolchain','blueprint/build.py','blueprint/template.html','blueprint/organized_layout.py']
protected_rows=[]
for p,(mode,kind,oid) in tree.items():
 if not protected(p) or kind!='blob':continue
 path=ROOT/p;st=path.lstat();data=os.readlink(path).encode() if stat.S_ISLNK(st.st_mode) else path.read_bytes();actual=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest();assert actual==oid,p
 if mode=='100755':assert st.st_mode&stat.S_IXUSR,p
 protected_rows.append((p,mode,kind,oid))
for top in ['JainFirst','tools','ci','.github','paper']:
 for p in (ROOT/top).rglob('*'):
  if p.is_file():assert p.relative_to(ROOT).as_posix() in tree,('new production file',p)
record('all_production_paper_CI_and_frozen_acceptance_bytes',True,{'files':len(protected_rows),'inventorySha256':sha(json.dumps(sorted(protected_rows),separators=(',',':')).encode())})
p185=read('blueprint/evidence/initial-relative-chain-law-20261209/acceptance.json');p162=read('docs/research/initial-choice-simplification-20261210/agents/trine-breaking-artifact-review/acceptance.json');tail=read('docs/research/initial-choice-simplification-20261210/agents/trine-breaking-artifact-review/verification-tail.json')
record('frozen_185_32_and_162_15_acceptance_roles',p185['status']=='accepted' and p185['independentChecks']==32 and p185['sourceCommit']=='70f879b8eedad0d8814643051272a71b029b7fcc' and p185['executedWorkflowCommit']=='89e24caa5fef9db4cdf357f210a3a7e25f0e8762' and p162['artifact_pass'] is True and p162['executedSourceCommit']=='1446add9bc0c4ef7c1ef123d4e1aa8cea727f53d' and p162['executedWorkflowCommit']=='488a38e7bfe5fbed47827c0c4536af4e9d84fd3b' and not p162['newLeanExecution'] and sha((ROOT/hist['gateBoundary']['pr162']['path']).read_bytes())==hist['gateBoundary']['pr162']['sha256'])
binding=json.dumps({'nodes':a['nodes'],'activeContracts':aud['activeContracts'],'sourceSha256':aud['sourceSha256']});record('uncompiled_weighted_draft_not_credited','WeightedBoundaryDraft' not in binding and '/weighted-boundary-draft/' not in binding)
out.update(result='PASS',elapsedSeconds=time.monotonic()-start,counts=dict(counts),nodes=761,arrows=2038,changedSurvivingNodes=sorted(changed),retiredOpen=RETIRED,graphSha256=sha((ROOT/'blueprint/milestones.json').read_bytes()),htmlSha256=sha((ROOT/'blueprint/index.html').read_bytes()),frozenLayoutSha256=sha((ROOT/'blueprint/frozen_layout.json').read_bytes()))
(HERE/'verification.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k!='checks'},indent=2))
