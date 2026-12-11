#!/usr/bin/env python3
"""Independent immutable-object integration referee. No author/controller imports."""
import argparse,collections,hashlib,json,re,subprocess,sys,xml.etree.ElementTree as ET
from pathlib import Path
BASE='7dc2df90075fd297673899d85bc28714c3cb6067'
OURS='b468b95cadd7f66f22d20f1cc304b3c388cae518'
PEER='12c328d9fde7d002071c04dbacc8672493899ad8'
REG='continuation-analysis--parameter-regularity';FULL='collar-coverage--disc-local-fullness'
REG_SHA='607b55e91438b97e8df80a8f44783d33a80ce6e8fb26f33996538142ef8c04c1'
FULL_SHA='c5007475bc2fed971830706075eb1f9420ea9bf27377169168012fd944dd5745'
RESEARCH='docs/research/native-proof-simplification-round2-20261210/agents/'
META=['blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/atomic/decisions.json','blueprint/evidence/complete-source-audit.json','blueprint/math-references.json','blueprint/frozen_layout.json','blueprint/layout_areas.json']
NODE_REM={'collar-coverage--disc-native-continuity','collar-coverage--disc-recovery-smoothing','continuation-analysis--parameter-chart-cover','continuation-homotopies--composition-total-energy','continuation-homotopies--parameter-compactification','continuation-homotopies--parameter-fixed-index-energy','face-pregluing--disc-corrections','uniform-right-inverse'}
PEER_REM='collar-coverage--disc-collar-parameter-limit'
NS='{http://www.w3.org/2000/svg}'
def sha(x):return hashlib.sha256(x).hexdigest()
def canon(x):return json.dumps(x,ensure_ascii=False,sort_keys=True).encode()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,default=Path.cwd());ap.add_argument('--canonical-ready',action='store_true',help='Use only after root explicitly declares canonical integration ready.');args=ap.parse_args()
 if not args.canonical_ready:ap.error('Root canonical-ready instruction is required; no candidate files checked.')
 repo=args.repo.resolve();checks=[]
 def git(*args,input=None):return subprocess.check_output(['git',*args],cwd=repo,input=input)
 def read(p):return (repo/p).read_bytes()
 def js(p):return json.loads(read(p))
 def check(name,ok,details=None):checks.append({'check':name,'pass':bool(ok),'details':details})
 # One batch of immutable Git JSON blobs, never importing migration/build code.
 req=[(r,p) for r in [BASE,OURS,PEER] for p in META]+[(PEER,'blueprint/frozen.json'),(PEER,'blueprint/frozen.lock.json')];proc=subprocess.Popen(['git','cat-file','--batch'],cwd=repo,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
 raw,_=proc.communicate(''.join(f'{r}:{p}\n' for r,p in req).encode());assert proc.returncode==0;pos=0;data={};immutable_sha={}
 for r,p in req:
  e=raw.index(b'\n',pos);head=raw[pos:e].decode().split();assert head[1]=='blob';size=int(head[2]);payload=raw[e+1:e+1+size];pos=e+size+2;data[r,p]=json.loads(payload);immutable_sha[r,p]=sha(payload)
 M,C,D,A,MR,FL,LA=META
 nodes=lambda d:{n['id']:n for n in d['nodes']}
 base=nodes(data[BASE,M]);ours=nodes(data[OURS,M]);peer=nodes(data[PEER,M]);ours_changed={k for k in ours if ours[k]!=base.get(k)};peer_changed={k for k in peer if peer[k]!=base.get(k)}
 check('immutable input partition: eight versus one Open cuts; 21 versus 7 changed records',set(base)-set(ours)==NODE_REM and set(base)-set(peer)=={PEER_REM} and len(ours_changed)==21 and len(peer_changed)==7 and ours_changed&peer_changed=={REG,FULL} and all(base[k]['status']=='open' for k in NODE_REM|{PEER_REM}))
 reg_review=js(RESEARCH+'compactness-referee/peer230-contract-review.json');full=js(RESEARCH+'disc-consequences-referee/peer230-combined-local-fullness.json');reg=reg_review['combinedNode']
 check('independent combined contracts remain exact approved fingerprints',sha(canon(reg))==REG_SHA and reg_review['combinedNodeSha256']==REG_SHA and sha(canon(full))==FULL_SHA and full['statement']==peer[FULL]['statement'] and full['assumptions']==peer[FULL]['assumptions'] and full['files']==ours[FULL]['files'])
 expected={k:v for k,v in peer.items() if k not in NODE_REM}
 for k in ours_changed-{REG,FULL}:expected[k]=ours[k]
 expected[REG]=reg;expected[FULL]=full
 current=js(M);live=nodes(current);ids=set(live);edges={(p,k) for k,n in live.items() for p in n['needs']};edge_names={p+'->'+k for p,k in edges};counts=dict(collections.Counter(n['status'] for n in live.values()))
 check('exact integrated 762-node record map; other five peer records exact',live==expected and len(live)==762 and counts=={'proved':616,'open':136,'conditional':10} and all(live[k]==peer[k] for k in peer_changed-ours_changed),{'nodes':len(live),'edges':len(edges),'statuses':counts,'differentFromExpected':sorted(k for k in set(expected)|ids if expected.get(k)!=live.get(k)),'peerOnlyFive':sorted(peer_changed-ours_changed)})
 check('exact shared native-neighborhood gate and corrected homotopy faces',live.get(REG)==reg and sha(canon(live[REG]))==REG_SHA and 'jointly OPEN native neighborhoods' in live[REG]['assumptions'] and 'identity face at zero neck' in live[REG]['assumptions'] and 'selected comparison limits at infinite neck' in live[REG]['assumptions'])
 protected=['continuation-analysis--parameter-sections','continuation-analysis--native-local-zeros','continuation-analysis--sections','continuation-homotopies--parameter-convergence-topology']
 check('protected native section/topology producers exact across all four versions',all(base[k]==ours[k]==peer[k]==live[k] for k in protected))
 def ancestors(nn):
  memo={};stack=set()
  def walk(k):
   if k in stack:raise ValueError('cycle '+k)
   if k not in nn:raise ValueError('missing prerequisite '+k)
   if k not in memo:
    stack.add(k);v=set()
    for p in nn[k]['needs']:v.add(p);v.update(walk(p))
    stack.remove(k);memo[k]=v
   return memo[k]
  for k in nn:walk(k)
  return memo
 oldanc=ancestors(peer);anc=ancestors(live);loss={k:sorted((oldanc[k]&ids)-anc[k]) for k in ids if (oldanc[k]&ids)-anc[k]};gain={k:sorted(anc[k]-(oldanc[k]&ids)) for k in ids if anc[k]-(oldanc[k]&ids)}
 allowed={'collar-coverage--disc-class-addition':sorted(['face-pregluing--disc-coherent-physical-equation','face-pregluing--disc-coherent-finite-energy']),'collar-coverage--disc-physical-jets':['face-pregluing--disc-coherent-finite-energy']}
 openids={k for k in ids if peer[k]['status']=='open'};root=current['meta']['proofRoot']
 check('DAG/target closure; all surviving Open prerequisites exact; only three reviewed Conditional bypasses',loss==allowed and not gain and all((oldanc[k]&openids)==(anc[k]&openids) for k in ids) and anc[root]|{root}==ids,{'lost':loss,'new':gain,'ancestorRelations':sum(map(len,anc.values()))})
 cond={k for k in ids if live[k]['status']=='conditional'};guard='pair-square--local-height-curvature'
 check('all ten Conditional records/guards and hSquare remain exact',len(cond)==10 and all(live[k]==peer[k] for k in cond) and live['vertex-zero']==peer['vertex-zero'] and guard in live['vertex-zero']['needs'] and live[guard]['status']=='open')
 aliases={k:[i for i in v if i not in NODE_REM] for k,v in data[PEER,M]['meta']['aliases'].items()};aliases={k:v for k,v in aliases.items() if v}
 check('active aliases preserve exact peer order, filtering only our retired eight',current['meta']['aliases']==aliases)
 # Actual byte comparisons, one hash-object batch: all 31 nonshared peer files including paper/evidence.
 pp=git('diff','--name-only',BASE,PEER).decode().splitlines();op=set(git('diff','--name-only',BASE,OURS).decode().splitlines());nonshared=sorted(set(pp)-op)
 def blobs(ref,paths):
  out={}
  for row in git('ls-tree','-r','-z',ref,'--',*paths).split(b'\0'):
   if row:
    info,path=row.split(b'\t');out[path.decode()]=info.decode().split()[2]
  return out
 ours_history='blueprint/atomic/history/native-proof-simplification-round2-20261210-before.json';pins=blobs(PEER,nonshared);pins.update(blobs(OURS,[ours_history]));paths=sorted(pins);got=git('hash-object','--stdin-paths',input=('\n'.join(paths)+'\n').encode()).decode().splitlines();actual=dict(zip(paths,got));bad=[p for p in paths if actual[p]!=pins[p]]
 check('all peer nonshared production/paper/history/evidence bytes and our original archive exact Git blobs',not bad and len(nonshared)==31,{'nonsharedPeerFiles':len(nonshared),'mismatch':bad,'bindings':{p:{'expected':pins[p],'actual':actual[p]} for p in paths}})
 changed_actual=git('diff','--name-only',PEER,'--').decode().splitlines();publication={'README.md','blueprint/README.md','leftover_plan.md'};production_bad=[p for p in changed_actual if not p.startswith(('blueprint/','docs/research/')) and p not in publication]
 check('ALL other tracked production/paper/controller/source files match peer working-tree bytes',not production_bad,production_bad)
 audit=js(A);oa=data[OURS,A];pa=data[PEER,A];catalogue=js(C);cat=nodes(catalogue);peer_cat=nodes(data[PEER,C]);our_cat=nodes(data[OURS,C]);dec=js(D)['nodes'];refs=js(MR)
 check('catalogue exact active map and all archived original records preserved',all(cat.get(k)==live[k] for k in ids) and set(cat)==set(peer_cat)==set(our_cat) and all(cat[k]==(our_cat[k] if k in NODE_REM else peer_cat[k]) for k in cat if k not in ids))
 check('atomic decisions, references and audit inventories consistent',set(dec)==set(cat) and all(dec[k]['action']==('keep' if k in ids else 'preserve-only') and dec[k].get('reason') for k in cat) and set(refs['nodes'])==ids and set(audit['activeContracts'])==ids and audit['activeNodeCount']==762 and audit['activeEdgeCount']==len(edges) and audit['statusCounts']==counts)
 # Exact reviewed provenance merge, independently derived from both immutable entries.
 # Only nodeSha, sourceChecks/reviewBasis union and PEER-first previousReview fallback may vary.
 def ordered_union(values):
  out=[];seen=set()
  for v in values:
   key=canon(v)
   if key not in seen:out.append(v);seen.add(key)
  return out
 integration_history='blueprint/atomic/history/native-proof-simplification-round2-peer230-20261210-before.json'
 full_authority=RESEARCH+'disc-consequences-referee/peer230-combined-local-fullness.json'
 review_bad=[]
 for k in ids:
  actual_review=audit['activeContracts'][k]
  if k in ours_changed:
   expected_review=dict(pa['activeContracts'][k]);our_review=oa['activeContracts'][k]
   expected_review['nodeSha256']=sha(canon(live[k]))
   expected_review['sourceChecks']=ordered_union(expected_review.get('sourceChecks',[])+our_review.get('sourceChecks',[]))
   expected_review['reviewBasis']=ordered_union(expected_review['reviewBasis']+our_review['reviewBasis']+[integration_history])
   if k==FULL:expected_review['reviewBasis']=ordered_union(expected_review['reviewBasis']+[full_authority])
   if 'previousReview' not in expected_review and 'previousReview' in our_review:expected_review['previousReview']=our_review['previousReview']
  else:expected_review=pa['activeContracts'][k]
  if actual_review!=expected_review:review_bad.append({'node':k,'fields':sorted(f for f in set(actual_review)|set(expected_review) if actual_review.get(f)!=expected_review.get(f))})
  if actual_review.get('nodeSha256')!=sha(canon(live[k])):review_bad.append({'node':k,'fields':['nodeSha256']})
 check('EXACT audit provenance merge: PEER and OURS source/review union; PEER-first historical pointer; no other field changes',not review_bad,{'errors':review_bad,'mergedEntries':len(ours_changed),'pointerRule':'Keep PEER previousReview when present, otherwise keep OURS; both original shared entries separately archived'})
 h=js(integration_history);touched=NODE_REM|ours_changed
 archive_ok=h['baseCommit']==BASE and h['ourCommit']==OURS and h['peerCommit']==PEER
 archive_ok &= h['peerRetiredOriginalNodes']=={k:peer[k] for k in NODE_REM} and h['peerChangedBeforeNodes']=={k:peer[k] for k in ours_changed}
 archive_ok &= h['peerOriginalAliases']==data[PEER,M]['meta']['aliases'] and h['peerOriginalDecisions']=={k:data[PEER,D]['nodes'][k] for k in touched} and h['peerOriginalMathReferences']=={k:data[PEER,MR]['nodes'][k] for k in touched} and h['peerOriginalSourceReviews']=={k:pa['activeContracts'][k] for k in touched}
 overlaps={k:{'base':base[k],'ours':ours[k],'peer':peer[k],'ourSourceReview':oa['activeContracts'][k],'peerSourceReview':pa['activeContracts'][k]} for k in [REG,FULL]}
 archive_ok &= h['overlappingBeforeVersions']==overlaps
 archive_ok &= h['initialHistory']=={'path':ours_history,'sha256':sha(read(ours_history))}
 peer_history='blueprint/atomic/history/v2-obligation-reduction-2653-before.json';archive_ok &= h['peerHistory']=={'path':peer_history,'sha256':sha(read(peer_history))}
 archive_ok &= h['peerFrozenFileSha256']=={Path(p).name:immutable_sha[PEER,p] for p in ['blueprint/frozen.json','blueprint/frozen.lock.json',FL,LA]}
 check('both complete immutable shared review lineages and all 29 PEER originals/aliases/decisions/references/reviews/frozen hashes archived exactly',archive_ok,{'peerOldRecords':len(touched),'sharedAuthorities':sorted(overlaps),'initialHistoryVerbatim':ours_history,'peerHistoryVerbatim':peer_history})
 sourcepins={**pa['sourceSha256'],**oa['sourceSha256']};source_conflict=[p for p in pa['sourceSha256'] if p in oa['sourceSha256'] and pa['sourceSha256'][p]!=oa['sourceSha256'][p]];extra=set(audit['sourceSha256'])-set(sourcepins)
 check('all prior peer/our source pins preserved without conflict; any additional pins current',not source_conflict and all(audit['sourceSha256'].get(p)==s for p,s in sourcepins.items()) and all(sha(read(p))==audit['sourceSha256'][p] for p in extra),{'preservedPins':len(sourcepins),'conflicts':source_conflict,'additionalPins':sorted(extra)})
 check('peer accepted top-level source audit entry and source bibliography exact',audit.get('v2ObligationReduction2653')==pa['v2ObligationReduction2653'] and refs['sources']==data[PEER,MR]['sources'] and refs['references']==data[PEER,MR]['references'])
 packet_bad=[]
 for name,packet in data[PEER,C].get('sourceEvidence',{}).items():
  now=catalogue.get('sourceEvidence',{}).get(name,{})
  if {k:v for k,v in packet.items() if k!='records'}!={k:v for k,v in now.items() if k!='records'}:packet_bad.append(name+':packet fields')
  old_records={r['path']:r for r in packet.get('records',[])};now_records={r['path']:r for r in now.get('records',[])}
  if not set(old_records)<=set(now_records):packet_bad.append(name+':missing source record')
  for p,r in old_records.items():
   n=now_records.get(p,{})
   if {k:v for k,v in r.items() if k!='activeSupport'}!={k:v for k,v in n.items() if k!='activeSupport'}:packet_bad.append(name+':source byte pin '+p)
   if n.get('activeSupport')!=([k for k in r['activeSupport'] if k not in NODE_REM] if 'activeSupport' in r else None):packet_bad.append(name+':unexpected active support '+p)
 check('all peer catalogue source records/pins retained; only retired active references removed',not packet_bad,packet_bad)
 def records(tree):
  nn={};ee={}
  def walk(x):
   c=x.get('attributes',{}).get('class')
   if c=='node':nn[x['attributes']['id'].removeprefix('node-')]=x;return
   if c=='edge':ee[next(i['text'] for i in x['children'] if i['tag']==NS+'title')]=x;return
   for i in x.get('children',[]):walk(i)
  walk(tree);return nn,ee
 fl=js(FL);pn,pe=records(data[PEER,FL]);nn,ee=records(fl);common=set(pe)&set(ee)
 check('all 762 retained frozen peer node objects and every retained peer arrow exact',set(nn)==ids and set(ee)==edge_names and all(nn[k]==pn[k] for k in ids) and all(ee[k]==pe[k] for k in common),{'retainedPeerArrows':len(common),'newArrows':len(set(ee)-set(pe)),'removedPeerArrows':len(set(pe)-set(ee))})
 def skeleton(x):
  if x.get('attributes',{}).get('class') in {'node','edge'}:return None
  return {**x,'children':[v for c in x.get('children',[]) if (v:=skeleton(c)) is not None]}
 areas=js(LA);parent=lambda d:{k:(a['id'],p['id']) for a in d['areas'] for p in a['panels'] for k in p['nodeIds']};pm=parent(areas);ppm=parent(data[PEER,LA]);members=[k for a in areas['areas'] for p in a['panels'] for k in p['nodeIds']]
 check('frozen viewport/panel drawings unchanged; exact old panel memberships',skeleton(fl)==skeleton(data[PEER,FL]) and set(pm)==ids and len(members)==len(ids) and all(pm[k]==ppm[k] for k in ids))
 def y(n):
  if n['tag']==NS+'ellipse':return float(n['attributes']['cy'])
  if n['tag']==NS+'polygon':
   ys=[float(p.split(',')[1]) for p in n['attributes']['points'].split()];return (min(ys)+max(ys))/2
  for c in n.get('children',[]):
   v=y(c)
   if v is not None:return v
 violations=[p+'->'+k for p,k in edges if pm[p]==pm[k] and not y(nn[p])<y(nn[k])]
 lock=js('blueprint/frozen.lock.json');frozen=js('blueprint/frozen.json');structure={'groups':current['meta']['groups'],'nodes':[{k:n[k] for k in ['id','title','group','needs']} for n in current['nodes']]}
 check('all within-panel arrows point downward; structure and lock digests exact',not violations and frozen==structure and lock['nodes']==762 and lock['edges']==len(edges) and all(sha(read('blueprint/'+p))==s for p,s in lock['files'].items()),violations)
 html=read('blueprint/index.html').decode();m=re.search(r'const data\s*=\s*',html);render=json.JSONDecoder().raw_decode(html[m.end():])[0];rn=nodes(render);generated={'sources','mathReferences','mathContext','mathReferenceNote'}
 check('actual HTML records/counts/current source digest exact',set(rn)==ids and all({k:v for k,v in rn[n].items() if k not in generated}==live[n] for n in ids) and dict(collections.Counter(n['status'] for n in render['nodes']))==counts and render['meta']['source_digest']==sha(read(M)))
 svg=read('blueprint/dependency_graph.svg').decode();xml=ET.fromstring(svg);sn={g.attrib['id'].removeprefix('node-'):g for g in xml.iter(NS+'g') if g.get('class')=='node'};se={g.find(NS+'title').text for g in xml.iter(NS+'g') if g.get('class')=='edge'};border_bad=[]
 for k,g in sn.items():
  ready=k in live and live[k]['status']=='open' and all(live[p]['status']=='proved' for p in live[k]['needs'])
  if g.get('data-inputs-formalized')!=str(ready).lower():border_bad.append(k)
 check('actual standalone/inline SVG inventories and all Open readiness attributes current',set(sn)==ids and se==edge_names and svg.strip() in html and not border_bad,{'nodes':len(sn),'arrows':len(se),'wrongReadiness':border_bad})
 out=repo/(RESEARCH+'preservation-referee');report={'schema':'independent-peer230-integration.v1','pass':all(c['pass'] for c in checks),'versions':{'base':BASE,'ours':OURS,'peer':PEER},'approvedCombinedNodeSha256':{REG:REG_SHA,FULL:FULL_SHA},'method':'Independent immutable Git object batches and stdlib data checks. Author migration/controller code neither imported nor invoked. Root explicitly authorized canonical-ready invocation. No builds/models/subagents.','checks':checks,'inputSha256':{p:sha(read(p)) for p in META+['blueprint/index.html','blueprint/dependency_graph.svg','blueprint/frozen.lock.json',ours_history,integration_history]}}
 out.mkdir(exist_ok=True,parents=True);(out/'peer230-verification.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
 lines=['# Independent PR230 integration preservation referee','',f'Verdict: **{"PASS" if report["pass"] else "NOT READY"}**. Immutable BASE `{BASE}`, OURS `{OURS}`, PEER `{PEER}`. This is a bounded integration/preservation check; no compiler, builder, author migration, model or subagent was invoked.','', '## Mathematical record preservation','',f'Observed {len(live)} actions: {counts.get("proved")} Formalized, {counts.get("open")} Open, {counts.get("conditional")} Conditional; {len(edges)} arrows. The expected record map is derived independently from the three Git commits and the separately approved exact two combined-node fingerprints, not from the writer script.','', '## Exact checks','']+[f'- {"PASS" if c["pass"] else "FAIL"}: {c["check"]}.' for c in checks]+['','## Limits','', 'This preserves existing mathematical reviews and source/receipt role identities. It does not infer mathematical acceptance from hashes, caches, Git objects or compiler receipts. The only approved bypasses are the same three Conditional application ancestors from the earlier round2 review; all surviving Open prerequisites remain. Exact source, history, viewport, node/arrow and render bindings are recorded in peer230-verification.json.']
 if not report['pass']:lines+=['','## Unresolved checks','']+[json.dumps(c,ensure_ascii=False) for c in checks if not c['pass']]
 (out/'peer230-report.md').write_text('\n'.join(lines)+'\n');print(json.dumps({'pass':report['pass'],'checks':len(checks),'failed':[c for c in checks if not c['pass']],'output':str(out)},ensure_ascii=False));return 0 if report['pass'] else 1
if __name__=='__main__':sys.exit(main())
