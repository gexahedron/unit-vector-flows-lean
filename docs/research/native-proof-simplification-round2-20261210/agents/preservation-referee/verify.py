#!/usr/bin/env python3
"""Independent, read-only round2 preservation referee; imports no project code."""
import argparse, collections, hashlib, json, re, subprocess, sys, xml.etree.ElementTree as ET
from pathlib import Path
BASE='1d8a17ec916043f8c7684540c8d99a6339b47725'
RETIRED={
 'collar-coverage--disc-native-continuity','collar-coverage--disc-recovery-smoothing',
 'continuation-analysis--parameter-chart-cover','continuation-homotopies--composition-total-energy',
 'continuation-homotopies--parameter-compactification','continuation-homotopies--parameter-fixed-index-energy',
 'face-pregluing--disc-corrections','uniform-right-inverse'}
META=['blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/atomic/decisions.json',
 'blueprint/math-references.json','blueprint/evidence/complete-source-audit.json',
 'blueprint/frozen.json','blueprint/frozen_layout.json','blueprint/layout_areas.json','blueprint/frozen.lock.json']
PACKET='docs/research/native-proof-simplification-round2-20261210/agents/preservation-referee'
NS='{http://www.w3.org/2000/svg}'
def sha(x): return hashlib.sha256(x).hexdigest()
def canonical(x): return json.dumps(x,ensure_ascii=False,sort_keys=True).encode()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,default=Path.cwd());ap.add_argument('--output',type=Path);args=ap.parse_args();repo=args.repo.resolve();out=args.output or repo/PACKET
 def git(*args):return subprocess.check_output(['git',*args],cwd=repo)
 def read(p):return (repo/p).read_bytes()
 def jread(p):return json.loads(read(p))
 # One immutable object batch; no subprocess per source file.
 p=subprocess.Popen(['git','cat-file','--batch'],cwd=repo,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
 raw,_=p.communicate((''.join(BASE+':'+x+'\n' for x in META)).encode());assert p.returncode==0
 pos=0;old={};old_bytes={}
 for path in META:
  e=raw.index(b'\n',pos);header=raw[pos:e].decode().split();assert len(header)==3 and header[1]=='blob',header
  size=int(header[2]);payload=raw[e+1:e+1+size];pos=e+size+2;old_bytes[path]=payload;old[path]=json.loads(payload)
 cur={x:jread(x) for x in META};results=[]
 def check(name,condition,details=None):results.append({'check':name,'pass':bool(condition),'details':details})
 a={n['id']:n for n in old[META[0]]['nodes']};b={n['id']:n for n in cur[META[0]]['nodes']};live=set(b);ret=set(a)-live
 changed=sorted(k for k in live if b[k]!=a.get(k));counts=dict(collections.Counter(n['status'] for n in b.values()));edges={(d,k) for k,n in b.items() for d in n['needs']};old_edges={(d,k) for k,n in a.items() for d in n['needs']}
 check('exact eight Open retirements; no added action',ret==RETIRED and live<=set(a) and all(a[k]['status']=='open' for k in ret),{'retired':sorted(ret),'added':sorted(live-set(a))})
 check('counts and changed-record partition',len(b)==763 and counts=={'proved':615,'open':138,'conditional':10} and len(edges)==2049 and len(changed)==21 and len(live)-len(changed)==742,{'nodes':len(b),'statuses':counts,'edges':len(edges),'changed':changed,'unchanged':len(live)-len(changed)})
 check('no surviving status promotions',all(a[k]['status']==b[k]['status'] for k in live))
 def ancestry(nodes):
  memo={};active=set()
  def walk(k):
   if k in active:raise ValueError('cycle '+k)
   if k not in nodes:raise ValueError('missing prerequisite '+k)
   if k in memo:return memo[k]
   active.add(k);v=set()
   for d in nodes[k]['needs']:v.add(d);v.update(walk(d))
   active.remove(k);memo[k]=v;return v
  for k in nodes:walk(k)
  return memo
 aa=ancestry(a);bb=ancestry(b);loss={k:sorted((aa[k]&live)-bb[k]) for k in live if (aa[k]&live)-bb[k]};gain={k:sorted(bb[k]-(aa[k]&live)) for k in live if bb[k]-(aa[k]&live)}
 allowed_loss={
  'collar-coverage--disc-class-addition':sorted(['face-pregluing--disc-coherent-physical-equation','face-pregluing--disc-coherent-finite-energy']),
  'collar-coverage--disc-physical-jets':['face-pregluing--disc-coherent-finite-energy']}
 check('DAG and exact reviewed three Conditional-application bypasses ONLY',loss==allowed_loss and not gain,{'lost':loss,'permittedByIndependentSourceReview':allowed_loss,'new':gain,'survivingAncestorRelations':sum(map(len,bb.values()))})
 old_open={k for k in live if a[k]['status']=='open'}
 check('EVERY original surviving Open prerequisite EXACTLY preserved',all((aa[k]&old_open)==(bb[k]&old_open) for k in live))
 root=cur[META[0]]['meta']['proofRoot'];check('entire active graph lies in target closure',bb[root]|{root}==live,{'root':root,'closureNodes':len(bb[root]|{root})})
 producers=['continuation-analysis--sections','continuation-analysis--parameter-sections','continuation-analysis--native-local-zeros','continuation-homotopies--parameter-convergence-topology']
 check('native section and topology producer records unchanged',all(a[k]==b[k] for k in producers),producers)
 conditional=[k for k in live if b[k]['status']=='conditional'];check('all ten Conditional records and guards unchanged',len(conditional)==10 and all(a[k]==b[k] for k in conditional),sorted(conditional))
 guard='pair-square--local-height-curvature';check('vertex-zero retains exact hSquare guard',a['vertex-zero']==b['vertex-zero'] and guard in b['vertex-zero']['needs'] and b[guard]['status']=='open' and a[guard]==b[guard],{'guard':guard,'guardStatus':b[guard]['status'],'hSquareOccurrences':json.dumps(b['vertex-zero']).count('hSquare')})
 hist=jread('blueprint/atomic/history/native-proof-simplification-round2-20261210-before.json');touched=set(changed)|ret
 cat0={n['id']:n for n in old[META[1]]['nodes']};cat={n['id']:n for n in cur[META[1]]['nodes']};dec0=old[META[2]]['nodes'];dec=cur[META[2]]['nodes'];refs0=old[META[3]]['nodes'];refs=cur[META[3]]['nodes'];audit0=old[META[4]];audit=cur[META[4]]
 check('archive binds exact immutable base and all 29 touched old records',hist['baseCommit']==BASE and set(hist['originalNodes'])==touched and all(hist['originalNodes'][k]==a[k] for k in touched))
 check('archive preserves exact old decisions/references/source reviews',all(hist['originalDecisions'].get(k)==dec0[k] and hist['originalMathReferences'].get(k)==refs0[k] and hist['originalSourceReviews'].get(k)==audit0['activeContracts'][k] for k in touched))
 check('archive preserves old aliases and frozen file hashes',hist['originalAliases']==old[META[0]]['meta']['aliases'] and all(hist['frozenFileSha256'].get(Path(path).name)==sha(old_bytes[path]) for path in ['blueprint/frozen.json','blueprint/frozen_layout.json','blueprint/frozen.lock.json','blueprint/layout_areas.json']))
 check('catalogue retains all originals and exact live records',set(cat)==set(cat0) and all(cat[k]==b[k] for k in live) and all(cat[k]==cat0[k] for k in set(cat)-live) and all(cat[k]==a[k] for k in ret),{'catalogueNodes':len(cat)})
 check('all relevance decisions and active references remain complete',set(dec)==set(cat) and all(dec[k]['action']==('keep' if k in live else 'preserve-only') and dec[k].get('reason') for k in cat) and set(refs)==live and all(refs[k]==refs0[k] for k in live))
 old_packets=old[META[1]]['sourceEvidence'];packets=cur[META[1]]['sourceEvidence'];packet_bad=[]
 for name,packet in old_packets.items():
  now=packets.get(name,{})
  if {k:v for k,v in packet.items() if k!='records'}!={k:v for k,v in now.items() if k!='records'}:packet_bad.append(name+':metadata')
  rr={r['path']:r for r in packet.get('records',[])};nn={r['path']:r for r in now.get('records',[])}
  if set(rr)!=set(nn):packet_bad.append(name+':record inventory')
  for path,r in rr.items():
   n=nn.get(path,{})
   if {k:v for k,v in r.items() if k!='activeSupport'}!={k:v for k,v in n.items() if k!='activeSupport'}:packet_bad.append(name+':source byte pin:'+path)
   if n.get('activeSupport')!=([k for k in r['activeSupport'] if k not in ret] if 'activeSupport' in r else None):packet_bad.append(name+':active support:'+path)
 check('source bibliography and historical source pins preserved',cur[META[3]]['sources']==old[META[3]]['sources'] and cur[META[3]]['references']==old[META[3]]['references'] and set(old_packets)==set(packets) and not packet_bad,{'packets':len(packets),'allowedChange':'activeSupport removes precisely retired IDs','errors':packet_bad})
 hashes={}
 def filehash(path):
  if path not in hashes:hashes[path]=sha(read(path)) if (repo/path).is_file() else None
  return hashes[path]
 mismatches={p:{'expected':s,'actual':filehash(p)} for p,s in audit['sourceSha256'].items() if filehash(p)!=s}
 check('all old source pins preserved; additions and all current hashes valid',all(audit['sourceSha256'].get(p)==s for p,s in audit0['sourceSha256'].items()) and not mismatches,{'oldEntries':len(audit0['sourceSha256']),'addedExistingSources':sorted(set(audit['sourceSha256'])-set(audit0['sourceSha256'])),'entries':len(audit['sourceSha256']),'mismatches':mismatches})
 support=jread('blueprint/evidence/native-proof-simplification-round2-20261210/source-bindings.json');bad={p:s for p,s in support['sources'].items() if filehash(p)!=s};review_bad={} if filehash('blueprint/evidence/native-proof-simplification-round2-20261210/mathematics.md')==support['mathematicalReviewSha256'] else {'mathematics.md':'SHA256 mismatch'}
 check('round2 source and referee bindings match bytes',support['baseCommit']==BASE and not bad and not review_bad and support['freshCompilationClaimed'] is False and not support['newLeanSources'],{'sourceEntries':len(support['sources']),'badSources':bad,'badReviews':review_bad})
 check('active audit inventory/counts/node hashes consistent',set(audit['activeContracts'])==live and audit['activeNodeCount']==763 and audit['activeEdgeCount']==2049 and audit['statusCounts']==counts and all(audit['activeContracts'][k]['nodeSha256']==sha(canonical(b[k])) for k in live))
 check('old unaffected active source reviews unchanged',all(audit['activeContracts'][k]==audit0['activeContracts'][k] for k in live-set(changed)))
 def svg_records(tree):
  nodes={};arrows={};other={}
  def walk(x):
   at=x.get('attributes',{});cl=at.get('class')
   if cl=='node':nodes[at['id'].removeprefix('node-')]=x;return
   if cl=='edge':
    title=next(c['text'] for c in x['children'] if c['tag']==NS+'title');arrows[title]=x;return
   if at.get('id') and at['id']!='graph0':other[at['id']]=x
   for c in x.get('children',[]):walk(c)
  walk(tree);return nodes,arrows,other
 n0,e0,o0=svg_records(old[META[6]]);n1,e1,o1=svg_records(cur[META[6]]);same_edges=set(e0)&set(e1);new_edges=set(e1)-set(e0)
 check('all 763 surviving frozen node objects EXACT',set(n1)==live and all(n1[k]==n0[k] for k in live))
 check('every old surviving arrow object EXACT',set(e1)=={d+'->'+k for d,k in edges} and all(e1[k]==e0[k] for k in same_edges),{'oldSurviving':len(same_edges),'new':len(new_edges),'removed':len(set(e0)-set(e1))})
 def skeleton(x):
  if x.get('attributes',{}).get('class') in ['node','edge']:return None
  return {**x,'children':[v for c in x.get('children',[]) if (v:=skeleton(c)) is not None]}
 check('frozen viewport/transforms and all area/panel drawings unchanged',skeleton(cur[META[6]])==skeleton(old[META[6]]))
 def panels(x):return {k:(area['id'],panel['id']) for area in x['areas'] for panel in area['panels'] for k in panel['nodeIds']}
 pm0=panels(old[META[7]]);pm=panels(cur[META[7]]);stripped=lambda x:[{**area,'panels':[{k:v for k,v in panel.items() if k!='nodeIds'} for panel in area['panels']]} for area in x['areas']]
 memberships=[k for area in cur[META[7]]['areas'] for panel in area['panels'] for k in panel['nodeIds']]
 check('panel-only membership deletions; each node stays in its old panel',set(pm)==live and len(memberships)==len(live) and all(pm[k]==pm0[k] for k in live) and stripped(cur[META[7]])==stripped(old[META[7]]))
 def y(node):
  def walk(x):
   if x['tag']==NS+'ellipse':return float(x['attributes']['cy'])
   if x['tag']==NS+'polygon':
    ys=[float(p.split(',')[1]) for p in x['attributes']['points'].split()];return (min(ys)+max(ys))/2
   for c in x.get('children',[]):
    v=walk(c)
    if v is not None:return v
  return walk(node)
 violations=[]
 for edge in e1:
  d,k=edge.split('->')
  if pm[d]==pm[k] and not y(n1[d])<y(n1[k]):violations.append(edge)
 new_samepanel=[edge for edge in new_edges if pm[edge.split('->')[0]]==pm[edge.split('->')[1]]]
 check('ALL within-panel arrows point prerequisite above result',not violations,{'newWithinPanel':sorted(new_samepanel),'violations':violations})
 lock=cur[META[8]];frozen=cur[META[5]];expect={'groups':cur[META[0]]['meta']['groups'],'nodes':[{k:n[k] for k in ['id','title','group','needs']} for n in cur[META[0]]['nodes']]}
 check('frozen structure and all three lock digests current',frozen==expect and lock['nodes']==763 and lock['edges']==2049 and all(filehash('blueprint/'+p)==s for p,s in lock['files'].items()))
 # Compare production tracked file blobs in one inventory; git diff checks actual worktree bytes.
 tracked=[x.split('\t',1)[1] for x in git('ls-tree','-r',BASE).decode().splitlines()]
 diff=git('diff','--name-only',BASE,'--').decode().splitlines();allowed=set(META)|{'blueprint/index.html','blueprint/dependency_graph.svg','blueprint/archived.html'}
 unexpected=[p for p in diff if p not in allowed and not p.startswith('docs/research/')]
 untracked=git('ls-files','--others','--exclude-standard').decode().splitlines();unexpected_new=[p for p in untracked if not p.startswith(('docs/research/','blueprint/evidence/native-proof-simplification-round2-20261210/')) and p!='blueprint/atomic/history/native-proof-simplification-round2-20261210-before.json']
 production=[p for p in tracked if not p.startswith(('blueprint/','docs/research/'))]
 check('no production/Lean/controller/template/paper byte changes',not unexpected and not unexpected_new,{'unchangedTrackedProductionFiles':len(production),'unchangedTrackedLeanFiles':sum(p.endswith('.lean') for p in tracked),'unexpectedTrackedChanges':unexpected,'unexpectedNewPaths':unexpected_new,'changedTrackedPaths':diff})
 # Read actual completed deliverables, without invoking the builder.
 html=read('blueprint/index.html').decode();svg=read('blueprint/dependency_graph.svg').decode();m=re.search(r'const data\s*=\s*',html);embedded,unused=json.JSONDecoder().raw_decode(html[m.end():]);sroot=ET.fromstring(svg)
 actual_nodes={g.attrib['id'].removeprefix('node-'):g for g in sroot.iter(NS+'g') if g.get('class')=='node'};actual_edges={g.find(NS+'title').text for g in sroot.iter(NS+'g') if g.get('class')=='edge'}
 actual_by_id={n['id']:n for n in embedded['nodes']};extra={'sources','mathReferences','mathContext','mathReferenceNote'};html_bad=[]
 for k,n in b.items():
  actual=actual_by_id.get(k,{})
  if {f:v for f,v in actual.items() if f not in extra}!=n:html_bad.append(k+':core')
  if actual.get('sources')!=[{'path':p,'sha256':filehash(p)} for p in n['files']]:html_bad.append(k+':sources')
  binding=refs[k]
  if actual.get('mathReferences')!=binding['references'] or actual.get('mathContext')!=binding['context'] or actual.get('mathReferenceNote')!=binding.get('note',''):html_bad.append(k+':math references')
 meta=embedded['meta'];core_meta=cur[META[0]]['meta'];allowed_meta={'generated','source_digest','math_reference_digest','bundledView','archivedView'}
 if any(meta.get(k)!=v for k,v in core_meta.items()) or set(meta)-set(core_meta)!=allowed_meta:html_bad.append('metadata fields')
 if meta.get('source_digest')!=filehash('blueprint/milestones.json') or meta.get('math_reference_digest')!=filehash('blueprint/math-references.json'):html_bad.append('input digests')
 public_sources={k:{f:v for f,v in source.items() if f in {'author','title','edition','url','linkType'}} for k,source in cur[META[3]]['sources'].items()}
 check('actual HTML core metadata, source hashes and reference bindings exact',set(actual_by_id)==live and len(embedded['nodes'])==len(live) and not html_bad and embedded.get('mathReferences')==cur[META[3]]['references'] and embedded.get('mathSources')==public_sources,{'htmlSha256':sha(html.encode()),'errors':html_bad,'generatedFields':'Only existing builder additions: sources and math bindings; generated/source/reference digests and historical navigation metadata'})
 check('actual standalone and inline SVG inventories exact',set(actual_nodes)==live and actual_edges==set(e1) and svg.strip() in html,{'svgNodes':len(actual_nodes),'svgEdges':len(actual_edges),'svgSha256':sha(svg.encode())})
 bold_bad=[]
 for k,g in actual_nodes.items():
  if k not in b:bold_bad.append(k);continue
  ready=b[k]['status']=='open' and all(b[d]['status']=='proved' for d in b[k]['needs'])
  if g.get('data-inputs-formalized')!=str(ready).lower():bold_bad.append(k)
 check('actual Open readiness borders recomputed honestly',not bold_bad,{'wrong':bold_bad,'readyOpenNodes':sum(b[k]['status']=='open' and all(b[d]['status']=='proved' for d in b[k]['needs']) for k in b)})
 verification={'schema':'independent-round2-preservation-referee.v1','baseCommit':BASE,'headAtRead':git('rev-parse','HEAD').decode().strip(),'scriptSha256':sha(Path(__file__).read_bytes()),'method':'independent stdlib code and immutable Git blobs; no migration/controller imports or builds','reviewedBypassScope':'Root corrected-ready instruction: same unchanged C/smooth parents directly use exact checked ordinary_regional_zero_equation and per-stage finiteEnergy; ONLY the three enumerated Conditional ancestors may be bypassed' ,'checks':results,'pass':all(r['pass'] for r in results),'inputSha256':{p:filehash(p) for p in META+['docs/research/native-proof-simplification-round2-20261210/agents/disc-consequences-referee/direct-consumer-inline-review.md','docs/research/native-proof-simplification-round2-20261210/agents/disc-consequences-referee/direct-consumer-source-bindings.json']},'retired':sorted(ret),'newEdges':sorted(new_edges)}
 out.mkdir(parents=True,exist_ok=True);(out/'verification.json').write_text(json.dumps(verification,ensure_ascii=False,indent=2)+'\n')
 lines=['# Independent round2 preservation referee','',f'Verdict: **{"PASS" if verification["pass"] else "NOT READY"}**. Independently checked against immutable Git base `{BASE}` in the isolated reconstruct checkout. Author migration was neither imported nor invoked; no compilation, build, model or subagent consultation was used.','',f'Observed candidate: {len(b)} nodes; {counts.get("proved")} Formalized, {counts.get("open")} Open, {counts.get("conditional")} Conditional; {len(edges)} arrows. {len(changed)} changed surviving records; {len(live)-len(changed)} unchanged.','', '## Graph and contract preservation','']
 groups=[(0,9,'Archive, catalogue and source evidence'),(9,19,'Frozen geometry, memberships and locks'),(19,26,'Actual built HTML and SVG'),(26,len(results),'Scope and reproducibility')]
 cursor=0
 for lower,upper,following in groups:
  for r in results[lower:upper]:lines.append(f'- {"PASS" if r["pass"] else "FAIL"}: {r["check"]}.')
  if following:lines+=['', '## '+following,'']
 lines+=['The only permitted ancestor omissions are the physical-equation and finite-energy Conditional application nodes at disc-class-addition, and finite-energy at disc-physical-jets. Their exact checked implications are applied directly from unchanged C/smooth parents. Both Conditional records remain unchanged and finite-energy remains explicit at disc-injectivity. No surviving Open prerequisite or new surviving ancestor is permitted. See the separately authored direct-consumer-inline-review.md whose exact hash is recorded in verification.json.','', 'This is a preservation/inventory referee, not a second proof of each mathematical reduction or a fresh Lean acceptance claim. Mathematical contract reviews remain the independently authored review packets. Run the adjacent verify.py with --repo pointing at this checkout; its only writes are its assigned verification.json/report.md outputs. All check details, immutable input hashes, retired IDs and new-arrow IDs are in verification.json.']
 if not verification['pass']:lines += ['','## Unresolved checks','']+[json.dumps(r,ensure_ascii=False) for r in results if not r['pass']]
 (out/'report.md').write_text('\n'.join(lines)+'\n');print(json.dumps({'pass':verification['pass'],'checks':len(results),'failed':[r for r in results if not r['pass']],'output':str(out)},ensure_ascii=False));return 0 if verification['pass'] else 1
if __name__=='__main__':sys.exit(main())
