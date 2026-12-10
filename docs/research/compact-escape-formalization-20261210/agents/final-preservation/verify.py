#!/usr/bin/env python3
"""Independent sparse-aware status/history/render preservation; no author controller imports."""
from pathlib import Path
import ast,collections,hashlib,json,re,subprocess,xml.etree.ElementTree as ET
from html.parser import HTMLParser
ROOT=Path.cwd();OUT=ROOT/'docs/research/compact-escape-formalization-20261210/agents/final-preservation'
BASE='d9f78364c73ef0cad30deb0d00dab165621400d4';PEER='21ca3137619885117cfc1190e93abbbeec0471dd';SOURCE='8e342f9580bfc4bb190da0c334ca77a512af7f0f';ID='generic-topology--escape-from-unique-limits';ENERGY='continuation-maps--breaking-energy-convergence';KEY='compactEscapeFormalization20261210';NS='{http://www.w3.org/2000/svg}'
META=['blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/atomic/decisions.json','blueprint/math-references.json','blueprint/evidence/complete-source-audit.json','blueprint/atomic/manifest.json'];FROZEN=['blueprint/frozen.json','blueprint/frozen_layout.json','blueprint/layout_areas.json','blueprint/frozen.lock.json'];OWNED=['JainFirst/Analysis/CompactEscape.lean','JainFirst/Analysis/CompactEscapeAudit.lean','ci/lean/contributions/compact-escape-20261210.json']
CAPSULES={'blueprint/evidence/compact-escape-20261210/acceptance.json':'8a238a0d0bac708530aeab89b96b3fc5f3389101a324677165b6c7aa1e9e7e9b','blueprint/evidence/compact-escape-20261210/mathematics.md':'830b13880be9082b08d54ce7f9f5edb56bd1dc48f5e43a2150bc3a25d6b60336','blueprint/evidence/compact-escape-20261210/review.md':'1b154151f9165284c76a5b6128c8ea5dd0dc96191c470488d93cbdf644555eac'}
def sha(x):return hashlib.sha256(x).hexdigest()
def canon(x):return json.dumps(x,ensure_ascii=False,sort_keys=True).encode()
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT)
def batch(specs):
 raw=subprocess.run(['git','cat-file','--batch'],cwd=ROOT,input=('\n'.join(specs)+'\n').encode(),stdout=subprocess.PIPE,check=True).stdout;pos=0;out={}
 for spec in specs:
  e=raw.index(b'\n',pos);h=raw[pos:e].decode().split();assert len(h)==3 and h[1]=='blob',h;start=e+1;n=int(h[2]);out[spec]={'oid':h[0],'data':raw[start:start+n]};pos=start+n+1
 return out
specs=[BASE+':'+p for p in META+FROZEN+['blueprint/dependency_graph.svg']]+[SOURCE+':'+p for p in OWNED]+[':'+p for p in OWNED]
raw=batch(specs);old={p:json.loads(raw[BASE+':'+p]['data']) for p in META};cur={p:json.loads((ROOT/p).read_text()) for p in META};results=[]
def check(name,ok,details=None):results.append({'check':name,'pass':bool(ok),'details':details})
def filehash(path):return sha((ROOT/path).read_bytes())
a={n['id']:n for n in old[META[0]]['nodes']};b={n['id']:n for n in cur[META[0]]['nodes']};changed=[k for k in a if a[k]!=b.get(k)];counts=dict(collections.Counter(n['status'] for n in b.values()));edges={(d,k) for k,n in b.items() for d in n['needs']};old_edges={(d,k) for k,n in a.items() for d in n['needs']}
check('one original action Open to Formalized;747 other complete records exact',set(a)==set(b) and changed==[ID] and a[ID]['status']=='open' and b[ID]['status']=='proved',changed)
check('same exact statement, assumptions, needs and every other old field except status/files/evidence',all(a[ID].get(k)==b[ID].get(k) for k in set(a[ID])|set(b[ID]) if k not in {'status','files','evidence'}))
check('exact748 nodes/2019 arrows/611 Formalized127 Open10 Conditional',len(b)==748 and len(edges)==2019 and counts=={'proved':611,'open':127,'conditional':10},counts)
check('all prerequisite arrows and active ID inventory unchanged',edges==old_edges)
def ancestors(nodes):
 memo={};active=set()
 def visit(k):
  if k in active:raise ValueError('cycle '+k)
  if k in memo:return memo[k]
  active.add(k);v=set()
  for d in nodes[k]['needs']:v.add(d);v.update(visit(d))
  active.remove(k);memo[k]=v;return v
 for k in nodes:visit(k)
 return memo
anc=ancestors(b);root=cur[META[0]]['meta']['proofRoot'];check('DAG and complete748-action target closure',anc[root]|{root}==set(b))
check('all old graph meta preserved;only exact acceptance campaign added',all(cur[META[0]]['meta'].get(k)==v for k,v in old[META[0]]['meta'].items()) and set(cur[META[0]]['meta'])-set(old[META[0]]['meta'])=={KEY})
check('three parent-approved acceptance/mathematics/review capsules exact',all(filehash(p)==s for p,s in CAPSULES.items()))
accept=json.loads((ROOT/'blueprint/evidence/compact-escape-20261210/acceptance.json').read_text());check('accepted source identity remains8e and single generic action',accept['sourceCommit']==SOURCE and accept['action']==ID)
check('owned implementation/audit/contribution unchanged from8e including staged sparse inputs',all(raw[':'+p]['data']==raw[SOURCE+':'+p]['data'] and (not (ROOT/p).is_file() or (ROOT/p).read_bytes()==raw[SOURCE+':'+p]['data']) for p in OWNED))
nodehash=sha(canon(b[ID]));audit0=old[META[4]];audit=cur[META[4]];unaffected=set(b)-{ID}
check('all747 unaffected active source reviews exact',all(audit['activeContracts'][k]==audit0['activeContracts'][k] for k in unaffected))
check('all active source review node hashes and counts exact',set(audit['activeContracts'])==set(b) and all(audit['activeContracts'][k]['nodeSha256']==sha(canon(b[k])) for k in b) and audit['activeNodeCount']==748 and audit['activeEdgeCount']==2019 and audit['statusCounts']==counts)
expected_extra={p:sha(raw[SOURCE+':'+p]['data']) for p in OWNED[:2]};oldpins=audit0['sourceSha256'];check('all3192 old pins exact;only two8e owned-source additions =>3194',len(oldpins)==3192 and len(audit['sourceSha256'])==3194 and audit['sourceSha256']=={**oldpins,**expected_extra},expected_extra)
mut={'activeContracts','sourceSha256','statusCounts','reviewFiles'};check('every old accepted producer/top-level audit record preserved',all(audit.get(k)==v for k,v in audit0.items() if k not in mut) and set(audit)-set(audit0)=={KEY})
expected_review_add={p.removeprefix('blueprint/'):s for p,s in CAPSULES.items()};check('all old reviewFile bindings exact;only three capsule additions',audit['reviewFiles']=={**audit0['reviewFiles'],**expected_review_add})
meta_campaign=cur[META[0]]['meta'][KEY];check('meta/audit/manifest campaign agree with exact capsule/source/status scope',audit[KEY]==meta_campaign and cur[META[5]][KEY]==meta_campaign and meta_campaign['action']==ID and meta_campaign['sourceCommit']==SOURCE and meta_campaign['evidenceSha256']==CAPSULES and meta_campaign['statusBefore']=='open' and meta_campaign['statusAfter']=='proved')
cat0={n['id']:n for n in old[META[1]]['nodes']};cat={n['id']:n for n in cur[META[1]]['nodes']};check('catalogue exact active update and every other archived/live record preserved',set(cat)==set(cat0) and all(cat[k]==cat0[k] for k in cat if k!=ID) and cat[ID]==b[ID])
p0=old[META[1]]['sourceEvidence'];p1=cur[META[1]]['sourceEvidence'];check('no lost old sourceEvidence or activeSupport;only new action packet',all(p1.get(k)==v for k,v in p0.items()) and set(p1)-set(p0)=={KEY})
check('every unrelated decision/math reference exact',all(cur[META[2]]['nodes'].get(k)==v for k,v in old[META[2]]['nodes'].items() if k!=ID) and all(cur[META[3]]['nodes'].get(k)==v for k,v in old[META[3]]['nodes'].items() if k!=ID))
check('old global math sources/references preserved',all(cur[META[3]]['sources'].get(k)==v for k,v in old[META[3]]['sources'].items()) and all(cur[META[3]]['references'].get(k)==v for k,v in old[META[3]]['references'].items()))
check('old atomic manifest and acceptance scopes preserved',all(cur[META[5]].get(k)==v for k,v in old[META[5]].items()) and set(cur[META[5]])-set(old[META[5]])=={KEY})
history_path='blueprint/atomic/history/compact-escape-20261210-before.json';h=json.loads((ROOT/history_path).read_text());check('original Open node/catalogue/decision/references/source review/aliases archived exactly',h['originalNode']==a[ID] and h['originalCatalogueRecord']==cat0[ID] and h['originalDecision']==old[META[2]]['nodes'][ID] and h['originalMathReferences']==old[META[3]]['nodes'][ID] and h['originalSourceReview']==audit0['activeContracts'][ID] and h['originalAliases']==old[META[0]]['meta']['aliases'] and h['baselineGraphSha256']==sha(raw[BASE+':'+META[0]]['data']))
check('all four frozen structure/layout/lock files byte-identical toHEAD',all((ROOT/p).read_bytes()==raw[BASE+':'+p]['data'] for p in FROZEN))
# Preserve latest energy peer from the earlier independently pinned inventory.
peer_dir=Path('/Users/n.ulyanov/.codex/worktrees/reconstruct-open-obligation-reduction-20261210/unit-vector-flows-lean/docs/research/native-proof-simplification-next-20261210/agents/peer-energy-preservation')
peer_bytes=(peer_dir/'inventory.json').read_bytes();assert sha(peer_bytes)=='68e5553e74b1706aa1c0edd7a768451215d4ba5755a6e4abb3c1c31736997a98';peer=json.loads(peer_bytes);peer_snap=json.loads((peer_dir/'latest-peer-record-and-acceptance.json').read_text());peer_pins=json.loads((peer_dir/'latest-source-pin-map.json').read_text());peer_geo=json.loads((peer_dir/'geometry.json').read_text())
check('latest21ca energy Conditional node/full guards/review/acceptance exact',b[ENERGY]==peer_snap['node'] and audit['activeContracts'][ENERGY]==peer_snap['active_source_review'] and audit['continuationEnergyConvergence5b52']==peer_snap['accepted_top_key'] and all(audit['sourceSha256'].get(p)==s for p,s in peer_pins.items()))
def svg_json_objects(tree):
 ns={};es={}
 def walk(v):
  a=v.get('attributes',{})
  if a.get('class')=='node':ns[a['id'].removeprefix('node-')]=v;return
  if a.get('class')=='edge':es[next(c['text'] for c in v['children'] if c['tag']==NS+'title')]=v;return
  for c in v.get('children',[]):walk(c)
 walk(tree);return ns,es
frozen=json.loads((ROOT/'blueprint/frozen_layout.json').read_text());fn,fe=svg_json_objects(frozen);check('all748 positions/node objects and2019 latest peer route objects exact',{k:sha(canon(v)) for k,v in fn.items()}==peer_geo['node_object_sha256'] and {k:sha(canon(v)) for k,v in fe.items()}==peer_geo['edge_object_sha256'])
index={}
for row in git('ls-files','--stage','-z').split(b'\0'):
 if row:
  left,path=row.split(b'\t',1);parts=left.decode().split();index[path.decode()]=parts[1]
allowed_blue=set(META+[history_path,'blueprint/index.html','blueprint/dependency_graph.svg','blueprint/README.md']);peer_index_bad=[r['path'] for r in peer['delta_paths'] if r['path'] not in allowed_blue and index.get(r['path'])!=r['new_git_blob']]
diffs=git('diff','--name-only','HEAD','--').decode().splitlines();peer_work_bad=[p for p in diffs if p in {r['path'] for r in peer['delta_paths']} and p not in allowed_blue]
check('all peer source/proof/accepted payload Git identities preserved outside owned status/render overlay',not peer_index_bad and not peer_work_bad,{'index_errors':peer_index_bad,'worktree_errors':peer_work_bad})
blue_changed={p for p in diffs if p.startswith('blueprint/')};check('only intended tracked status metadata/render changes,plus separately authorized README prose',blue_changed<=allowed_blue,sorted(blue_changed))
protected=[p for p in diffs if not p.startswith(('docs/research/','blueprint/')) and p!='README.md'];check('no Lean/controller/config/template/paper mutation',not protected,protected)
packet=json.loads((ROOT/'docs/research/compact-escape-formalization-20261210/agents/blueprint-migration/summary.json').read_text());check('exact seven root-applied metadata/history outputs match frozen packet',set(packet['outputSha256'])==set(META+[history_path]) and all(filehash(p)==s for p,s in packet['outputSha256'].items()))
html=(ROOT/'blueprint/index.html').read_text();svg=(ROOT/'blueprint/dependency_graph.svg').read_text();m=re.search(r'const data\s*=\s*',html);embedded,_=json.JSONDecoder().raw_decode(html[m.end():]);rendered={n['id']:n for n in embedded['nodes']};extras={'sources','mathReferences','mathContext','mathReferenceNote'};html_bad=[]
for k,n in b.items():
 v=rendered.get(k,{})
 if {f:w for f,w in v.items() if f not in extras}!=n:html_bad.append(k+':record')
 if v.get('sources')!=[{'path':p,'sha256':audit['sourceSha256'][p]} for p in n['files']]:html_bad.append(k+':source hashes')
 refs=cur[META[3]]['nodes'][k]
 if v.get('mathReferences')!=refs['references'] or v.get('mathContext')!=refs['context'] or v.get('mathReferenceNote')!=refs.get('note',''):html_bad.append(k+':references')
check('actual HTML embeds every exact current node/source pin/math binding and input digests',set(rendered)==set(b) and not html_bad and embedded['meta'].get('source_digest')==filehash(META[0]) and embedded['meta'].get('math_reference_digest')==filehash(META[3]),html_bad)
xml=ET.fromstring(svg);nodes={g.get('id').removeprefix('node-'):g for g in xml.iter(NS+'g') if g.get('class')=='node'};arrows={g.find(NS+'title').text:g for g in xml.iter(NS+'g') if g.get('class')=='edge'};check('actual SVG/inline inventories exactly748 nodes2019 arrows',set(nodes)==set(b) and set(arrows)=={d+'->'+k for d,k in edges} and svg.strip() in html)
style=ast.parse((ROOT/'blueprint/build.py').read_text());colors=next(ast.literal_eval(n.value) for n in style.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='COLORS' for t in n.targets));palette_bad=[];ready_bad=[]
for k,g in nodes.items():
 ready=b[k]['status']=='open' and all(b[d]['status']=='proved' for d in b[k]['needs'])
 if g.get('data-inputs-formalized')!=str(ready).lower():ready_bad.append(k)
 for v in g.iter():
  if v.tag in {NS+'ellipse',NS+'polygon',NS+'path'}:
   fill,stroke=colors[b[k]['status']]
   if v.get('fill')!=fill or v.get('stroke')!=('#263341' if ready else stroke) or v.get('stroke-width')!=('3' if ready else '2' if k=='target' else '1'):palette_bad.append(k)
check('all actual status colors/borders exact and compact escape is green Formalized',not palette_bad and b[ID]['status']=='proved',sorted(set(palette_bad)))
check('ready Open iff every input Formalized;readiness recalculated',not ready_bad,{'bad':ready_bad,'ready_count':sum(b[k]['status']=='open' and all(b[d]['status']=='proved' for d in b[k]['needs']) for k in b)})
def etree_data(e,ignore=False):
 attrs=dict(e.attrib)
 if ignore:
  for k in ['fill','stroke','stroke-width','vector-effect','data-inputs-formalized',NS+'title','{http://www.w3.org/1999/xlink}title']:attrs.pop(k,None)
 return {'tag':e.tag,'attributes':attrs,'text':e.text,'tail':e.tail,'children':[etree_data(c,ignore) for c in e]}
oldxml=ET.fromstring(raw[BASE+':blueprint/dependency_graph.svg']['data']);oldnodes={g.get('id').removeprefix('node-'):g for g in oldxml.iter(NS+'g') if g.get('class')=='node'};oldarrows={g.find(NS+'title').text:g for g in oldxml.iter(NS+'g') if g.get('class')=='edge'}
check('actual render node geometry and every arrow route unchanged despite recoloring',all(etree_data(nodes[k],True)==etree_data(oldnodes[k],True) for k in nodes) and all(etree_data(v)==etree_data(oldarrows[k]) for k,v in arrows.items()))
header=re.search(r'<header\b.*?</header>',html,re.S);assert header
class Header(HTMLParser):
 def __init__(self):super().__init__();self.tags=[];self.text=[]
 def handle_starttag(self,tag,attrs):self.tags.append((tag,dict(attrs)))
 def handle_data(self,data):self.text.append(data)
hp=Header();hp.feed(header.group(0));headertext=' '.join(' '.join(hp.text).split());forbidden=re.search(r'Archived routes|\b(revision|producer|platform|replay|integration|verification)\b',headertext,re.I)
check('main header only title/status legend/area nav/zoom-fit;no revision/operational/archive prose',not forbidden and all(tag not in {'h2','p','a'} for tag,attrs in hp.tags) and {'zoom-out','zoom-in','fit','area-nav'}<={a.get('id') for t,a in hp.tags},headertext)
result={'schema':'independent-compact-escape-blueprint-preservation.v1','baseline':BASE,'merge_head':git('rev-parse','MERGE_HEAD').decode().strip(),'source':SOURCE,'peer_baseline':PEER,'action':ID,'checks':results,'pass':all(c['pass'] for c in results),'node_count':len(b),'edge_count':len(edges),'statuses':counts,'capsules':CAPSULES,'metadata_sha256':{p:filehash(p) for p in META+FROZEN+[history_path]},'node_sha256':nodehash,'actual_html_sha256':filehash('blueprint/index.html'),'actual_svg_sha256':filehash('blueprint/dependency_graph.svg'),'checker_sha256':sha(Path(__file__).read_bytes()),'method':'independent stdlib/Git reads; no author migration imported or invoked; no builds, Git/caches/canonical edits or proof requalification'}
(OUT/'verification.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');print(json.dumps({'pass':result['pass'],'checks':len(results),'failed':[c['check'] for c in results if not c['pass']]}))
raise SystemExit(0 if result['pass'] else 1)
