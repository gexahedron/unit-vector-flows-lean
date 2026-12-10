#!/usr/bin/env python3
"""Independent immutable peer preservation inventory; no project/controller imports or writes."""
from pathlib import Path
import collections,hashlib,json,subprocess,xml.etree.ElementTree as ET
REPO=Path('/Users/n.ulyanov/.codex/worktrees/native-proof-metadata-20261210/unit-vector-flows-lean')
OUT=Path(__file__).resolve().parent
BASE='61607d9d81dc6be81a988d753e797a2e6d5eaa59'
PEER='21ca3137619885117cfc1190e93abbbeec0471dd'
ID='continuation-maps--breaking-energy-convergence'
META=['blueprint/milestones.json','blueprint/evidence/complete-source-audit.json','blueprint/atomic/catalogue.json','blueprint/frozen.json','blueprint/frozen_layout.json','blueprint/frozen.lock.json','blueprint/layout_areas.json','blueprint/math-references.json','blueprint/atomic/manifest.json']
NS='{http://www.w3.org/2000/svg}'
def sha(x):return hashlib.sha256(x).hexdigest()
def canon(x):return json.dumps(x,ensure_ascii=False,sort_keys=True).encode()
def git(*args):return subprocess.check_output(['git','-C',str(REPO),*args])
def blobs(specs):
 raw=subprocess.run(['git','-C',str(REPO),'cat-file','--batch'],input=('\n'.join(specs)+'\n').encode(),stdout=subprocess.PIPE,check=True).stdout;pos=0;out={}
 for spec in specs:
  e=raw.index(b'\n',pos);h=raw[pos:e].decode().split();assert len(h)==3 and h[1]=='blob',h;start=e+1;n=int(h[2]);payload=raw[start:start+n];pos=start+n+1;out[spec]={'git_blob':h[0],'bytes':n,'sha256':sha(payload),'data':payload}
 return out
specs=[c+':'+p for c in [BASE,PEER] for p in META];raw=blobs(specs);old={p:json.loads(raw[BASE+':'+p]['data']) for p in META};new={p:json.loads(raw[PEER+':'+p]['data']) for p in META};a={n['id']:n for n in old[META[0]]['nodes']};b={n['id']:n for n in new[META[0]]['nodes']}
audit0=old[META[1]];audit=new[META[1]];catalogue0=old[META[2]];catalogue=new[META[2]];top='continuationEnergyConvergence5b52';accepted=audit[top]
newpins={p:s for p,s in audit['sourceSha256'].items() if p not in audit0['sourceSha256']};sourceblobs=blobs([PEER+':'+p for p in newpins]);source_binding={p:{'expected_sha256':s,**{k:v for k,v in sourceblobs[PEER+':'+p].items() if k!='data'},'hash_matches':s==sourceblobs[PEER+':'+p]['sha256']} for p,s in newpins.items()}
pub=accepted['ownedPublicationEvidence'];histpaths=[pub+'/'+x for x in ['original-action.json','publication.json','structural-revision.json']];refs={}
for role in ['verification','independentAcceptance','independentReview']:refs[role]=accepted[role]
for role in ['manifest','blob_receipt']:refs['durableEvidence.'+role]=accepted['durableEvidence'][role]
small=blobs([PEER+':'+p for p in histpaths+list({v['path'] for v in refs.values()})]);history={p:json.loads(small[PEER+':'+p]['data']) for p in histpaths};before=history[histpaths[0]]
evidence_refs={k:{**v,'current_git_blob':small[PEER+':'+v['path']]['git_blob'],'current_git_sha256':small[PEER+':'+v['path']]['sha256'],'bytes':small[PEER+':'+v['path']]['bytes'],'declared_sha_matches':small[PEER+':'+v['path']]['sha256']==v['sha256']} for k,v in refs.items()}
rawdiff=git('diff','--raw','--no-abbrev','--no-renames',BASE,PEER,'--').decode();delta=[]
for line in rawdiff.splitlines():
 meta,path=line.split('\t',1);m=meta.split();delta.append({'path':path,'status':m[4],'old_git_blob':m[2],'new_git_blob':m[3],'old_mode':m[0][1:],'new_mode':m[1]})
ids=[r['new_git_blob'] for r in delta if set(r['new_git_blob'])!={'0'}];sizes=subprocess.run(['git','-C',str(REPO),'cat-file','--batch-check=%(objectname) %(objecttype) %(objectsize)'],input=('\n'.join(ids)+'\n').encode(),stdout=subprocess.PIPE,check=True).stdout.decode();size_map={r[0]:(r[1],int(r[2])) for line in sizes.splitlines() if (r:=line.split())}
for row in delta:
 if row['new_git_blob'] in size_map:row['type'],row['bytes']=size_map[row['new_git_blob']]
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
A=ancestors(a);B=ancestors(b);edges0={(d,k) for k,n in a.items() for d in n['needs']};edges={(d,k) for k,n in b.items() for d in n['needs']}
def svg_objects(tree):
 nodes={};arrows={}
 def walk(x):
  at=x.get('attributes',{})
  if at.get('class')=='node':nodes[at['id'].removeprefix('node-')]=x;return
  if at.get('class')=='edge':arrows[next(c['text'] for c in x['children'] if c['tag']==NS+'title')]=x;return
  for c in x.get('children',[]):walk(c)
 walk(tree);return nodes,arrows
n0,e0=svg_objects(old['blueprint/frozen_layout.json']);n1,e1=svg_objects(new['blueprint/frozen_layout.json'])
def centre(x):
 at=x.get('attributes',{})
 if x['tag']==NS+'ellipse':return [at['cx'],at['cy']]
 if x['tag']==NS+'polygon':
  xy=[tuple(map(float,p.split(','))) for p in at['points'].split()];return [(min(x for x,y in xy)+max(x for x,y in xy))/2,(min(y for x,y in xy)+max(y for x,y in xy))/2]
 for c in x.get('children',[]):
  v=centre(c)
  if v is not None:return v
routes={k:{'frozen_object_sha256':sha(canon(v)),'exact_object':v} for k,v in e1.items() if k not in e0 or v!=e0[k]}
geometry={'node_object_sha256':{k:sha(canon(v)) for k,v in n1.items()},'node_centres':{k:centre(v) for k,v in n1.items()},'edge_object_sha256':{k:sha(canon(v)) for k,v in e1.items()},'changed_or_new_current_routes':routes,'removed_routes':{k:e0[k] for k in set(e0)-set(e1)},'moved_nodes':[k for k in n0 if centre(n0[k])!=centre(n1[k])],'changed_node_objects':[k for k in n0 if n0[k]!=n1[k]],'changed_retained_edge_objects':[k for k in set(e0)&set(e1) if e0[k]!=e1[k]],'layout_areas_byte_equal':raw[BASE+':blueprint/layout_areas.json']['data']==raw[PEER+':blueprint/layout_areas.json']['data']}
def skeleton(x):
 if x.get('attributes',{}).get('class') in ['node','edge']:return None
 return {**x,'children':[v for c in x.get('children',[]) if (v:=skeleton(c)) is not None]}
geometry['areas_viewport_transforms_exact']=skeleton(old['blueprint/frozen_layout.json'])==skeleton(new['blueprint/frozen_layout.json'])
panels={k:(area['id'],p['id']) for area in new['blueprint/layout_areas.json']['areas'] for p in area['panels'] for k in p['nodeIds']}
geometry['new_route_panel_checks']={d+'->'+k:{'prerequisite_panel':panels[d],'result_panel':panels[k],'same_panel':panels[d]==panels[k],'prerequisite_above':float(centre(n1[d])[1])<float(centre(n1[k])[1])} for d,k in edges-edges0}
oldpins=audit0['sourceSha256'];pinloss={p:s for p,s in oldpins.items() if audit['sourceSha256'].get(p)!=s};changed_nodes=[k for k in a if a[k]!=b.get(k)];oldreviews=audit0['activeContracts'];other_review_changes=[k for k in oldreviews if k!=ID and oldreviews[k]!=audit['activeContracts'].get(k)]
root=new[META[0]]['meta']['proofRoot'];meta_hashes={c:{p:{k:v for k,v in raw[c+':'+p].items() if k!='data'} for p in META} for c in [BASE,PEER]};before_checks={'original_action_exact_baseline':before['original_action']==a[ID],'original_review_exact_baseline':before['original_source_review']==oldreviews[ID],'original_action_hash_matches':before['original_action_sha256']==sha(canon(a[ID])),'new_current_guards_equal_publication':history[histpaths[1]]['conditionalOn']==b[ID]['conditionalOn'],'new_current_needs_equal_publication':history[histpaths[1]]['needs_after']==b[ID]['needs'],'original_needs_equal_publication':history[histpaths[1]]['needs_before']==a[ID]['needs']}
result={'kind':'immutable peer-preservation inventory; no requalification','baseline':BASE,'peer':PEER,'metadata_checkout':str(REPO),'metadata_heads_source':'Git blobs, never sparse working-tree absence','changed_active_ids':changed_nodes,'same_active_ID_inventory':set(a)==set(b),'graph_meta_exact':old[META[0]]['meta']==new[META[0]]['meta'],'energy_statement_assumptions_exact':all(a[ID][f]==b[ID][f] for f in ['statement','assumptions']),'energy_changed_fields':[f for f in set(a[ID])|set(b[ID]) if a[ID].get(f)!=b[ID].get(f)],'baseline_statuses':dict(collections.Counter(n['status'] for n in a.values())),'peer_statuses':dict(collections.Counter(n['status'] for n in b.values())),'peer_nodes':len(b),'base_edges':len(edges0),'peer_edges':len(edges),'arrows_removed':sorted(d+'->'+k for d,k in edges0-edges),'arrows_added':sorted(d+'->'+k for d,k in edges-edges0),'DAG':True,'exact_full_target_closure':B[root]|{root}==set(b),'target':root,'old_source_pin_count':len(oldpins),'current_source_pin_count':len(audit['sourceSha256']),'old_pin_regressions':pinloss,'new_source_pins':source_binding,'all_new_source_pin_Git_bytes_match':all(v['hash_matches'] for v in source_binding.values()),'accepted_top_key':top,'new_top_keys':sorted(set(audit)-set(audit0)),'other_active_review_changes':other_review_changes,'catalogue_sourceEvidence_new_keys':sorted(set(catalogue['sourceEvidence'])-set(catalogue0['sourceEvidence'])),'catalogue_sourceEvidence_exact':catalogue['sourceEvidence']==catalogue0['sourceEvidence'],'old_reviewFiles_exact':audit['reviewFiles']==audit0['reviewFiles'],'before_history_checks':before_checks,'acceptance_reference_bindings':evidence_refs,'official_run_preserved':accepted['official_run'],'original_artifact_preserved':accepted['artifact'],'delta_path_counts':dict(collections.Counter(r['status'] for r in delta)),'delta_Lean_source_counts':dict(collections.Counter(r['status'] for r in delta if r['path'].endswith('.lean'))),'delta_paths':delta,'metadata_object_hashes':meta_hashes,'proof_body_or_artifact_requalification':False,'canonical_changes':False,'network_build_cache_git_mutation':False}
(OUT/'inventory.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');(OUT/'geometry.json').write_text(json.dumps(geometry,ensure_ascii=False,indent=2)+'\n');(OUT/'latest-source-pin-map.json').write_text(json.dumps(audit['sourceSha256'],indent=2)+'\n');(OUT/'latest-peer-record-and-acceptance.json').write_text(json.dumps({'node':b[ID],'catalogue_node':next(n for n in catalogue['nodes'] if n['id']==ID),'active_source_review':audit['activeContracts'][ID],'accepted_top_key':accepted},ensure_ascii=False,indent=2)+'\n');(OUT/'exact-before-history.json').write_text(json.dumps(history,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k in ['changed_active_ids','baseline_statuses','peer_statuses','peer_nodes','base_edges','peer_edges','arrows_removed','arrows_added','exact_full_target_closure','old_source_pin_count','current_source_pin_count','old_pin_regressions','all_new_source_pin_Git_bytes_match','other_active_review_changes','catalogue_sourceEvidence_exact','old_reviewFiles_exact','before_history_checks','delta_path_counts','delta_Lean_source_counts']},indent=2));print('geometry summary',{k:v for k,v in geometry.items() if k in ['moved_nodes','changed_node_objects','changed_retained_edge_objects','layout_areas_byte_equal']})
