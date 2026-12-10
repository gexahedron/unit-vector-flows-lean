from pathlib import Path
from collections import Counter
from datetime import datetime,timezone
import hashlib,json,copy,re,difflib,xml.etree.ElementTree as ET

r=Path('/workspace/scratch/f3f967baf236/repo')
v=r/'docs/validation/cylindrical-continuation-energy-f3f9'
d=r/'.lean-ci/blueprint-main540-durable'
t=d/'tree';b=d/'reviewed-open-baseline'
A='cylindrical-continuation-energy';K='cylindricalContinuationEnergyF3f9'
PEER='generic-topology--escape-from-unique-limits'
PREFIX='docs/validation/cylindrical-continuation-energy-f3f9/'
MAIN='5407699b889da9a8896fc87f6ba8559024d188ba'
PROOF='a28a9a0d9208e82a3b438a48ca3500458aa3a452'
def ident(p):
 raw=p.read_bytes()
 return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def load(p):return json.loads(p.read_bytes())
def record(path,base=t):return {'path':path,**ident(base/path)}
def changed(a,z):return sorted(k for k in set(a)|set(z) if a.get(k)!=z.get(k))
def scalar_diff(a,z,p=''):
 if isinstance(a,dict) and isinstance(z,dict):
  out=[]
  assert set(a)==set(z),p
  for k in sorted(a):out.extend(scalar_diff(a[k],z[k],p+'/'+k.replace('~','~0').replace('/','~1')))
  return out
 if isinstance(a,list) and isinstance(z,list):
  assert len(a)==len(z),p
  out=[]
  for i,(x,y) in enumerate(zip(a,z)):out.extend(scalar_diff(x,y,p+'/'+str(i)))
  return out
 return [] if a==z else [{'path':p,'old':a,'new':z}]
def pin_file(name,h):
 p=v/name;assert ident(p)['sha256']==h,name
 return load(p)
pin=pin_file('promotion-input-pin-main540.json','a4bbb7823d5ac30428359c0cf4a0abb55ba5af188cef9733404b77d3e5aaa1fc')
inputs=pin_file('integration-input-review-extension-5407699.json','e10acfccf3dc473a310ea27f2c2693c4d049fcf20f52dc466e6e2f1e9a88e8a1')
plan=pin_file('accepted-shared-rebase-patch-plan-main540.json','26477da901e7c42d8b17b2c638d5f28da28444ed74868ad1cd23bfdc5281f984')
manifest=pin_file('shared-publication-manifest-main540.json','4da5be67fdbfda36152f06320c1eccf0d37f4dc53b109a48de9e29ce2a4e61f9')
assert pin['main_commit']==inputs['integration_main_commit']==manifest['review_base_commit']==MAIN
assert pin['proof_source_commit']==inputs['accepted_proof_source_commit']==manifest['proof_source_commit']==PROOF
assert pin['integration_review']['sha256']==ident(v/'integration-input-review-extension-5407699.json')['sha256']
assert pin['integration_review']['path']==PREFIX+'integration-input-review-extension-5407699.json'
assert ident(v/'promote_blueprint_reviewed_main.py')['sha256']=='546b54aa56b6d38dae047e3c90f61bf3cc179847e64b4bd5d9485b557a44cd42'
build=pin_file('normal-blueprint-promoted-main540.json','142f65fca295ce8743d3178383ad8c24f1917b6523a8704e6a04f87c0eabda20')
open_build=pin_file('normal-blueprint-open-main540.json','ad16536050a16a46822dc5434ceb6ba1351e76830e7e2fc40fb70aca140b07d6')
for name,q in [('normal-blueprint-open-main540.log',open_build),('normal-blueprint-promoted-main540.log',build)]:
 assert q['main_commit']==MAIN and q['exit_code']==0 and q['command'][1:]==['blueprint/build.py']
 assert Path(q['command'][0]).name=='python3' and q['cwd']==str(t)
 assert ident(v/name)=={'bytes':q['log']['bytes'],'sha256':q['log']['sha256'],'git_blob':q['log']['git_blob_sha1']}
 assert ident(t/'blueprint/build.py')=={'bytes':q['builder']['bytes'],'sha256':q['builder']['sha256'],'git_blob':q['builder']['git_blob_sha1']}
 assert q['builder']['sha256']==pin['builder_sha256']=='fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3'
 assert '748 nodes' in (v/name).read_text() and '2019 arrows' in (v/name).read_text()
receipt=pin_file('metadata-promotion-receipt-main540.json','69678a70560a29b0199db735c5371605d4290ed31fee72233146d5d28baf3891')
assert receipt['integration_base']==MAIN and receipt['proof_source']==PROOF and receipt['action']==A
for p,h in pin['metadata_sha256'].items():
 assert ident(b/p)['sha256']==h and ident(d/'before-energy-promotion'/p)['sha256']==h
 assert ident(b/p)==inputs['metadata'][p]==receipt['metadata'][p]['before']
 assert ident(t/p)==receipt['metadata'][p]['after']
for p,h in pin['geometry_sha256'].items():
 assert ident(t/p)['sha256']==h and ident(t/p)==inputs['geometry'][p]
paths=['blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/evidence/complete-source-audit.json']
m0,c0,a0=[load(b/p) for p in paths];m,c,a=[load(t/p) for p in paths]
assert changed(m0,m)==['nodes'];assert changed(c0,c)==['nodes','sourceEvidence']
assert changed(a0,a)==sorted(['activeContracts','sourceSha256','reviewFiles','statusCounts',K])
N0={z['id']:z for z in m0['nodes']};N={z['id']:z for z in m['nodes']}
assert list(N0)==list(N) and len(N)==len(m['nodes'])==748
assert [k for k in N0 if N0[k]!=N[k]]==[A]
for x,y in [(m0,m),(c0,c)]:
 assert [z['id'] for z in x['nodes']]==[z['id'] for z in y['nodes']]
 assert all(p==q or p['id']==A for p,q in zip(x['nodes'],y['nodes']))
old=load(v/'original-action.json')['action'];assert N0[A]==old==inputs['original_action']==receipt['before']
node=N[A];assert node==receipt['after'];assert changed(old,node)==['evidence','files','status']
assert all(node[k]==z for k,z in old.items() if k not in ['evidence','files','status'])
assert node['status']=='proved' and next(z for z in c['nodes'] if z['id']==A)==node
assert N0[PEER]==N[PEER] and N[PEER]['status']=='proved'
assert len(old['needs'])==5 and all(N[z]['status']=='proved' for z in old['needs'])
assert sum(len(z['needs']) for z in N.values())==2019
before_counts=dict(Counter(z['status'] for z in N0.values()));after_counts=dict(Counter(z['status'] for z in N.values()))
assert before_counts=={'proved':611,'open':127,'conditional':10}==pin['status_counts']==receipt['before_counts']
assert after_counts=={'proved':612,'open':126,'conditional':10}==receipt['after_counts']==manifest['status_counts']
assert set(c['sourceEvidence'])-set(c0['sourceEvidence'])=={K}
assert all(c['sourceEvidence'].get(k)==z for k,z in c0['sourceEvidence'].items())
packet=c['sourceEvidence'][K]
assert set(a['activeContracts'])==set(a0['activeContracts']) and changed(a0['activeContracts'],a['activeContracts'])==[A]
assert all(a['sourceSha256'].get(k)==z for k,z in a0['sourceSha256'].items())
assert all(a['reviewFiles'].get(k)==z for k,z in a0['reviewFiles'].items()) and a['statusCounts']==after_counts
accept=pin_file('actual-full-contract-acceptance-a28.json','f8be2ec08b659369070a6cd13d9d60d094c4291248753263b2e300927fdb6b57')
verify=pin_file('run-48502473923/verification-report.json','e1bb5b5eb20cebf40264e1da1076af8bc08feda415e67decc7b59f195ebe1e7a')
assert packet['scope']==accept['mathematical_contract']
assert packet['proofSourceCommit']==verify['source_commit']==PROOF and packet['integrationBaseCommit']==MAIN
assert packet['requiredPublicDeclarations']==sorted(verify['audit']['required_public_full_types']) and len(packet['requiredPublicDeclarations'])==17
assert len(packet['records'])==8;owned=[z['path'] for z in packet['records']]
assert len(set(owned))==8 and node['files']==old['files']+owned
assert set(a['sourceSha256'])-set(a0['sourceSha256'])==set(owned)
for z in packet['records']:
 p=z['path'];assert p.startswith('JainFirst/Unconditional/CylindricalContinuationEnergy/') and z['activeSupport']==[A]
 assert z['sourceSha256']==verify['source_control_sha256'][p]==a['sourceSha256'][p]==ident(t/p)['sha256']==ident(r/p)['sha256']
 assert (t/p).stat().st_nlink==1
report_keys=['verification','providerAuthentication','originalContractReview','exportedContractReview','generatedDefinitionReview','auditExtraction','integrationCompatibility']
added_reviews={};separately_required_review_files=[]
for key in report_keys:
 q=packet[key];assert ident(r/q['path'])=={k:q[k] for k in ['bytes','sha256','git_blob']}
 if (t/q['path']).exists():
  assert (t/q['path']).read_bytes()==(r/q['path']).read_bytes()
 else:
  assert key=='integrationCompatibility' and q['path']==PREFIX+'integration-input-review-extension-5407699.json'
  separately_required_review_files.append(q)
 added_reviews['../'+q['path']]=q['sha256']
assert packet['integrationCompatibility']['path']==PREFIX+'integration-input-review-extension-5407699.json'
assert {k:z for k,z in a['reviewFiles'].items() if k not in a0['reviewFiles']}==added_reviews
assert len(a['activeContracts'][A]['sourceChecks'])==11
old_accepted=load(r/'.lean-ci/blueprint-main21ca-durable/tree/blueprint/milestones.json')
assert next(z for z in old_accepted['nodes'] if z['id']==A)==node
consumers=[z['id'] for z in m['nodes'] if A in z['needs']]
assert len(consumers)==4 and all(N[x]['status']=='open' for x in consumers)
for z in inputs['new_required_peer_inputs']:
 assert ident(t/z['path'])=={k:z[k] for k in ['bytes','sha256','git_blob']}
 assert z['git_blob']==z['upstream_git_blob']
ns={'s':'http://www.w3.org/2000/svg'}
sv0=(b/'blueprint/dependency_graph.svg').read_text();sv=(t/'blueprint/dependency_graph.svg').read_text()
x0=ET.fromstring(sv0);x=ET.fromstring(sv);assert x0.attrib==x.attrib
G0={g.get('id'):g for g in x0.findall('.//s:g',ns)};G={g.get('id'):g for g in x.findall('.//s:g',ns)}
assert list(G0)==list(G)
assert sum(g.get('class')=='node' for g in G.values())==748
assert sum(g.get('class')=='edge' for g in G.values())==2019
target='node-'+A;tr0=G0[target];tr=G[target];normal=copy.deepcopy(tr)
normal.set('data-inputs-formalized',tr0.get('data-inputs-formalized'))
link0=tr0.find('.//s:a',ns);link=normal.find('.//s:a',ns);assert link is not None;link.attrib=dict(link0.attrib)
shape0=tr0.find('.//s:ellipse',ns);shape=normal.find('.//s:ellipse',ns);assert shape is not None
assert {k:z for k,z in shape0.attrib.items() if k not in ['fill','stroke','stroke-width']}=={k:z for k,z in shape.attrib.items() if k not in ['fill','stroke','stroke-width']}
for k in ['fill','stroke','stroke-width']:shape.set(k,shape0.get(k))
assert ET.tostring(normal)==ET.tostring(tr0)
replace=copy.deepcopy(x)
for parent in replace.iter():
 for i,e in enumerate(list(parent)):
  if e.get('id')==target:parent.remove(e);parent.insert(i,copy.deepcopy(tr0))
assert ET.tostring(replace)==ET.tostring(x0)
raw_diff=list(difflib.ndiff(sv0.splitlines(),sv.splitlines()))
removed=[z[2:] for z in raw_diff if z.startswith('- ')];added=[z[2:] for z in raw_diff if z.startswith('+ ')]
assert len(removed)==len(added)==3
assert removed[0].startswith('<g id="'+target+'"') and added[0].startswith('<g id="'+target+'"')
assert removed[1].startswith('<g id="a_'+target+'"') and added[1].startswith('<g id="a_'+target+'"')
assert removed[2].startswith('<ellipse ') and added[2].startswith('<ellipse ')
html=[]
for base,svg in [(b,sv0),(t,sv)]:
 s=(base/'blueprint/index.html').read_text();match=re.search(r'const data\s*=\s*',s);assert match
 data,end=json.JSONDecoder().raw_decode(s[match.end():]);prefix=s[:match.end()];suffix=s[match.end()+end:]
 svg_matches=re.findall(r'<svg\b[\s\S]*?</svg>',s);assert len(svg_matches)==1
 assert svg_matches[0]==re.search(r'<svg\b[\s\S]*?</svg>',svg).group()
 shell=re.sub(r'<svg\b[\s\S]*?</svg>','<svg-review-placeholder/>',prefix)+'<json-review-placeholder/>'+suffix
 html.append((data,shell))
D0,D=html[0][0],html[1][0]
assert changed(D0,D)==['meta','nodes'] and changed(D0['meta'],D['meta'])==['generated','source_digest']
assert D0['meta']['source_digest']==ident(b/'blueprint/milestones.json')['sha256']
assert D['meta']['source_digest']==ident(t/'blueprint/milestones.json')['sha256']
stamp=datetime.fromisoformat(D['meta']['generated'])
assert datetime.fromisoformat(build['start_utc'])<=stamp<=datetime.fromisoformat(build['end_utc'])
assert [z['id'] for z in D0['nodes']]==[z['id'] for z in D['nodes']]
P0={z['id']:z for z in D0['nodes']};P={z['id']:z for z in D['nodes']}
assert [k for k in P0 if P0[k]!=P[k]]==[A] and changed(P0[A],P[A])==['evidence','files','sources','status']
ready0=sum(z['status']=='open' and all(N0[y]['status']=='proved' for y in z['needs']) for z in N0.values())
ready=sum(z['status']=='open' and all(N[y]['status']=='proved' for y in z['needs']) for z in N.values())
assert (ready0,ready)==(9,8)
expected=html[0][1]
for label,n0,n1 in [('Formalized',611,612),('Open',127,126),('Open with formalized inputs',9,8)]:
 oldtxt=label+' ('+str(n0)+')';newtxt=label+' ('+str(n1)+')'
 assert expected.count(oldtxt)==1;expected=expected.replace(oldtxt,newtxt)
assert expected==html[1][1]
for p in ['blueprint/archived.html','blueprint/bundled.html','blueprint/README.md']:
 assert (b/p).read_bytes()==(t/p).read_bytes()
refs0=load(b/'blueprint/math-references.json');refs=load(t/'blueprint/math-references.json')
assert ident(b/'blueprint/math-references.json')['git_blob']=='c5e42669fd38d950efbf9ce632ea2cd6a7482246'
ref_changes=scalar_diff(refs0,refs)
expected_changes=[{k:z[k] for k in ['path','old','new']} for z in plan['manuscript_reference_changes']]
assert sorted(ref_changes,key=lambda z:z['path'])==sorted(expected_changes,key=lambda z:z['path']) and len(ref_changes)==20
assert refs0['nodes']==refs['nodes'] and len(refs['nodes'])==748
assert refs0['sources']['manuscript']['pages']==refs['sources']['manuscript']['pages']==54
old_refs=load(r/'.lean-ci/blueprint-main21ca-durable/tree/blueprint/math-references.json')
peer_ref_delta=scalar_diff(old_refs,refs)
assert len(peer_ref_delta)==1 and peer_ref_delta[0]['path']=='/nodes/'+PEER+'/note'
assert refs['references']==old_refs['references'] and refs['sources']==old_refs['sources']
paper_pins={'paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex':'ce3c9f37c6a992f444f145feb05bf99528cd0f0411f355720f7cf1df90cfc8d1','paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf':'dad11f7d1c6fc2a44b4ea1f03631f0363c06e3a5d6a71c4b468ca417086b3647'}
for p,h in paper_pins.items():assert ident(t/p)['sha256']==h
assert ident(v/'manuscript-reference-review-d855-convention.json')['sha256']=='42a0096b024dc9a383d2e76696b2c8a6f7c966cbb18b800b7cd3e87a6e5925ae'
base_readme=(b/'README.md').read_text();new_readme=(t/'README.md').read_text()
assert ident(b/'README.md')['git_blob']=='6f8d940703f5468b2d23dfdeef6973cffaffc410'
paragraph=plan['readme']['paragraph_exact'];anchor=plan['readme']['accepted_following_paragraph_exact']
assert len(paragraph.encode())==913 and hashlib.sha256(paragraph.encode()).hexdigest()==plan['readme']['paragraph_sha256']
old_count='748 actions and 2019 arrows: 611 Formalized, 127 Open and 10 Conditional'
new_count='748 actions and 2019 arrows: 612 Formalized, 126 Open and 10 Conditional'
assert base_readme.count(old_count)==1 and base_readme.count(anchor)==1 and paragraph not in base_readme
expected=base_readme.replace(old_count,new_count,1).replace(anchor,paragraph+'\n\n'+anchor,1)
assert expected==new_readme and new_readme.count(paragraph)==1
shared=['README.md','blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/evidence/complete-source-audit.json','blueprint/math-references.json','blueprint/index.html','blueprint/dependency_graph.svg',*paper_pins]
assert [z['path'] for z in manifest['files']]==shared
for z in manifest['files']:
 assert ident(t/z['path'])=={'bytes':z['bytes'],'sha256':z['sha256'],'git_blob':z['git_blob_sha1']}
assert manifest['active_nodes']==748 and manifest['active_edges']==2019
preflight=pin_file('promotion-preflight-main540.json','2b77e66e1ec5ed326c199995419e24aa14f2f4d980a055344d9acf0be34d74b7')
assert preflight['metadata_sha256_unchanged']==pin['metadata_sha256'] and preflight['initial_attempt_wrote_metadata'] is False
review={
 'schema':'cylindrical-energy-final-integration-review/v2',
 'reviewer':'/root/final_review','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
 'status':'accepted-exact-main540-target-only-promotion-normal-build-and-generated-output',
 'review_base_commit':MAIN,'accepted_proof_source_commit':PROOF,'prepared_tree':str(t),
 'shared_file_manifest':record(PREFIX+'shared-publication-manifest-main540.json',r),
 'seven_changed_publication_paths':shared[:7],'two_previously_published_paper_paths_reused':shared[7:],
 'normal_build':record(PREFIX+'normal-blueprint-promoted-main540.json',r),
 'normal_build_log':record(PREFIX+'normal-blueprint-promoted-main540.log',r),
 'normal_open_build':record(PREFIX+'normal-blueprint-open-main540.json',r),
 'promotion_receipt':record(PREFIX+'metadata-promotion-receipt-main540.json',r),
 'preflight_record':record(PREFIX+'promotion-preflight-main540.json',r),
 'input_pin':record(PREFIX+'promotion-input-pin-main540.json',r),
 'integration_input_review':record(PREFIX+'integration-input-review-extension-5407699.json',r),
 'actual_mathematical_acceptance':packet['originalContractReview'],'actual_verifier':packet['verification'],
 'metadata_review':{
  'nodes':748,'arrows':2019,'counts_before':before_counts,'counts_after':after_counts,
  'added_or_removed_nodes':[],'changed_nodes':[A],'changed_target_fields':['status','files','evidence'],
  'original_statement_assumptions_and_all_other_fields_preserved':True,
  'original_five_prerequisites':old['needs'],'all_original_prerequisites_proved':True,
  'original_source_paths_preserved':old['files'],'all747_peer_records_preserved_exactly':True,
  'compact_escape_peer_record_retained':N[PEER],
  'all2019_arrow_endpoints_order_and_geometry_preserved':True,
  'four_consumers_unchanged_and_still_open':consumers,'source_evidence_added':[K],
  'all_existing_source_evidence_source_hashes_review_hashes_and_other_audit_sections_preserved':True,
  'actual_source_records':packet['records'],'new_review_hash_entries':added_reviews,
  'all17_required_public_heads_match_actual_packet':True,'scope_matches_actual_full_contract_acceptance':True,
  'target_node_equals_previously_accepted_main21_target':True,'representative_source_checks':11},
 'input_preservation':{
  'upstream_metadata_baselines_authenticated_by_git_blob_and_sha256':inputs['metadata'],
  'builder':record('blueprint/build.py'),'generic_promoter':record(PREFIX+'promote_blueprint_reviewed_main.py',r),
  'frozen_geometry':{p:ident(t/p) for p in pin['geometry_sha256']},
  'new_required_peer_inputs_rehashed':[record(z['path']) for z in inputs['new_required_peer_inputs']],
  'all_eight_owned_sources_rehashed_against_actual_accepted_packet':True,
  'seven_bound_acceptance_and_compatibility_reports_rehashed':True,
  'review_files_absent_from_thin_tree_and_required_separately_in_final_publication':separately_required_review_files,
  'prior_unchanged_input_coverage':'The authenticated input-preservation chain in integration-input-review-extension-5407699.json is reused. This bounded final delta review does not claim a fresh full-repository build or blanket rehash of all historical inputs.'},
 'generated_review':{
  'svg_groups':len(G),'svg_nodes':748,'svg_arrows':2019,'svg_only_changed_node':A,
  'svg_raw_removed_lines':removed,'svg_raw_added_lines':added,
  'all_other_svg_bytes_and_geometry_preserved':True,'html_inline_svg_equals_reviewed_standalone_svg':True,
  'html_changes':{'meta':['generated','source_digest'],'nodes':[A],'target_fields':['status','files','evidence','sources'],
   'static_legend_counts':{'Formalized':[611,612],'Open':[127,126],'Conditional':[10,10],'Open with formalized inputs':[9,8]}},
  'html_generated_timestamp_within_actual_build':True,'html_source_digest_matches_exact_milestones':True,
  'all_other_html_shell_and_json_bytes_or_values_preserved':True,
  'archives_byte_identical':[record('blueprint/archived.html'),record('blueprint/bundled.html')],
  'upstream_blueprint_readme_byte_identical':record('blueprint/README.md'),'archived_actions':235},
 'manuscript':{
  'pages':54,'exact_previously_reviewed_candidate_reused':True,'tex_and_pdf':[record(p) for p in paper_pins],
  'reference_review':record(PREFIX+'manuscript-reference-review-d855-convention.json',r),
  'accepted_scalar_plan':record(PREFIX+'accepted-shared-rebase-patch-plan-main540.json',r),
  'reference_scalar_changes':ref_changes,'all_other_current_main_reference_fields_preserved':True,
  'all748_current_action_bindings_preserved':True,
  'peer_reference_change_retained':peer_ref_delta[0],
  'all_manuscript_reference_searches_and_sources_identical_to_prior_88_location_review':True,
  'repeat_pdf_compilation_or_visual_review_performed':False},
 'documentation':{
  'root_readme':record('README.md'),'original_upstream_root_readme':record('README.md',b),
  'root_readme_change':'Exactly the current count string and the accepted913-byte energy paragraph. All peer prose, including compact-escape acceptance, retained.',
  'energy_paragraph_bytes':913,'energy_paragraph_sha256':plan['readme']['paragraph_sha256']},
 'publication_constraints':[
  'The new integration-input-review-extension-5407699.json is hash-bound from repo/docs and must be added separately to the final remote tree at Git blob f1b7bc34ce3c7307644f5c700dc0cedab771d318. The thin builder tree does not contain this review file.',
  'Publish the exact seven changed shared outputs bound in the existing nine-file manifest. Reuse the exact previously published TeX/PDF and accepted evidence bytes.',
  'Preserve all other latest-main paths, including compact-escape evidence and source inputs. Any later main-input change needs a bounded compatibility extension.',
  'Actual Lean acceptance belongs to source a28 and run48502473923. Both current normal blueprint builds ran the unchanged builder; neither is a fresh Lean compilation of the integration commit.',
  'Only the original uniform-energy action is promoted. All separate fixed-index, regularity, compactification, gluing and whole Jain theorem obligations retain their recorded scope.',
  'This local shared-output verdict does not activate or accept any publisher workflow. Its new source, manifest, paths and parent pins require separate review.'],
 'reviewer_changed_proof_sources_preparation_trees_or_status':False,
 'review_program':{'path':PREFIX+'final-integration-review-main540.py',**ident(Path(__file__))}
}
out=v/'final-integration-review-main540.json'
with out.open('xb') as f:f.write((json.dumps(review,ensure_ascii=False,indent=2)+'\n').encode())
print(json.dumps({'status':review['status'],'report':record(PREFIX+'final-integration-review-main540.json',r),'counts':after_counts,'shared_manifest':review['shared_file_manifest'],'review_program':review['review_program']},indent=2))

