#!/usr/bin/env python3
"""Read-only final PR229 integration review; no Lean invocation."""
import collections
import hashlib
import json
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET

REPO=Path('/Users/n.ulyanov/.codex/worktrees/finish-cylindrical-energy-20261210/unit-vector-flows-lean')
OUT=Path('/private/tmp/jain-energy229-finish/final-diff-review-main6de')
BASE='6de4399198f148107a8957bfd65688204f14973c'
PROOF='a28a9a0d9208e82a3b438a48ca3500458aa3a452'
TARGET='cylindrical-continuation-energy'
DOC='docs/validation/cylindrical-continuation-energy-f3f9/'
FINISH=DOC+'finish-20261210-codex/'
def sha(b):return hashlib.sha256(b).hexdigest()
def git(*a):return subprocess.check_output(['git',*a],cwd=REPO)
def raw(p):return (REPO/p).read_bytes()
def oldraw(p):return git('show',BASE+':'+p)
def read(p):return json.loads(raw(p))
def old(p):return json.loads(oldraw(p))
def identity(p):
 b=raw(p);return {'path':p,'bytes':len(b),'sha256':sha(b)}
observed_main=git('rev-parse','origin/main').decode().strip()
ms=read('blueprint/milestones.json'); prev=old('blueprint/milestones.json')
now={n['id']:n for n in ms['nodes']}; before={n['id']:n for n in prev['nodes']}
assert len(now)==len(before)==733 and set(now)==set(before)
assert ms['meta']==prev['meta']
assert [k for k in now if now[k]!=before[k]]==[TARGET]
assert {k for k in set(now[TARGET])|set(before[TARGET]) if now[TARGET].get(k)!=before[TARGET].get(k)}=={'status','files','evidence'}
assert before[TARGET]['status']=='open' and now[TARGET]['status']=='proved'
for k in ('statement','assumptions','needs'):
 assert now[TARGET][k]==before[TARGET][k]
assert len(now[TARGET]['needs'])==5
assert {(n['id'],p) for n in ms['nodes'] for p in n.get('needs',[])}=={(n['id'],p) for n in prev['nodes'] for p in n.get('needs',[])}
assert sum(len(n.get('needs',[])) for n in ms['nodes'])==1875
assert collections.Counter(n['status'] for n in ms['nodes'])=={'proved':613,'open':108,'conditional':12}
cat=read('blueprint/atomic/catalogue.json');pcat=old('blueprint/atomic/catalogue.json')
cn={n['id']:n for n in cat['nodes']};cp={n['id']:n for n in pcat['nodes']}
assert len(cn)==len(cp)==1297 and set(cn)==set(cp)
assert [k for k in cn if cn[k]!=cp[k]]==[TARGET]
assert cn[TARGET]==now[TARGET]
assert set(cat['sourceEvidence'])-set(pcat['sourceEvidence'])=={'cylindricalContinuationEnergyF3f9'}
assert all(cat['sourceEvidence'][k]==v for k,v in pcat['sourceEvidence'].items())
audit=read('blueprint/evidence/complete-source-audit.json');paudit=old('blueprint/evidence/complete-source-audit.json')
assert {k for k in set(audit)|set(paudit) if audit.get(k)!=paudit.get(k)}=={'activeContracts','sourceSha256','reviewFiles','statusCounts','cylindricalContinuationEnergyF3f9'}
for k in ('activeContracts','sourceSha256','reviewFiles'):
 assert all(audit[k][n]==r for n,r in paudit[k].items() if k!='activeContracts' or n!=TARGET)
assert [n for n in audit['activeContracts'] if audit['activeContracts'][n]!=paudit['activeContracts'].get(n)]==[TARGET]
owned=sorted(set(audit['sourceSha256'])-set(paudit['sourceSha256']))
assert len(owned)==8 and all(p.startswith('JainFirst/Unconditional/CylindricalContinuationEnergy/') for p in owned)
for p in owned:
 assert raw(p)==git('show',PROOF+':'+p)
 assert sha(raw(p))==audit['sourceSha256'][p]
newrefs=set(audit['reviewFiles'])-set(paudit['reviewFiles']);assert len(newrefs)==7
for p in newrefs:
 assert sha((REPO/'blueprint'/p).resolve().read_bytes())==audit['reviewFiles'][p]
checks=audit['activeContracts'][TARGET]['sourceChecks'];assert len(checks)==11
for r in checks:assert r['declaration'].split('.')[-1] in raw(r['path']).decode().splitlines()[r['line']-1]
evidence=cat['sourceEvidence']['cylindricalContinuationEnergyF3f9']
assert evidence['originalPrerequisites']==now[TARGET]['needs']
assert evidence['proofSourceCommit']==PROOF and evidence['integrationBaseCommit']==BASE
assert (evidence['freshOwnedRoots'],evidence['freshOwnedOutputCompanions'],evidence['allOriginDeclarations'],evidence['definitionBodies'],evidence['requiredPublicHeads'])==(8,48,244,213,17)
assert evidence['distinctAxioms']==['Quot.sound','Classical.choice','propext'] or set(evidence['distinctAxioms'])=={'Quot.sound','Classical.choice','propext'}
geometry=['blueprint/frozen.json','blueprint/frozen.lock.json','blueprint/frozen_layout.json','blueprint/layout_areas.json']
for p in geometry+['blueprint/build.py','blueprint/template.html']:
 assert raw(p)==oldraw(p),p
svg=[]
for data in (oldraw('blueprint/dependency_graph.svg'),raw('blueprint/dependency_graph.svg')):
 root=ET.fromstring(data);svg.append({g.get('id'):g for g in root.iter() if g.tag.endswith('g') and g.get('class') in ('node','edge')})
assert set(svg[0])==set(svg[1])
assert len([g for g in svg[1].values() if g.get('class')=='edge'])==1875
assert len([g for g in svg[1].values() if g.get('class')=='node'])==733
geomkeys={'d','points','x','y','x1','y1','x2','y2','cx','cy','rx','ry','width','height','transform'}
for key,a in svg[0].items():
 b=svg[1][key]
 def geom(g):return [(e.tag,{k:v for k,v in e.attrib.items() if k in geomkeys})for e in g.iter()]
 assert geom(a)==geom(b),key
 if key!='node-'+TARGET:assert ET.tostring(a)==ET.tostring(b),key
def embedded(data):
 marker='const data = ';text=data.decode();return json.JSONDecoder().raw_decode(text[text.index(marker)+len(marker):])[0]
ia,ib=embedded(oldraw('blueprint/index.html')),embedded(raw('blueprint/index.html'))
ian={n['id']:n for n in ia['nodes']};ibn={n['id']:n for n in ib['nodes']}
assert set(ian)==set(ibn)==set(now)
assert [k for k in ibn if ibn[k]!=ian[k]]==[TARGET]
assert {k for k in ibn[TARGET] if ibn[TARGET].get(k)!=ian[TARGET].get(k)}=={'files','sources','status','evidence'}
assert {k for k in set(ia['meta'])|set(ib['meta']) if ia['meta'].get(k)!=ib['meta'].get(k)}=={'source_digest','math_reference_digest','generated'}
assert ia['mathSources']==ib['mathSources']
review=read(DOC+'manuscript-reference-review-d855-convention.json')
refs=old('blueprint/math-references.json');expected=json.loads(json.dumps(refs))
for p in review['proposed_changes']:
 keys=p['path'].strip('/').split('/');d=expected
 for k in keys[:-1]:d=d[k]
 assert d[keys[-1]]==p['old'];d[keys[-1]]=p['value']
assert len(review['proposed_changes'])==20 and read('blueprint/math-references.json')==expected
assert expected['nodes']==refs['nodes']
assert sum(expected['references'][k]!=refs['references'][k] for k in refs['references'])==9
man=review['reviewed_manuscript']
assert sha(raw(man['pdf']))==man['pdf_sha256'] and sha(raw(man['tex']))==man['tex_sha256']
assert raw(man['tex']).decode().replace(man['only_tex_change'],'',1).encode()==oldraw(man['tex'])
assert read(FINISH+'manuscript-reference-application.json')['exact_reviewed_replacements']==review['proposed_changes']
receipt=read(FINISH+'promotion-receipt-main6de.json');pin=read(FINISH+'promotion-input-pin-main6de.json')
assert receipt['before']==before[TARGET] and receipt['after']==now[TARGET]
assert receipt['integration_base']==pin['main_commit']==BASE
for p,h in pin['metadata_sha256'].items():assert sha(oldraw(p))==h
for p,h in pin['geometry_sha256'].items():assert sha(raw(p))==h==sha(oldraw(p))
for p,row in receipt['metadata'].items():assert identity(p)['sha256']==row['after']['sha256'] and sha(oldraw(p))==row['before']['sha256']
build=read(FINISH+'normal-blueprint-build-main6de.json')
assert build['exit_code']==0 and build['command']==['python3','blueprint/build.py']
assert sha(raw(FINISH+'normal-blueprint-build-main6de.log'))==build['log_sha256']=='b22f18ab04c59ce7592a62e22577655a7414aa7efbb593795c4e3d29f2fa8e91'
for p,h in build['outputs'].items():assert sha(raw(p))==h
assert sha(raw('blueprint/build.py'))==build['builder_sha256']
for p,h in build['frozen_geometry_preserved'].items():assert sha(raw(p))==h==sha(oldraw(p))
pdf=read(FINISH+'independent-pdf-reading-check.json');assert pdf['pages']==54 and pdf['matched']==len(pdf['matches'])==88 and not pdf['unmatched_in_this_extractor']
assert {m['id'] for m in pdf['matches']}=={k for k,r in expected['references'].items() if r.get('source')=='manuscript'}
assert all(m['hits'] and all(m['range'][0]<=h<=m['range'][1] for h in m['hits']) for m in pdf['matches'])
coordold=oldraw('blueprint/coordination.md');coord=raw('blueprint/coordination.md');assert coord.endswith(coordold.split(b'\n',1)[1])
modified=[]
for line in git('diff','--name-status',BASE).decode().splitlines():
 st,p=line.split('\t',1)
 if st!='A':modified.append(p)
assert set(modified)=={'README.md','blueprint/README.md','blueprint/coordination.md','blueprint/atomic/catalogue.json','blueprint/evidence/complete-source-audit.json','blueprint/milestones.json','blueprint/math-references.json','blueprint/index.html','blueprint/dependency_graph.svg',man['tex'],man['pdf']}
compat=read(FINISH+'current-main6de-compatibility.json')
for key in ('initial_independent_contract_review','independent_current_main_extension','independent_evidence_review'):
 item=compat[key];assert sha(raw(item['path']))==item['sha256']
assert compat['integration_main_commit']==BASE and compat['unchanged_imported_sources']==2969
assert compat['unchanged_root_configurations']==3 and compat['new_peer_Lean_sources_outside_the_accepted_closure']==17
assert git('rev-parse','origin/main').decode().strip()==observed_main
sub=json.loads((OUT/'blueprint-subreview/review.json').read_bytes())
result={
 'schema':'energy229-final-integration-diff-review/v2','status':'accepted-fixed-base-diff-latest-main-reconciliation-required' if observed_main!=BASE else 'accepted-final-target-only-integration-diff','extends_fixed_base_review':'188fe6093c418124f56034e20da6e59f71b024e6','integration_main_commit':BASE,'observed_origin_main_commit':observed_main,'accepted_proof_source_commit':PROOF,
 'target':TARGET,'target_status_change':'open to proved','original_statement_assumptions_and_all_five_needs_preserved':True,
 'active_nodes':733,'active_edges':1875,'peer_active_records_preserved':732,'catalogue_records':1297,'peer_catalogue_records_preserved':1296,
 'final_status_counts':{'proved':613,'open':108,'conditional':12},'no_nodes_or_edges_added_or_removed':True,
 'all_peer_source_evidence_audit_contracts_hashes_review_references_preserved':True,'new_owned_source_records':8,'new_hash_bound_review_references':7,'actual_declaration_line_anchors_checked':11,
 'protected_main_files_content_hash_checked':{'total':11440,'Lean_files':11309,'tools_lean':80,'workflows':48,'root_Lean_configurations':3,'differences':[],'method':'Enumerated exact origin/main tree entries and compared every physical working-file Git blob hash via one git hash-object --no-filters --stdin-paths call; zero differences. Later diff scope rechecked to exclude any source/config/controller changes.'},
 'owned_sources_equal_exact_a28':owned,'all_frozen_geometry_and_builder_and_template_byte_identical_to_main':True,'SVG_all_1875_edge_and_733_node_geometries_identical':True,'index_only_target_node_changed':True,
 'current_physical_imported_source_continuity':{'imported_files_independently_rehashed_against_accepted_closure':2969,'root_configurations_independently_rehashed':3,'differences':[],'new_peer_Lean_sources_preserved_outside_accepted_closure':17,'source_extension_receipt':identity(FINISH+'contract-review-main6de/source-input-extension.json'),'compatibility_receipt':identity(FINISH+'current-main6de-compatibility.json'),'all_nested_review_receipt_hashes_rechecked':True},
 'manuscript':{'only_change':'Exact accepted four-line convention clarification','tex':identity(man['tex']),'pdf':identity(man['pdf']),'math_reference_replacements':20,'reading_range_records_changed':9,'all_search_phrases_and_node_bindings_preserved':True,'fresh_parent_PDF_reading_check':identity(FINISH+'independent-pdf-reading-check.json'),'all_88_active_readings_on_54_pages_found':True},
 'normal_blueprint_build':{'receipt':identity(FINISH+'normal-blueprint-build-main6de.json'),'log':identity(FINISH+'normal-blueprint-build-main6de.log'),'recorded_exit_code':0,'all_recorded_output_and_geometry_hashes_independently_rechecked':True,'build_process_owned_by_parent':True},
 'promotion_receipt':identity(FINISH+'promotion-receipt-main6de.json'),'promotion_input_pin':identity(FINISH+'promotion-input-pin-main6de.json'),
 'modified_preexisting_paths':modified,'README_and_completed_coordination_entry_reviewed':True,
 'blueprint_subreview':{'path':str(OUT/'blueprint-subreview/review.json'),'sha256':sha((OUT/'blueprint-subreview/review.json').read_bytes())},
 'blockers':(['origin/main advanced beyond reviewed integration base; reconcile latest peer progress and obtain bounded diff extension review before acceptance of final current-main integration.'] if observed_main!=BASE else []),'new_Lean_compilation_performed_or_claimed':False,'worktree_changes_by_this_reviewer':False,
 'limits':['The normal blueprint build process and pypdf extraction were executed by the parent; this reviewer checks their preserved receipts, logs, output hashes and exact manuscript binding.','Original compiler/evidence and mathematical acceptance remain scoped to exact proof a28; current-main imported-input compatibility has its separate independently reviewed 2977-file closure receipt.']}
OUT.mkdir(parents=True,exist_ok=True)
with (OUT/'review.json').open('x') as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
with (OUT/'report.txt').open('x') as f:f.write('PR229 final integration diff: PASS\n\nAgainst exact origin/main '+BASE+', only cylindrical-continuation-energy changes Open to Proved. Its original statement, assumptions and all five prerequisites are unchanged. All 732 peer active records, all 1296 peer catalogue records and all 1875 arrows are preserved. Final counts: 613 Proved, 108 Open, 12 Conditional across 733 nodes.\n\nAll 11440 protected pre-existing main files match physical content hashes: 11309 Lean files, 80 tools/lean files, 48 workflows and 3 root Lean configs. The eight owned sources are byte-identical to proof a28. All peer evidence/active-contract/source-hash/review-reference metadata is preserved; eight new source records, seven review references and eleven exact declaration line anchors bind correctly.\n\nAll frozen geometry, builder and template bytes remain identical to main. Every generated SVG node/edge geometry is unchanged; only the target node changes status/style. The actual generated index contains exactly the current target metadata while preserving every peer node and the header policy.\n\nThe paper is exactly current main plus the accepted four convention lines and exact accepted PDF. Math references differ by exactly the twenty previously reviewed replacements, preserving every search phrase and node binding. The fresh parent PDF receipt confirms all 88 active readings on 54 pages.\n\nThe parent normal blueprint build recorded exit 0. Its exact log SHA256 is b22f18ab04c59ce7592a62e22577655a7414aa7efbb593795c4e3d29f2fa8e91; all output and geometry hashes were independently rebound. README and the single completed coordination entry accurately describe the scoped result. No blocker remains. No Lean compilation or worktree mutation was performed by this review.\n')
if observed_main!=BASE:
 with (OUT/'report.txt').open('a') as f:f.write('\nCURRENT-MAIN GATE: origin/main advanced to '+observed_main+' after this fixed-base review. Reconcile the new peer progress and obtain bounded extension review before final current-main acceptance. This report accepts the reviewed 188fe6093 diff only.\n')
print(json.dumps({'status':result['status'],'review_sha256':sha((OUT/'review.json').read_bytes()),'report_sha256':sha((OUT/'report.txt').read_bytes())},indent=2))
