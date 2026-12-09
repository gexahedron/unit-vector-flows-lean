#!/usr/bin/env python3
"""Read-only actual-candidate acceptance, separate from the executing root."""
import copy, hashlib, json, re, subprocess
from collections import Counter
from pathlib import Path
import xml.etree.ElementTree as ET
REPO=Path('/tmp/jain-a822-publication-repo')
EVIDENCE=Path('/tmp/jain-a822-local-final-review-complete')
OUT=Path('/tmp/jain-a822-actual-candidate-review')
BASE='128d6329c6db6250fc07e3546c201da1d8768262'
INPUT='50f2ea3f66a0060104d62bc20ee336ff7e37d478'
CANDIDATE='45cf3496d26e71fa563a9066cec4f1cd460eb5be'
TREE='7dfb98d7b98629b295f26a7d1c752192d9ef6e0b'
PROOF='e5c73b8dd1ce617983554552d2610fa97e990345'
ACTION='continuation-maps--breaking-physical-jets'
RECORD='continuationPhysicalJetsApplicationA822'
THREE=['blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/evidence/complete-source-audit.json']
FIVE=sorted(THREE+['blueprint/dependency_graph.svg','blueprint/index.html'])
GENERATED={'sources','mathReferences','mathContext','mathReferenceNote'}
def sha(b): return hashlib.sha256(b).hexdigest()
def require(ok,msg):
 if not ok: raise ValueError(msg)
def git(*a): return subprocess.check_output(['git',*a],cwd=REPO)
def blob(rev,path): return git('show',rev+':'+path)
def data(rev,path): return json.loads(blob(rev,path))
def tree(rev):
 result={}
 for row in git('ls-tree','-r','-z',rev).split(b'\0'):
  if row:
   header,name=row.split(b'\t',1); result[name.decode()]=tuple(header.decode().split())
 return result
replay=json.loads((EVIDENCE/'replay-result.json').read_bytes())
scope=json.loads((EVIDENCE/'blueprint-scope-final.json').read_bytes())
source=json.loads((EVIDENCE/'source-check.json').read_bytes())
payload_raw=Path('/workspace/scratch/a8220a01f8d9/replay-review/payload.json').read_bytes()
context_raw=Path('/tmp/jain-a822-replay-review/base-context-v2.json').read_bytes()
require(sha(payload_raw)=='588496ee8bb2c075f3339cb1882330c5d553e6d5686b8ffe833fed11b9ad98fe','Payload identity')
require(sha(context_raw)=='361015f74f3305a664f19771d07305c3a6f2681be19d35a30bf4b26cafb68b98','Context identity')
p,q=json.loads(payload_raw),json.loads(context_raw)
require(replay['candidate_commit']==scope['candidate_commit']==source['candidate_commit']==CANDIDATE,'Gate candidate identity')
require(replay['base_commit']==scope['base_commit']==source['main_commit']==BASE,'Gate main identity')
require(replay['source_commit']==source['input_commit']==INPUT,'Gate input identity')
require(replay['candidate_tree']==source['candidate_tree']==TREE==git('rev-parse',CANDIDATE+'^{tree}').decode().strip(),'Actual candidate tree')
require(git('rev-list','--parents','-n','1',CANDIDATE).decode().split()==[CANDIDATE,INPUT],'One-parent candidate')
require(scope['scope_check_passed'] is True and scope['expected_status']=='conditional','Actual scope gate')
require(source['status']=='actual-tree-and-source-identity-passed' and source['compiled_proof_commit']==PROOF,'Actual source-transfer gate')
require(sha(Path('/tmp/jain-a822-review/check_integration_source_a822_v3.py').read_bytes())==source['checker_script_sha256']=='23c26fabb4819352c2e10744a2f3c3c937681da74e7fdd5b5a54198315a4f627','Source checker identity')
require(sha(Path('/tmp/jain-a822-review/source_helper.py').read_bytes())==source['source_helper_sha256']=='956bbcc5466972cf7f6f750b6aebc06dddc8b28a63196bdac6cdb89e8324f9f2','Unchanged source helper')
require(replay['new_kernel_check_claimed'] is False and replay['binary_replica_claimed'] is False,'Acceptance scope')
bt,it,ct=tree(BASE),tree(INPUT),tree(CANDIDATE)
require(it.keys()==ct.keys() and sorted(k for k in it if it[k]!=ct[k])==FIVE,'Exact five-file candidate delta')
require(not bt.keys()-ct.keys() and sorted(k for k in bt if bt[k]!=ct[k])==FIVE,'All existing main files retained')
require(len(ct.keys()-bt.keys())==216,'Complete inherited additions')
for path,digest in [('blueprint/build.py',p['builderSha256']),(p['guardPath'],p['guardSha256'])]: require(sha(blob(CANDIDATE,path))==digest,'Immutable builder/guard')
for row in replay['files']:
 raw=blob(CANDIDATE,row['path'])
 require(sha(raw)==row['sha256'] and len(raw)==row['bytes'] and ct[row['path']][2]==row['git_blob_sha'],'Actual file binding: '+row['path'])
 require((EVIDENCE/'candidate'/row['path']).read_bytes()==raw,'Exported file binding')
for path,digest in q['expectedAfterStorageSha256'].items(): require(sha(blob(CANDIDATE,path))==digest,'Exact metadata expectation')
original=data(CANDIDATE,p['originalArchive'])
require(sha(blob(CANDIDATE,p['originalArchive']))==p['originalArchiveSha256'],'Archived original contract')
old_stores=[data(BASE,path) for path in THREE[:2]]
new_stores=[data(CANDIDATE,path) for path in THREE[:2]]
nodes={n['id']:n for n in new_stores[0]['nodes']}; target=nodes[ACTION]
mutable={'status','files','evidence','conditionalOn'}
owned=list(p['acceptanceRecordBeforeStorage']['sourceSha256'])
for before,after in zip(old_stores,new_stores):
 require([n['id'] for n in before['nodes']]==[n['id'] for n in after['nodes']],'Node inventory/order')
 require({k:v for k,v in before.items() if k!='nodes'}=={k:v for k,v in after.items() if k!='nodes'},'Store metadata')
 require(next(n for n in before['nodes'] if n['id']==ACTION)==original,'Full original target on current main')
 for a,b in zip(before['nodes'],after['nodes']):
  require(a==b if a['id']!=ACTION else b==target,'Peer changed or target stores diverged')
require({k:v for k,v in target.items() if k not in mutable}=={k:v for k,v in original.items() if k not in mutable},'Original mathematical fields')
require(target['status']=='conditional' and target['needs']==original['needs']==p['needs'],'Conditional and original ordered four needs')
require(target['files']==original['files']+owned and target['conditionalOn']==p['conditions'] and target['evidence']==p['nodeEvidence'],'Exact target update')
require(nodes['collar-coverage--disc-slice-preglue-closeness']['status']=='proved','Newer peer disc result')
require(any(nodes[n]['status']!='proved' for n in target['needs']),'Remaining prerequisite scope')
old_receipt,receipt=data(BASE,THREE[2]),data(CANDIDATE,THREE[2])
allowed={'activeContracts','sourceSha256','statusCounts',RECORD}
require({k:v for k,v in old_receipt.items() if k not in allowed}=={k:v for k,v in receipt.items() if k not in allowed},'Unrelated receipt data')
require(old_receipt['activeContracts'].keys()==receipt['activeContracts'].keys(),'Review inventory')
for k,v in old_receipt['activeContracts'].items():
 if k!=ACTION: require(receipt['activeContracts'][k]==v,'Peer review changed')
for path,digest in old_receipt['sourceSha256'].items(): require(receipt['sourceSha256'][path]==digest,'Prior source hash changed')
require(set(receipt['sourceSha256'])-set(old_receipt['sourceSha256'])==set(owned),'Exactly owned source additions')
old_review,review=old_receipt['activeContracts'][ACTION],receipt['activeContracts'][ACTION]
require(review['reviewBasis']==old_review['reviewBasis']+[RECORD],'Prior review history')
require(review['sourceChecks'][:len(old_review['sourceChecks'])]==old_review['sourceChecks'] and len(review['sourceChecks'])==len(old_review['sourceChecks'])+25,'Prior checks and exact append count')
expected_record=copy.deepcopy(p['acceptanceRecordBeforeStorage']); expected_record['publicationBaseCommit']=BASE; expected_record.update(p['storageClarification'])
require(receipt[RECORD]==expected_record,'Exact new receipt and storage clarification')
counts=dict(Counter(n['status'] for n in nodes.values()))
require(counts==receipt['statusCounts']==q['expectedStatusCounts']=={'proved':608,'open':172,'conditional':11},'Final counts')
closure=json.loads(Path('/tmp/jain-a822-review/closure-map-e5.json').read_bytes())
require(len(closure)==3314 and sha(json.dumps(closure,sort_keys=True).encode())==source['source_closure_commitment_sha256']=='d65e1f4858b66d69c9556b75012de13b24c05a6211060b2b746576bd3f9a24c2','Accepted closure map commitment')
checks=dict(receipt['sourceSha256'])
for extra in ({m.replace('.','/')+'.lean':h for m,h in closure.items()},expected_record['durableEvidenceSha256'],expected_record['unchangedCoreDependency']['source_sha256'],source['configuration_and_checker_sha256']):
 for path,digest in extra.items():
  require(path not in checks or checks[path]==digest,'Conflicting source/evidence expectation'); checks[path]=digest
batch=subprocess.Popen(['git','cat-file','--batch'],cwd=REPO,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
for path,digest in checks.items():
 entry=ct.get(path); require(entry is not None and entry[1]=='blob','Missing source/evidence: '+path)
 batch.stdin.write((entry[2]+'\n').encode()); batch.stdin.flush()
 header=batch.stdout.readline().decode().strip().split(); require(len(header)==3 and header[0]==entry[2] and header[1]=='blob','Batch object identity')
 remaining=int(header[2]); h=hashlib.sha256()
 while remaining:
  chunk=batch.stdout.read(min(remaining,65536)); require(chunk,'Truncated Git blob'); h.update(chunk); remaining-=len(chunk)
 require(batch.stdout.read(1)==b'\n' and h.hexdigest()==digest,'Candidate actual source/evidence hash: '+path)
batch.stdin.close(); require(batch.wait()==0,'Git batch completion')
require(len(receipt['sourceSha256'])==3047,'Registered source inventory')
for check in review['sourceChecks'][len(old_review['sourceChecks']):]:
 line=blob(CANDIDATE,check['path']).decode().splitlines()[check['line']-1]; name=check['declaration'].rsplit('.',1)[-1]
 require(('run_cmd do' in line) if name.startswith('run_cmd ') else re.search(r'\b(?:def|theorem)\s+'+re.escape(name)+r'\b',line),'Actual declaration location')

def page(rev):
 raw=blob(rev,'blueprint/index.html').decode(); start=raw.index('const data = ')+len('const data = ')
 value,end=json.JSONDecoder().raw_decode(raw[start:]); svg=blob(rev,'blueprint/dependency_graph.svg').decode()
 require(raw.count(svg)==1,'Embedded exact SVG')
 stripped=(raw[:start]+'/*BLUEPRINT_DATA*/'+raw[start+end:]).replace(svg,'<!--BLUEPRINT_DAG-->',1)
 pattern=r'(<div class="legend" aria-label="Node status">)\n(.*?)\n  </div>'
 match=re.search(pattern,stripped,flags=re.S); require(match is not None,'Legend structure')
 stripped=stripped[:match.start(2)]+'<!--BLUEPRINT_LEGEND-->'+stripped[match.end(2):]
 require(stripped==blob(rev,'blueprint/template.html').decode(),'Actual page frozen template/header')
 require(value['meta']['source_digest']==sha(blob(rev,THREE[0])),'Actual page source digest')
 return value
old_page,new_page=page(BASE),page(CANDIDATE)
require([n['id'] for n in new_page['nodes']]==list(nodes),'Rendered node order')
for a,b in zip(old_page['nodes'],new_page['nodes']):
 if a['id']!=ACTION: require(a==b,'Rendered peer changed')
 else:
  require({k:v for k,v in b.items() if k not in GENERATED}==target,'Rendered target')
  require({k:v for k,v in a.items() if k in GENERATED-{'sources'}}=={k:v for k,v in b.items() if k in GENERATED-{'sources'}},'Generated mathematical fields')
 require(b['sources']==[{'path':path,'sha256':receipt['sourceSha256'][path]} for path in nodes[b['id']]['files']],'Actual rendered source inventory/order')
for obj in (old_page,new_page): obj['meta'].pop('generated',None); obj['meta'].pop('source_digest',None)
require({k:v for k,v in old_page.items() if k!='nodes'}=={k:v for k,v in new_page.items() if k!='nodes'},'Unrelated rendered metadata')
svg_ns='{http://www.w3.org/2000/svg}'; xlink='{http://www.w3.org/1999/xlink}'
old_svg,new_svg=[ET.fromstring(blob(rev,'blueprint/dependency_graph.svg')) for rev in (BASE,CANDIDATE)]
for doc,fill,stroke,label in [(old_svg,'#ffffff','#777777','Open'),(new_svg,'#e5d9f2','#8a6ba6','Conditional')]:
 group=next(g for g in doc.iter(svg_ns+'g') if g.get('id')=='node-'+ACTION)
 require(group.get('data-inputs-formalized')=='false','Target readiness flag')
 for child in group.iter():
  if child.tag in {svg_ns+'ellipse',svg_ns+'polygon',svg_ns+'path'}:
   require(child.get('fill')==fill and child.get('stroke')==stroke,'Target SVG status colors')
   child.attrib.pop('fill'); child.attrib.pop('stroke')
  if child.tag==svg_ns+'a':
   require(child.get(xlink+'title')==target['title']+' — '+label+' · '+target['paperLabel'],'Target SVG tooltip')
   child.attrib.pop(xlink+'title')
require(ET.tostring(old_svg)==ET.tostring(new_svg),'SVG geometry, peer status, labels or edges changed')
record=receipt[RECORD]
accepted_runtime,accepted_math=data(CANDIDATE,record['verification']),data(CANDIDATE,record['mathematicalAcceptance'])
require(accepted_runtime['status']=='compiler-evidence-integrity-passed' and not accepted_runtime['pending_roots'],'Original compiler evidence acceptance')
require(accepted_runtime['proof_commit']==accepted_math['proof_commit']==PROOF,'Original accepted proof identity')
require(accepted_math['contract_review_passed'] and accepted_math['required_blueprint_status']=='conditional' and accepted_math['original_prerequisite_ids_in_order']==p['needs'],'Original mathematical acceptance')
audit=blob(CANDIDATE,record['actualApplicationAudit']['path']).decode(); prefix='CONTINUATION_PHYSICAL_JETS_APPLICATION_'
audit_counts={kind:sum(prefix+kind in line for line in audit.splitlines()) for kind in ('PUBLIC','CONTRACT','DEPENDENCY_FIELD','AXIOMS','ORIGIN','TOTAL')}
require(audit_counts=={'PUBLIC':44,'CONTRACT':10,'DEPENDENCY_FIELD':12,'AXIOMS':217,'ORIGIN':12,'TOTAL':1},'Actual accepted audit inventory')
build_log=(EVIDENCE/'blueprint-build.log').read_text()
require('Built the single frozen blueprint: 791 nodes, 2340 arrows; 235 preserved separately in the archive.' in build_log and 'structure/layout lock checked.' in build_log,'Actual normal builder completion')
require((EVIDENCE/'blueprint-scope-guard.log').read_bytes()==(EVIDENCE/'blueprint-scope-final.json').read_bytes(),'Actual scope stdout/report identity')
report={
 'schema':'jain-a822-completed-candidate-acceptance-v1',
 'status':'accepted-actual-candidate-relative-to-current-main',
 'reviewer':'paper_contract; separate actual-output review from the executing root; author of the replay and five central helpers, with reciprocal independent source reviews recorded separately',
 'base_commit':BASE,'input_commit':INPUT,'candidate_commit':CANDIDATE,'candidate_tree':TREE,'compiled_proof_commit':PROOF,
 'candidate_parent':[INPUT],'changed_existing_files':FIVE,'preserved_inherited_addition_paths':216,
 'original_action_archive_sha256':p['originalArchiveSha256'],'original_full_mathematical_contract_preserved':True,
 'ordered_original_prerequisites':p['needs'],'prerequisite_statuses':{n:nodes[n]['status'] for n in p['needs']},
 'conditional_on_exact_original_family_states_maps_weight_phase_and_common_threshold':True,
 'preserved_peer_active_nodes':790,'preserved_peer_catalogue_nodes':1292,'newer_disc_peer_status_preserved':'proved',
 'preserved_prior_source_fingerprints':3034,'actual_registered_source_fingerprints_checked':3047,
 'actual_native_source_closure_checked':3314,'native_source_closure_commitment_sha256':source['source_closure_commitment_sha256'],
 'unique_source_configuration_evidence_paths_streamed':len(checks),'actual_appended_declaration_locations_checked':25,
 'actual_rendered_peer_records_sources_template_and_header_checked':True,'actual_svg_only_target_status_colors_and_tooltip_changed':True,
 'status_counts':counts,'storage_clarification':p['storageClarification'],'actual_audit_rows':audit_counts,
 'actual_artifact_bindings':{'run':record['producerRun'],'artifact':record['producerArtifact'],'provider_zip_sha256':record['providerZipSha256'],'audit_sha256':record['actualApplicationAudit']['sha256']},
 'files':replay['files'],
 'gate_reports_sha256':{name:sha((EVIDENCE/name).read_bytes()) for name in ('replay-result.json','blueprint-scope-final.json','source-check.json','blueprint-build.log','blueprint-scope-guard.log')},
 'gate_script_sha256':{'replay':replay['replay_script_sha256'],'builder':p['builderSha256'],'scope_guard':p['guardSha256'],'source_checker':source['checker_script_sha256'],'source_helper':source['source_helper_sha256']},
 'acceptance_limit':'This verifies the completed candidate and transfers the already accepted e5 compiler/original-contract evidence through exact source identity. It makes no new Lean-compilation, unconditional-predecessor, unconditional-Jain-conjecture, or raw Git binary-replica claim. Remote publication and a fresh-main lease remain the parent action.',
 'checkout_or_remote_mutations_performed_by_this_review':False,
}
OUT.mkdir(parents=True,exist_ok=True)
json_path=OUT/'actual-candidate-acceptance-v1.json'; json_path.write_text(json.dumps(report,indent=2)+'\n')
md=f'''# Actual physical-jets candidate acceptance

Accepted candidate `{CANDIDATE}` (tree `{TREE}`), with sole parent `{INPUT}`, relative to current main `{BASE}`. This review reads the actual Git objects and completed normal-builder, scope-guard, replay and source-transfer reports.

The complete original mathematical action is preserved and its status is **Conditional**, with exactly its original four ordered prerequisites: coherent corrections, smooth recovery, the physical equation and finite energy. The retained conditions refer to the same original family, states, restored maps, weight, phase, frames, and common threshold. No state or map is reselected, and this publication makes no unconditional predecessor or Jain-conjecture claim.

All 790 active peers and 1,292 catalogue peers, prior target review history, all 3,034 existing source fingerprints, and every peer source-review record are unchanged from current main. The newly proved disc preglue-closeness peer remains proved. The final counts are 608 Proved, 172 Open and 11 Conditional. Exactly five existing blueprint files change; all 216 inherited addition paths and every other main tree entry are retained.

The review independently streamed all 3,047 registered source fingerprints and all 3,314 native sources in the accepted proof closure from candidate Git objects. The closure commitment remains `{source['source_closure_commitment_sha256']}`. All 25 appended declaration locations and the source-bound readable compiler and mathematical acceptance evidence agree. The actual accepted application audit still contains 44 public types, 10 contract bodies, 12 imported field types and 217 owned declaration rows.

The actual page preserves every peer record, ordered source list, mathematical reference field, frozen template and header. The complete SVG differs only in this target's Open-to-Conditional tooltip and its two status colors; geometry, labels, edges and all peer status/readiness styling are unchanged.

The receipt identifies provider artifact 16311777131 and explicitly does not claim a Git replica of its compiled ZIP. This review performed no checkout mutation, remote write or Lean execution. It transfers the already accepted compiler evidence for `{PROOF}` through exact source identity. The executing root and this output reviewer are separate agents; this reviewer authored the replay and five central helpers, whose independent reciprocal source reviews are separately recorded.

Full machine-readable bindings are in `actual-candidate-acceptance-v1.json`, SHA256 `{sha(json_path.read_bytes())}`. A fresh-main publication lease remains required.
'''
md_path=OUT/'actual-candidate-acceptance-v1.md'; md_path.write_text(md)
print(json.dumps({'status':report['status'],'candidate_commit':CANDIDATE,'source_paths_checked':len(checks),'json':str(json_path),'json_sha256':sha(json_path.read_bytes()),'markdown':str(md_path),'markdown_sha256':sha(md_path.read_bytes())},indent=2))
