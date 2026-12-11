#!/usr/bin/env python3
"""Bind actual hosted text reports to the independently compared Git candidate."""
import copy, hashlib, json, subprocess, zipfile
from pathlib import Path
REPO=Path('/tmp/jain-a822-publication-repo')
ROOT=Path('/tmp/jain-a822-hosted-publication-review')
ART=ROOT/'artifact'
LOCAL_REPORTS=Path('/tmp/jain-a822-local-final-review-complete')
OUT=Path('/tmp/jain-a822-hosted-candidate-binding')
HOSTED='20790f80688303995c0f0193709fd81f2c26e656'
TREE='fb3e8571a8eb1e2ea6aa9a3fc8aa37cfd3d328bf'
INPUT='50f2ea3f66a0060104d62bc20ee336ff7e37d478'
BASE='128d6329c6db6250fc07e3546c201da1d8768262'
CONTROLLER='eeb11a2ed8c252e08e358bd5ca7f477b364367a9'
RUN=48386145916
JOB=148597063580
ARTIFACT=16326632972
ZIP_SHA='dea97beeb5da6413190b8e4ca0b49b651314fcac67f4f5332baee4e0a64b1fc3'
INDEX='blueprint/index.html'
def sha(b): return hashlib.sha256(b).hexdigest()
def require(ok,msg):
 if not ok: raise ValueError(msg)
def obj(path): return json.loads(path.read_bytes())
def git(*a): return subprocess.check_output(['git',*a],cwd=REPO)
def blob(path): return git('show',HOSTED+':'+path)
comparison_path=OUT/'candidate-comparison-v1.json'
require(sha(comparison_path.read_bytes())=='0161e74dde3db8bde56da5f6d4ff640f62882288dace9ab6fdca7c28d20108c9','Exact completed comparison')
comparison=obj(comparison_path)
require(comparison['status']=='exact-tree-and-index-timestamp-only-transfer-passed' and comparison['hosted_candidate']==HOSTED and comparison['hosted_tree']==TREE,'Semantic transfer result')
api_names=['run-api.json','jobs-api.json','artifacts-api.json','branch-readback-api.json','candidate-commit-api.json']
apis={name:obj(ROOT/name) for name in api_names}
run=apis['run-api.json']; jobs=apis['jobs-api.json']; artifacts=apis['artifacts-api.json']
require(run['id']==RUN and run['head_sha']==CONTROLLER and run['status']=='completed' and run['conclusion']=='success' and run['run_attempt']==1,'Actual producer run')
require(run['event']=='push' and run['path']=='.github/workflows/continuation-jets-text-publisher-a822.yml','Actual controller workflow')
require(jobs['total_count']==1 and len(jobs['jobs'])==1,'Actual job inventory')
job=jobs['jobs'][0]
require(job['id']==JOB and job['run_id']==RUN and job['head_sha']==CONTROLLER and job['name']=='publish-reviewed-text','Actual job identity')
require(job['status']=='completed' and job['conclusion']=='success' and all(s['status']=='completed' and s['conclusion']=='success' for s in job['steps']),'Actual completed job steps')
require(artifacts['total_count']==1 and len(artifacts['artifacts'])==1,'Artifact inventory')
artifact=artifacts['artifacts'][0]
require(artifact['id']==ARTIFACT and artifact['size_in_bytes']==8254 and artifact['digest']=='sha256:'+ZIP_SHA and artifact['expired'] is False,'Provider artifact identity')
require(artifact['workflow_run']['id']==RUN and artifact['workflow_run']['head_sha']==CONTROLLER,'Artifact producer binding')
branch=apis['branch-readback-api.json']; commit=apis['candidate-commit-api.json']
require(branch['ref']=='refs/heads/codex/continuation-physical-jets-publication-a822' and branch['object']['sha']==HOSTED and branch['object']['type']=='commit','Actual published branch readback')
require(commit['sha']==HOSTED and commit['tree']['sha']==TREE and [p['sha'] for p in commit['parents']]==[INPUT],'API and actual Git commit binding')
require(git('rev-parse',HOSTED+'^{tree}').decode().strip()==TREE,'Actual hosted tree identity')
archive=ROOT/'publication-text-48386145916.zip'
require(archive.stat().st_size==8254 and sha(archive.read_bytes())==ZIP_SHA,'Authenticated small text ZIP bytes')
expected_names={
 'blueprint-build.log','accepted-historical-reconstruction-hashes.json',
 'blueprint-scope-final.json','blueprint-scope-guard.log',
 'current-base-reconstruction-hashes.json','publication-result.json',
 'replay-result.json','source-check.json'}
inventory=obj(ROOT/'text-artifact-inventory.json')
require(inventory['archive_sha256']==ZIP_SHA and inventory['artifact_id']==ARTIFACT and inventory['run_id']==RUN and inventory['job_id']==JOB,'Inventory provider binding')
inventory_map={v['path']:v for v in inventory['files']}
require(set(inventory_map)==expected_names and len(inventory['files'])==8,'Inventory exact eight text members')
member_hashes={}
with zipfile.ZipFile(archive) as z:
 require(set(z.namelist())==expected_names and len(z.namelist())==8,'ZIP exact eight top-level members')
 for name in sorted(expected_names):
  raw=z.read(name); raw.decode('utf-8')
  require(raw==(ART/name).read_bytes(),'Direct ZIP-to-extracted byte binding')
  if name.endswith('.json'): json.loads(raw)
  h=sha(raw); row=inventory_map[name]
  require(h==row['sha256'] and len(raw)==row['bytes'],'Member inventory hash/size')
  require(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==row['git_blob'],'Member Git blob identity')
  member_hashes[name]=h
hosted={name:obj(ART/name) for name in ['replay-result.json','source-check.json','blueprint-scope-final.json','publication-result.json']}
replay,source,scope,published=[hosted[k] for k in ['replay-result.json','source-check.json','blueprint-scope-final.json','publication-result.json']]
for report in hosted.values(): require(report['candidate_commit']==HOSTED,'Actual report candidate binding')
require(replay['candidate_tree']==source['candidate_tree']==published['candidate_tree']==TREE,'Actual report tree binding')
require(replay['source_commit']==source['input_commit']==published['input_commit']==INPUT,'Actual report input binding')
require(replay['base_commit']==source['main_commit']==scope['base_commit']==BASE,'Actual report tested base')
require(scope['scope_check_passed'] is True and scope['expected_status']=='conditional','Hosted scope gate')
require(source['status']=='actual-tree-and-source-identity-passed','Hosted source gate')
require(replay['status']=='historical-reviewed-bytes-reconstructed-current-peers-preserved-builder-and-real-scope-guard-passed','Hosted replay gate')
index=blob(INDEX); index_oid=git('rev-parse',HOSTED+':'+INDEX).decode().strip()
# Normalize precisely the observed candidate/tree/index identities. No other
# hosted gate-report field is allowed to differ from the accepted local result.
expected=obj(LOCAL_REPORTS/'replay-result.json'); expected['candidate_commit']=HOSTED; expected['candidate_tree']=TREE
row=next(r for r in expected['files'] if r['path']==INDEX)
row.update(bytes=len(index),git_blob_sha=index_oid,sha256=sha(index))
require(expected==replay,'Unexpected hosted replay report difference')
expected=obj(LOCAL_REPORTS/'source-check.json'); expected['candidate_commit']=HOSTED; expected['candidate_tree']=TREE
expected['blueprint_blob_ids'][INDEX]['sha']=index_oid
require(expected==source,'Unexpected hosted source report difference')
expected=obj(LOCAL_REPORTS/'blueprint-scope-final.json'); expected['candidate_commit']=HOSTED
require(expected==scope,'Unexpected hosted scope report difference')
for name in ['blueprint-build.log','accepted-historical-reconstruction-hashes.json','current-base-reconstruction-hashes.json']:
 require((ART/name).read_bytes()==(LOCAL_REPORTS/name).read_bytes(),'Unchanged successful builder/reconstruction output')
require((ART/'blueprint-scope-guard.log').read_bytes()==(ART/'blueprint-scope-final.json').read_bytes(),'Actual scope stdout/report identity')
for row in replay['files']:
 raw=blob(row['path']); require(sha(raw)==row['sha256'] and len(raw)==row['bytes'],'Actual hosted file output hash')
 require(git('rev-parse',HOSTED+':'+row['path']).decode().strip()==row['git_blob_sha'],'Actual hosted file Git blob')
require(published['status']=='isolated-checked-text-candidate-published-pending-independent-final-review','Publisher result status')
require(published['normal_non_force_push'] is True and published['new_compiled_archive_download_or_binary_publication'] is False,'Publisher action scope')
require(published['branch']=='codex/continuation-physical-jets-publication-a822','Isolated publication branch')
require(published['blueprint_changes']==scope['changed_existing_blueprint_files'],'Exact publication file scope')
require(published['review_report_sha256']=={name:member_hashes[name] for name in ['blueprint-scope-final.json','replay-result.json','source-check.json']},'Publisher actual report hash binding')
report={
 'schema':'jain-a822-hosted-candidate-acceptance-v1',
 'status':'accepted-hosted-candidate-semantic-and-actual-report-binding',
 'hosted_candidate':HOSTED,'hosted_tree':TREE,'hosted_parent':[INPUT],'tested_base':BASE,
 'accepted_local_candidate':comparison['accepted_local_candidate'],
 'accepted_local_review_sha256':comparison['accepted_local_review_sha256'],
 'candidate_comparison_sha256':sha(comparison_path.read_bytes()),
 'only_tree_difference_from_accepted_local':'blueprint/index.html; only the embedded meta.generated timestamp literal changes',
 'index_generation_timestamps':comparison['index_generation_timestamps'],
 'all_17358_tree_entries_except_the_index_identical':True,
 'all_other_raw_index_json_and_surrounding_html_identical':True,
 'hosted_replay_scope_source_reports_match_accepted_local_after_only_candidate_tree_index_binding_updates':True,
 'producer':{'controller':CONTROLLER,'run':RUN,'attempt':1,'job':JOB,'artifact':ARTIFACT,'ordinary_text_zip_bytes':8254,'ordinary_text_zip_sha256':ZIP_SHA},
 'provider_api_snapshot_sha256':{name:sha((ROOT/name).read_bytes()) for name in api_names},
 'actual_eight_text_member_sha256':member_hashes,
 'publication_branch':published['branch'],'publication_branch_readback_matches_candidate':True,
 'transferred_mathematical_acceptance':'Exact original four ordered conditions; all nine paper classes; same states/maps/weight/phase/frames/common threshold; every valid closed-strip chart compact and every derivative along every whole cofinal sequence. No added gradient/confinement/convergence premise. Conditional, with no global unconditional Jain claim.',
 'transferred_compiler_evidence':{'proof_commit':source['compiled_proof_commit'],'fresh_strict_roots':13,'owned_declarations':217,'owned_axioms':0,'recursive_axioms':['propext','Classical.choice','Quot.sound'],'native_source_count':3314,'native_source_closure_commitment_sha256':source['source_closure_commitment_sha256']},
 'fresh_main_merge_gate':'This accepts the hosted candidate relative to tested128d. The parent must preserve subsequently added main peer paths, including latest known130a48663209262d4d44dec1590ba1e3719b1b23, and complete the final merge lease separately.',
 'new_Lean_execution_or_compiled_archive_download_by_this_review':False,
 'checkout_or_remote_ref_mutations_by_this_review':False,
 'raw_fourth_build_ZIP_Git_replica_acceptance':False,
}
path=OUT/'hosted-candidate-acceptance-v1.json'; path.write_text(json.dumps(report,indent=2)+'\n')
md=f'''# Hosted physical-jets candidate acceptance

Accepted hosted candidate `{HOSTED}` (tree `{TREE}`), with sole parent `{INPUT}`, relative to tested main `{BASE}`.

The complete 17,358-entry tree is identical to accepted local candidate `45cf3496d26e71fa563a9066cec4f1cd460eb5be`, including all source, evidence, metadata and modes, except for `blueprint/index.html`. Its raw embedded JSON and surrounding HTML are exactly identical after replacing only the `meta.generated` timestamp literal. The three metadata JSONs and complete SVG are byte-identical. This transfers the previous original-contract, peer-preservation, source-closure and actual-page acceptance without changing its mathematical conditions.

The actual hosted replay, scope and source-transfer reports match the accepted local reports after updating only the candidate/tree/index identities. All five reported file hashes match actual hosted Git blobs. The provider run, successful job, artifact, commit and branch snapshots agree: controller `{CONTROLLER}`, run `{RUN}`, attempt 1, job `{JOB}`, ordinary-text artifact `{ARTIFACT}`. The 8,254-byte artifact SHA256 is `{ZIP_SHA}`. Its exact eight UTF-8 JSON/log members were compared directly with their extracted bytes and inventories; the publisher receipt binds the three actual validation report hashes and the published isolated branch.

The acceptance remains **Conditional** on the exact four original predecessors for the same families and maps. All nine classes, every valid closed-strip chart compact, every derivative and whole cofinal sequences retain their accepted meaning. The 13 fresh strict roots and 217-declaration Std3 audit are the already accepted proof evidence for `e5c73b8dd1ce617983554552d2610fa97e990345`; this review performs no new Lean execution. No new compiled archive was downloaded, no checkout or remote ref was changed, and no raw fourth-build ZIP Git replica is claimed.

The parent still owns final fresh-main inheritance and the merge lease; this report does not claim that later main additions have already been merged into the hosted candidate. Full bindings: `hosted-candidate-acceptance-v1.json`, SHA256 `{sha(path.read_bytes())}`.
'''
md_path=OUT/'hosted-candidate-acceptance-v1.md'; md_path.write_text(md)
print(json.dumps({'status':report['status'],'hosted_candidate':HOSTED,'json':str(path),'json_sha256':sha(path.read_bytes()),'markdown':str(md_path),'markdown_sha256':sha(md_path.read_bytes())},indent=2))
