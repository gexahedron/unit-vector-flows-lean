"""Pin the passive PR185 candidate and its read-only handoff. No artifact code executes."""
from pathlib import Path
import json,hashlib,base64,re,subprocess,shutil,zipfile
repo=Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean')
out=repo/'blueprint/evidence/initial-relative-chain-law-20261209/acceptance-candidate/run-48417844523-attempt1'
x=out/'extracted';source='70f879b8eedad0d8814643051272a71b029b7fcc';workflow='89e24caa5fef9db4cdf357f210a3a7e25f0e8762'
def sha(path):
 h=hashlib.sha256()
 with Path(path).open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def shab(b):return hashlib.sha256(b).hexdigest()
def read(path):return json.loads(Path(path).read_bytes())
def write(path,v):Path(path).write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
transport=read(out/'transport-inspection.json');data=read(out/'actual-data-reconciliation.json');manifest=read(out/'manifest.json')
assert manifest==read(x/'manifest.json') and data['independent_acceptance'] is False
run=read(out/'api/run-attempt1.json');job=read(out/'api/job.json');artifact=read(out/'api/artifact.json')
assert run['id']==48417844523 and run['run_attempt']==1 and run['status']=='completed' and run['conclusion']=='success'
assert run['head_sha']==source and run['event']=='pull_request' and run['workflow_id']==447594764
assert run['path']=='.github/workflows/initial-relative-chain-replay-20261209.yml'
assert all(run[k]['id']==1477884363 and run[k]['full_name']=='gexahedron/unit-vector-flows-lean' for k in ('repository','head_repository'))
assert job['id']==148710696277 and job['run_id']==run['id'] and job['run_attempt']==1 and job['head_sha']==source and job['conclusion']=='success' and job['status']=='completed'
assert artifact['id']==16342343621 and artifact['size_in_bytes']==8585521 and artifact['digest']=='sha256:'+transport['provider_zip_sha256']
assert artifact['workflow_run']['id']==run['id'] and artifact['workflow_run']['head_sha']==source and artifact['workflow_run']['repository_id']==artifact['workflow_run']['head_repository_id']==1477884363
assert sha(out/'provider.zip')==transport['provider_zip_sha256'] and (out/'provider.zip').stat().st_size==8585521
assert manifest['source_commit']==source and manifest['fresh_run_not_invalidated'] is True and manifest['recorded_failures']==manifest['remaining_failing_roots']==[]
assert manifest['build_status']=='strict-roots-passed-review-required' and len(manifest['owned_roots'])==2 and manifest['successful_fresh_roots']==manifest['owned_roots']
w=read(x/'qualification/executed-workflow-identity.json');wc=read(out/'api/executed-workflow-commit.json');ws=read(out/'api/executed-workflow-content.json')
assert wc['sha']==workflow and source in [p['sha'] for p in wc['parents']]
assert w['source_commit']==source and w['executed_workflow_commit']==workflow and w['event_commit']==workflow
assert ws['sha']==w['workflow_git_blob']=='476d53d432a6e729bda7471b758d50ea59c1fbd0'
assert shab(base64.b64decode(ws['content'].replace('\n',''),validate=True))==w['workflow_sha256']
assert read(out/'api/source-commit.json')['sha']==source
base=read(x/'qualification/base-executed-binding.json')
assert base['source_commit']=='302100deefd4ac931e732174e2081ee67ed6f142' and base['executed_workflow_commit']=='3ba41da38d9ba3479885c9b3f994891c4361ba78'
assert base['provider_sha256']=='bd649b0c9bf80bba3f5543bc45b0b0aa0071f7bcbcd8c31419f454cd4d9cba6e' and base['run']==48389201775 and base['artifact']==16329980048 and base['attempt']==1
pins=[('base-executed',48389201775,16329980048,'302100deefd4ac931e732174e2081ee67ed6f142',11863226,base['provider_sha256'],'.github/workflows/base-breaking-recovery-20261209.yml'),
 ('old-qualified',47977004173,16132823973,'fbbf32c1d43697557d080f4bb86dd741a955aad2',106344704,'00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d','.github/workflows/jain-f409-base-qualified.yml'),
 ('raw-export',47872824380,16088095840,'740d065b5ac7ff05c9ae60d60820421196e7a9a1',1266494339,'47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544','.github/workflows/base-conservation-validation.yml')]
for name,r,a,h,n,d,p in pins:
 rr=read(x/'qualification/provider'/f'{name}-run.json');aa=read(x/'qualification/provider'/f'{name}-artifact.json')
 assert rr['id']==r and rr['head_sha']==h and rr['run_attempt']==1 and rr['conclusion']=='success' and rr['path']==p
 assert all(rr[k]['id']==1477884363 for k in ('repository','head_repository'))
 assert aa['id']==a and aa['size_in_bytes']==n and aa['digest']=='sha256:'+d
 assert aa['workflow_run']['id']==r and aa['workflow_run']['head_sha']==h and aa['workflow_run']['repository_id']==aa['workflow_run']['head_repository_id']==1477884363
binding=read(x/'qualification/support/binding.json');response=read(x/'qualification/support/git-source-response.json');support=(x/'qualification/support/base-admission.py').read_bytes()
assert binding['source_commit']==base['source_commit'] and binding['path']=='tools/lean/base_breaking_recovery_20261209.py'
assert response['sha']==binding['git_blob']=='c5d5821c68e16862d20322f2a0df6f47c4642063' and base64.b64decode(response['content'].replace('\n',''),validate=True)==support
assert shab(support)==binding['sha256']=='11a0353a8c20769e38c57126e9dce67948464885613e9af2f25f975043c94d28'
origin='JainFirst.Pairwise.NativeAllStageRetainedConservation';audit='JainFirst.Unconditional.InitialRelativeChainLaw.Audit'
log=x/'run/logs'/f'{audit}.log';text=log.read_text()
public=[json.loads(m[1]) for m in re.finditer(r'INITIAL_RELATIVE_CHAIN_LAW_PUBLIC (\{[^\n]*\})',text)]
axioms=[json.loads(m[1]) for m in re.finditer(r'INITIAL_RELATIVE_CHAIN_LAW_AXIOMS (\{[^\n]*\})',text)]
heads={r['name']:r['kind'] for r in public};expected={**heads,**{origin+'.requiredAllStageIndex._proof_'+str(i):'theorem' for i in range(1,13)},origin+'.requiredAllStageIndex.eq_1':'theorem'}
assert len(heads)==7 and len(expected)==20 and len(axioms)==20
assert {r['name']:r['kind'] for r in axioms}==expected
assert all(r['module']==origin and r['private'] is False and set(r['axioms'])<={'propext','Classical.choice','Quot.sound'} for r in axioms)
assert all(r['type'].strip() and type(r['type_fingerprint']) is int for r in public)
write(out/'actual-public-audit-inventory.json',{'origin':origin,'public_heads':public,'all_origin_declarations':axioms,'complete_public_source_statement_still_requires_independent_contract_review':True,'pretty_type_or_structural_fingerprint_is_not_a_semantic_certificate':True})
for src,dest in [('/tmp/reconcile_initial_law_actual_data_20261210.py','passive-data-reconciliation.py'),('/tmp/initial_law_moving_coverage_20261210.py','moving-coefficient-coverage.py')]:shutil.copyfile(src,out/dest)
for p in (out/'api').glob('*.json'):assert p.is_file() and not p.is_symlink()
source_hashes={p.relative_to(x/'source').as_posix():sha(p) for p in (x/'source').rglob('*') if p.is_file()}
report={'schema':'initial-relative-chain-law-executed-acceptance-candidate-20261210/v1','action':'ordinary-low-dimensional-compactification--initial-local-relative-law',
 'reviewer':'/root/trine_artifact_review','reviewer_authored_controls':True,'decision':'CANDIDATE_RECONCILED_REQUIRES_INDEPENDENT_ACCEPTANCE','independent_acceptance':False,'mathematical_acceptance':False,
 'proof_source_commit':'c9582cb65a7071cc947e2654d7a3dbe921a23a90','source_commit':source,'executed_workflow_commit':workflow,'workflow_identity':w,
 'run':{'id':run['id'],'attempt':1,'job':job['id'],'conclusion':run['conclusion'],'url':run['html_url'],'job_url':job['html_url'],'artifact_id':artifact['id'],'artifact_url':run['html_url']+'/artifacts/'+str(artifact['id'])},
 'transport':transport,'source_and_current_control_sha256':source_hashes,'all_current_raw_API_response_sha256':{p.name:sha(p) for p in sorted((out/'api').glob('*.json'))},
 'all_historical_provider_API_response_sha256':{p.name:sha(p) for p in sorted((x/'qualification/provider').glob('*.json'))},'original_provider_references':manifest['original_provider_references'],
 'base_executed_binding':base,'immutable_base_algorithm_binding':binding,'actual_compiler_sha256':'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
 'executed_data_reconciliation':data,'exact_roots':[origin,audit],'fresh_failed_or_missing_roots':[],'actual_audit_log_sha256':sha(log),'actual_declarations':20,'private_declarations':0,'required_public_heads':7,'implementation_origins':1,'permitted_axioms':['propext','Classical.choice','Quot.sound'],
 'public_type_views_are_evidence_not_semantic_certificates':True,'inherited_namespace_small_artifact_contains_inventories_not_all_borrowed_binary_bytes':True,
 'historical_raw_stream_in_current_run':read(x/'qualification/raw-stream.json'),'historical_external_cache_subset':read(x/'qualification/external-cache.json'),
 'candidate_claim_limit':'Fresh two-root compiler and actual audit evidence reconciled by a control author. No independent proof acceptance or active graph integration is claimed.',
 'remaining_blockers':['Independent actual original-contract and evidence acceptance by a reviewer who did not author these controls.','Current-main source/config/control compatibility and chosen-proof graph integration before any Formalized status.'],
 'missing_or_failed_fresh_root':'none','operations_performed':['Read-only source/Git/API inspection.','Downloaded only this 8,585,521-byte current provider ZIP and safely extracted its exact inventoried payload.','Read-only reconciliation of already-local historical provider archives and current locked package sources.'],
 'operations_not_performed':['No Lean execution or artifact-code execution.','No namespace restore, .lake write/copy/provision or receipt translation.','No source, active blueprint, commit, push, merge, dispatch or remote-message mutation.'],
 'moving_coefficient_question_report':'moving-coefficient-coverage.json'}
write(out/'acceptance-candidate.json',report)
readme=f'''PR185 executed evidence candidate

Run [48417844523, attempt 1]({run['html_url']}) / [job 148710696277]({job['html_url']}) succeeded. Source is `{source}`. The producer records actual executed workflow `{workflow}`; its API-fetched workflow blob is `{w['workflow_git_blob']}` and SHA256 `{w['workflow_sha256']}`. These source and workflow roles are recorded separately.

The original current provider ZIP is `provider.zip` (8,585,521 bytes, SHA256 `{transport['provider_zip_sha256']}`). Its inner `evidence.tar.gz` SHA256 is `{transport['inner_archive_sha256']}`; manifest SHA256 `{transport['manifest_sha256']}`. All 59 inventoried payload files (60,911,304 bytes) were safely extracted and rehashed under `extracted/`.

Both exact fresh roots passed strict Linux Lean 4.36 checks; all 12 owned compiler outputs, source/input/compiler/log hashes and private inherited borrowing reconcile. Actual audit: 20 declarations, no private declarations, seven public heads (six theorems and one definition), one implementation origin, only `propext`, `Classical.choice`, `Quot.sound`. The audit imports the freshly rebuilt implementation outputs; its old cached six parts and old receipt were excluded from inheritance.

The inherited qualification is 3,331 project modules plus 8,292 external modules, 69,738 inherited compiled parts, 19,986 privately borrowed project parts, 39 recursive source certificates, no selected old overlays and no selected exceptional recipes. All original 3,331 receipt/log pairs, 254 memory-retry receipts/508 history records, source/config/compiler recipes and current input/output bindings reconcile against the already-local authenticated originals. All 8,292 external source files, ten locked package revisions and 27 package configuration files were independently rehashed from this checkout. The 25 historical controls are byte-bound; three incidental Python cache files are stability-only inputs. Actual Lean-parsed import inventory has 11,625 DAG nodes; the frozen input map has 88,633 entries. No original historical independent review is invented or recovered.

`acceptance-candidate.json` pins all source/control/provider/API hashes. `actual-data-reconciliation.json`, `inherited-module-reconciliation.json`, `actual-public-audit-inventory.json` and the saved passive verifier provide the details. Preserve the original archive and receipt paths. Pretty types and structural fingerprints do not replace independent review of the complete source contract.

This is a candidate prepared by the replay controls' author, not independent mathematical/artifact acceptance. Remaining gates: independent actual original-contract/evidence review, then current-main compatibility and chosen-proof graph integration. There is no missing or failed fresh root. No Lean, namespace restoration, .lake copy/write, source/graph change, commit, push, merge or dispatch was performed during this inspection.

Moving-coefficient coverage

The requested `ContinuationMovingCoefficientLabels.Geometry` and `.NativeView` source hashes match this checkout, but both modules are absent from this artifact's authenticated DAG and six-part namespace. `moving-coefficient-coverage.json` records a source-only static estimate: 190 uncovered project modules (the two targets plus 188 dependencies), eight uncovered external modules, and a still-missing new exhaustive audit. Of these uncovered modules, only 79 project modules and three external modules have source-identical entries in the larger historical full DAG; no admission is claimed. An actual Lean header check and qualification or compilation of uncovered dependencies would be required. This is not a two-fresh-roots-plus-audit replay on the PR185 subset alone. No new controller or build was prepared.
'''
(out/'README.md').write_text(readme)
inventory={p.relative_to(out).as_posix():{'bytes':p.stat().st_size,'sha256':sha(p)} for p in sorted(out.rglob('*')) if p.is_file() and p.name!='candidate-file-inventory.json'}
write(out/'candidate-file-inventory.json',{'schema':'initial-law-local-candidate-inventory-20261210/v1','source_commit':source,'files':inventory})
print(json.dumps({'decision':report['decision'],'candidate':str(out/'acceptance-candidate.json'),'candidate_sha256':sha(out/'acceptance-candidate.json'),'local_file_inventory_sha256':sha(out/'candidate-file-inventory.json'),'current_HEAD':subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo).decode().strip(),'moving_coverage_sha256':sha(out/'moving-coefficient-coverage.json')}))
