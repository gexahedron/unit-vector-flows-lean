#!/usr/bin/env python3
"""Read-only actual-data check of39 inherited certificates, excluding both owners."""
import hashlib,importlib.util,json,tempfile,zipfile
from pathlib import Path
repo=Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean')
base=Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean/blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1/extracted')
oldzip=Path('/tmp/jain-base-breaking-47977004173-independent/provider.zip');preflight=Path('/tmp/initial-law-qualified-namespace-preflight-20261209.json');support=Path('/tmp/trine-review-immutable-base-support.py')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(support)=='11a0353a8c20769e38c57126e9dce67948464885613e9af2f25f975043c94d28'
s=importlib.util.spec_from_file_location('immutable_initial_law_certificate_support',support);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
assert sha(base/'manifest.json')=='97b8144c740c4b113ba16894b0c4ae54bc7d5f2c1632f79936535d807868de61'
manifest=json.loads((base/'manifest.json').read_bytes())
for n in ('qualification/current-source-dag.json','qualification/admission.json'):
 assert sha(base/n)==manifest['files'][n]['sha256']
base_dag=json.loads((base/'qualification/current-source-dag.json').read_bytes());admission=json.loads((base/'qualification/admission.json').read_bytes())
assert sha(preflight)=='98781511a73c1403e114aa4f7d32b26360efb4ae3dc1a1a0602f441b2239dce4'
pf=json.loads(preflight.read_bytes());owners=set(pf['owners']);existing='JainFirst.Pairwise.NativeAllStageRetainedConservation';audit='JainFirst.Unconditional.InitialRelativeChainLaw.Audit';assert owners=={existing,audit}
deps=set(pf['dependency_names']);assert len(deps)==3331 and not owners&deps
assert sha(oldzip)=='00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d'
with zipfile.ZipFile(oldzip)as z:
 inventory=json.loads(z.read('inventory.json'));read_inputs={}
 def read_original(name):
  raw=z.read(name);row=inventory['files'][name];assert len(raw)==row['bytes']and hashlib.sha256(raw).hexdigest()==row['sha256'];read_inputs[name]=row;return json.loads(raw)
 scope=read_original('controls/expected-sources.json');original=read_original('source-dag-final.json');dag=original['nodes'];assert len(dag)==11872
 configs={str(m.LOGICAL_REPO/k):v['sha256']for k,v in pf['configs'].items()};assert configs==original['root_configuration']and len(configs)==3
 affected=deps&set(scope['source_replay']['affected']);assert len(affected)==39 and affected==set(pf['forced_inherited_certificate_modules'])and existing in scope['source_replay']['affected']and existing not in affected
 needed=set();builtins=set();todo=list(deps)
 while todo:
  n=todo.pop()
  if n not in dag:builtins.add(n);continue
  if n in needed:continue
  needed.add(n);todo.extend(dag[n]['imports'])
 subset={n:dag[n]for n in dag if n in needed};project={n for n,row in subset.items()if row['root']==str(m.LOGICAL_REPO)}
 assert project==deps and len(subset)==11623 and not owners&set(subset)
 assert set(subset)-deps==set(pf['external_names'])
 assert all(dag[n]==base_dag[n]and dag[n]['source_sha256']==pf['source_sha256'][n]for n in deps)
 full=m.snapshot_certificates(dag,configs);narrow=m.snapshot_certificates(subset,configs);comparisons=[]
 for n in sorted(affected):
  receipt='original-receipts/'+n+'.json';q=read_original(receipt);accepted=admission['modules'][n]
  assert full[n]==narrow[n]==q['sourceReplay']['before']==q['sourceReplay']['after']==accepted['certificate'],n
  m.verify_source_replay(q,narrow[n],dag[n]['packageOptions'])
  assert accepted['valid']is True and accepted['receipt_sha256']==read_inputs[receipt]['sha256']
  comparisons.append({'module':n,'certificate':narrow[n],'original_receipt_sha256':read_inputs[receipt]['sha256'],'original_before_after_matches':True,'executed_base_matches':True,'full_and_narrow_computation_match':True})
report={'schema':'initial-law-inherited-certificate-positive-check-20261209/v1','status':'PASS_CERTIFICATE_CONSISTENCY_ONLY','reviewer':'/root/trine_artifact_review/audit_expectations','proof_source':pf['source_commit'],
 'support_sha256':sha(support),'base_manifest_sha256':sha(base/'manifest.json'),'base_admission_sha256':sha(base/'qualification/admission.json'),'base_run':48389201775,'base_attempt':1,'original_zip_sha256':sha(oldzip),'preflight_sha256':sha(preflight),
 'owners_excluded':sorted(owners),'existing_implementation_old_certificate_excluded':True,'excluded_old_owner_certificate_reference':admission['modules'][existing]['certificate'],
 'full_original_DAG_nodes':11872,'narrow_inherited_DAG_nodes':11623,'inherited_project_nodes':3331,'external_nodes':8292,'inherited_certificates_compared':39,'configurations':configs,'authenticated_original_members_read':read_inputs,'comparisons':comparisons,
 'raw_namespace_materialized':False,'Lean_compiler_network_or_workflow_invoked':False,'mathematical_or_fresh_owner_acceptance':False,'script_sha256':sha(Path(__file__))}
out=Path(tempfile.mkdtemp(prefix='initial-law-positive-certificates-',dir='/tmp')).resolve()/'review-report.json';out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps({'report':str(out),'sha256':sha(out),'script_sha256':sha(Path(__file__)),'inherited_certificates':39,'excluded_owned_implementation':existing},indent=2))
