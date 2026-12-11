#!/usr/bin/env python3
"""Read-only consistency check on authentic original and accepted certificate data.

No dependency namespace is materialized and no compiler/network/workflow runs.
This verifies source-certificate consistency, not a fresh consumer acceptance.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import zipfile

EXPECTED_REPLAY_SHA='85ee1c32d1d450b643ab272245404b67a17fdd3ba62997fd0656bda64a82801c'
EXPECTED_SCOPE_SHA='f52d9b6b5378db07c164c215de8590ee94e713f2d6ccaad4e7fb4d601992a36c'
def digest(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--replay-helper',type=Path,default=Path('/Users/n.ulyanov/.codex/worktrees/trine-profile-breaking-20261209/unit-vector-flows-lean/tools/lean/trine_profile_breaking_replay_20261209.py'))
 p.add_argument('--support',type=Path,default=Path('/tmp/trine-review-immutable-base-support.py'))
 p.add_argument('--preflight',type=Path,default=Path('/tmp/trine-qualified-namespace-preflight-20261209.json'))
 p.add_argument('--old-zip',type=Path,default=Path('/tmp/jain-base-breaking-47977004173-independent/provider.zip'))
 p.add_argument('--base-zip',type=Path,default=Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean/blueprint/evidence/base-index-two-breaking-recovery-20261209/accepted/run-48389201775-attempt1/provider.zip'))
 p.add_argument('--output',type=Path)
 a=p.parse_args();output=a.output or Path(tempfile.mkdtemp(prefix='trine-positive-certificates-',dir='/tmp')).resolve()
 assert digest(a.replay_helper)==EXPECTED_REPLAY_SHA,'Reviewed replay helper moved'
 loader=importlib.util.spec_from_file_location('reviewed_trine_replay',a.replay_helper);m=importlib.util.module_from_spec(loader);loader.loader.exec_module(m)
 assert digest(a.support)==m.BASE_HELPER_SHA
 support=m.activate_support(a.support)
 assert a.old_zip.stat().st_size==m.OLD['bytes'] and digest(a.old_zip)==m.OLD['sha256']
 assert a.base_zip.stat().st_size==m.BASE_PIN['bytes'] and digest(a.base_zip)==m.BASE_PIN['sha256']
 (output/'qualification').mkdir(parents=True,exist_ok=True);(output/'downloads').mkdir()
 executed=m.executed_base_packet(a.base_zip,output)
 admission=m.read(executed/'qualification/admission.json');base_dag=m.read(executed/'qualification/current-source-dag.json')
 manifest=m.read(executed/'manifest.json')
 preflight=m.read(a.preflight);pr=preflight['pr162'];owners=set(pr['fresh_roots']);deps=set(pr['project_edges'])-owners
 assert owners==set(m.OWNERS) and len(owners)==6 and len(deps)==3332
 assert pr['qualified_dependency_count']==3332 and pr['project_closure_count']==3338
 assert not pr['different_qualified_sources'] and not pr['missing_from_qualified_namespace']
 assert pr['source_identical_subset_preflight'] is True
 assert all(pr['source_sha256'][name]==h for name,h in m.PROOF_HASHES.items())
 with zipfile.ZipFile(a.old_zip) as z:
  inventory_raw=z.read('inventory.json');inventory=m.loads(inventory_raw);assert inventory['source_commit']==m.OLD_SOURCE
  selected_inputs={}
  def read_original(name):
   raw=z.read(name);row=inventory['files'][name]
   assert len(raw)==row['bytes'] and hashlib.sha256(raw).hexdigest()==row['sha256'],name
   selected_inputs[name]={'bytes':len(raw),'sha256':row['sha256']}
   return m.loads(raw)
  scope=read_original('controls/expected-sources.json')
  assert selected_inputs['controls/expected-sources.json']['sha256']==EXPECTED_SCOPE_SHA
  original=read_original('source-dag-final.json');dag=original['nodes']
  assert len(dag)==11872 and original['compiler_sha256']==m.COMPILER
  configs={str(m.LOGICAL_REPO/name):scope['configuration_files'][name] for name in m.CONFIGS}
  assert len(configs)==3 and configs==original['root_configuration']
  for name in m.CONFIGS:
   assert manifest['files']['source/'+name]['sha256']==scope['configuration_files'][name]
   assert pr['configs'][name]['matches'] is True
   assert pr['configs'][name]['qualified_sha256']==pr['configs'][name]['current_sha256']==scope['configuration_files'][name]
  all_project=deps|owners
  for name in deps:
   assert dag[name]==base_dag[name],name
   assert pr['source_sha256'][name]==dag[name]['source_sha256'],name
   assert pr['project_edges'][name]==[d for d in dag[name]['imports'] if d in all_project],name
   assert not any((d=='JainFirst' or d.startswith('JainFirst.')) and d not in deps for d in dag[name]['imports']),name
  affected=deps&set(scope['source_replay']['affected']);assert len(affected)==40
  overlay=set(admission['old_dependency_overlay_modules']);assert len(overlay)==22 and not deps&overlay
  recipes=read_original('controls/historical-recipes.json')['entries'];assert len(recipes)==5 and not deps&set(recipes)
  needed=set();builtins=set();todo=list(deps)
  while todo:
   name=todo.pop()
   if name not in dag:builtins.add(name);continue
   if name in needed:continue
   needed.add(name);todo.extend(dag[name]['imports'])
  subset={name:dag[name] for name in dag if name in needed}
  project={name for name,row in subset.items() if row['root']==str(m.LOGICAL_REPO)}
  assert project==deps and len(subset)-len(deps)==8292
  assert not any(name.startswith('JainFirst.Unconditional.NativeBaseIndexTwoBreaking.') for name in subset)
  full_certificates=support.snapshot_certificates(dag,configs)
  subset_certificates=support.snapshot_certificates(subset,configs)
  comparisons=[]
  for name in sorted(affected):
   receipt_name='original-receipts/'+name+'.json';q=read_original(receipt_name)
   full=full_certificates[name];narrow=subset_certificates[name];before=q['sourceReplay']['before'];after=q['sourceReplay']['after'];accepted=admission['modules'][name]
   assert full==narrow==before==after==accepted['certificate'],name
   support.verify_source_replay(q,narrow,dag[name]['packageOptions'])
   assert accepted['valid'] is True and accepted['origin']=='authenticated-original'
   assert accepted['source_sha256']==dag[name]['source_sha256']
   assert accepted['receipt_sha256']==selected_inputs[receipt_name]['sha256']
   comparisons.append({'module':name,'certificate':narrow,'original_receipt_sha256':accepted['receipt_sha256'],'original_before_matches':True,'original_after_matches':True,'accepted_base_matches':True,'full_and_subset_computation_match':True})
 report={'schema':'trine-subset-positive-certificate-consistency-20261209/v1','decision':'PASS_CERTIFICATE_CONSISTENCY_ONLY',
  'reviewer':'/root/trine_artifact_review/audit_expectations','method':'Immutable executed base snapshot_certificates computed once on the authentic full original11872-node DAG and once on its exact inherited3332+8292 dependency closure; all40 affected results compared byte-for-value with original receipt sourceReplay.before/.after and accepted base admission certificates.',
  'replay_helper_sha256':EXPECTED_REPLAY_SHA,'immutable_support_sha256':m.BASE_HELPER_SHA,'immutable_support_git_blob':m.BASE_HELPER_BLOB,
  'original_zip_sha256':m.OLD['sha256'],'original_inventory_sha256':hashlib.sha256(inventory_raw).hexdigest(),
  'base_run':m.BASE_PIN['run'],'base_attempt':1,'base_source':m.BASE_SOURCE,'base_provider_zip_sha256':m.BASE_PIN['sha256'],
  'base_manifest_sha256':m.BASE_MANIFEST_SHA,'base_admission_sha256':m.BASE_ADMISSION_SHA,'base_source_dag_sha256':m.BASE_DAG_SHA,
  'preflight_sha256':digest(a.preflight),'preflight_source':pr['source_commit'],'original_DAG_modules':len(dag),
  'inherited_subset_DAG_modules':len(subset),'project_dependencies':len(deps),'external_dependencies':len(subset)-len(deps),
  'fresh_owners':sorted(owners),'affected_certificates_compared':len(comparisons),'selected_overlay_modules':[],
  'selected_historical_recipe_modules':[],'builtin_names':sorted(builtins),'exact_root_configuration':configs,
  'authenticated_original_members_read':selected_inputs,'comparisons':comparisons,
  'raw_namespace_materialized':False,'compiler_network_or_workflow_launched':False,'mathematical_or_fresh_consumer_acceptance':False,
  'script_sha256':digest(Path(__file__))}
 result=output/'positive-certificate-review.json';result.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
 print(json.dumps({'report':str(result),'report_sha256':digest(result),'script_sha256':digest(Path(__file__)),'affected':len(comparisons),'full_DAG':len(dag),'subset_DAG':len(subset)},indent=2))
if __name__=='__main__':main()
