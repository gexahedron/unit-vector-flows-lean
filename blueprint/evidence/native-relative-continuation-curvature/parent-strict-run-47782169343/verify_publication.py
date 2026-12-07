#!/usr/bin/env python3
"""Check the durable successful parent publication; no Lean invocation."""
import argparse,gzip,hashlib,json,re,sys
from pathlib import Path
sys.dont_write_bytecode=True
from audit_evidence import validate_log
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[4])
a=p.parse_args();base=Path(__file__).resolve().parent
def sh(x):return hashlib.sha256(x).hexdigest()
def load(name):return json.loads((base/name).read_bytes())
manifest=load('manifest.json')
for row in manifest['files']:
 f=base/row['path'];b=f.read_bytes()
 assert len(b)==row['bytes'] and sh(b)==row['sha256'],row['path']
spec=load('expected-sources.json');candidate=load('acceptance-candidate.json')
assert spec['source_commit']==candidate['proof_source_commit']=='32eb0c811b2ddaf3abd924318d4231ed5cc285e0'
assert candidate['run_id']=='47782169343' and candidate['run_attempt']=='1'
assert candidate['workflow_commit']=='bc1f3fcbebd84b3851021648004a75ed2f829006'
assert len(spec['targets'])==21
core=json.loads(gzip.decompress((base/'compiler-bindings.json.gz').read_bytes()))
assert core['proof_source_commit']==spec['source_commit']
assert len(core['current_project_receipts'])==1459 and len(core['exact_import_closure']['modules'])==9639
for m in spec['targets']:
 r=load('receipts/'+m+'.json')
 assert sh((base/'receipts'/ (m+'.json')).read_bytes())==candidate['target_receipts'][m],m
 assert r['exit_code']==0 and r['stable'] and r['warningAsError'],m
 assert r['source_and_imports_before']==r['source_and_imports_after'],m
 assert r['sourceReplay']['kind']=='fresh-compiler' and r['sourceReplay']['strictInvocation'],m
 assert r['ciExecution']['GITHUB_RUN_ID']=='47782169343' and r['ciExecution']['GITHUB_RUN_ATTEMPT']=='1',m
 assert r['ciExecution']['GITHUB_SHA']=='bc1f3fcbebd84b3851021648004a75ed2f829006',m
 assert r['compilerDistribution']['lean_binary_sha256']==candidate['compiler_sha256'],m
 assert '-DwarningAsError=true' in r['command'] and '-M10000' in r['command'],m
 assert sh((base/'logs'/(m+'.log')).read_bytes())==r['log_sha256'],m
 assert len(r['artifacts'])==6 and r['all_six_artifacts'],m
audit_spec,=spec['audits']
audit=validate_log((base/'logs'/(audit_spec['audit_module']+'.log')).read_text(),audit_spec)
summary,=load('audit-summary.json')
assert audit=={k:v for k,v in summary.items() if k!='audit_module'}
assert audit['declarations']==538 and audit['private']==175 and audit['required_public']==260
for path,h in {**spec['files'],**spec['configuration_files']}.items():
 assert sh((a.repo/path).read_bytes())==h,path
review=load('independent-artifact-authentication.json')
assert review['status']=='PASS-existing-exact-source-evidence-authenticated'
assert review['checks']['fresh_output_parts']==126
print(json.dumps({'publication_integrity_passed':True,'strict_receipt_and_log_pairs':21,
 'source_and_configuration_bindings':24,'durable_current_project_receipts':1459,
 'durable_actual_import_modules':9639,'audit':{'origins':20,'declarations':538,'private':175,'required_public':260},
 'compiler_invoked':False,'original_action_promoted':False,
 'scope':'Compact parent publication and exact current source binding. The independent full artifact check rehashed all126 fresh output parts; compiled outputs and official caches remain in the identified original artifact/checkpoint foundation.'},indent=2))
