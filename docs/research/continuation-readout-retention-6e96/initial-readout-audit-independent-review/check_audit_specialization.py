from pathlib import Path
import ast,hashlib,importlib.util,json,os,re,sys
sys.dont_write_bytecode=True
root=Path('/tmp/jain-6e96-initial-readout-audit-candidate')
review=Path('/tmp/jain-6e96-all-nine-initial-selection-review')
out=Path('/tmp/jain-6e96-initial-readout-audit-independent-review');out.mkdir(exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def oid(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
a=(root/'JainFirst/Pairwise/NativeSelectedContinuationInitialReadoutSelectionAudit.lean').read_bytes()
b=(root/'inputs/accepted-component-audit.lean').read_bytes()
p=(root/'verify_initial_readout_selection_audit_records.py').read_bytes()
q=(root/'inputs/accepted-component-parser.py').read_bytes()
assert sha(a)=='546c5020c752032d385feb42b2d8a84ae10a7aabecb69c8800cbd2b588cc40ab'
assert sha(b)=='1ca9feddc0c5b5ec7b53e8d3c83aaf9b909ac4f35f96fa2c7bb19462c3da5746'
assert sha(p)=='176696a6da381cb97777523f5626c853c7d3463c1970d99b73abde01622496e1'
assert sha(q)=='30ff08e5f58c7db3c2a877a1d12661450b20f6aaec5fdd6d99635e4aa775ea3a'
sub=json.loads((root/'SUBSTITUTIONS.json').read_text())
assert a.decode().split('  let kindOf',1)[0]==sub['audit_header_replacement']['to']
assert b.decode().split('  let kindOf',1)[0]==sub['audit_header_replacement']['from']
replacements=[('ORIGINAL_COMPONENT_','INITIAL_READOUT_'),('Original-component','Initial-readout'),('original-component','initial-readout'),('three-owner original component attachment audit','nine-owner initial readout selection audit'),('original component attachment package','initial readout selection package'),('This package has no explicit private helper contracts; generated origins are still exhaustive.','The five explicit private helper contracts supplement the exhaustive generated-origin scan.')]
assert [(r['from'],r['to']) for r in sub['audit_tail_literal_replacements']]==replacements
old_tail='  let kindOf'+b.decode().split('  let kindOf',1)[1]
new_tail='  let kindOf'+a.decode().split('  let kindOf',1)[1]
forward=old_tail;counts=[]
for before,after in replacements:
 counts.append({'from':before,'to':after,'occurrences':forward.count(before)})
 assert forward.count(before)>0 and after not in forward
 forward=forward.replace(before,after)
assert forward==new_tail
back=new_tail
for before,after in reversed(replacements):back=back.replace(after,before)
assert back==old_tail
setup='run_cmd do\n  let env ← getEnv\n  let fullEnv := env.setExporting false\n  let publicEnv := env.setExporting true\n'
assert a.decode().count(setup)==b.decode().count(setup)==1
# Independently retained source census from the complete nine-owner math review.
inv=json.loads((review/'SOURCE-WRITTEN-INVENTORY.json').read_text())
registry=json.loads((review/'SOURCE-REGISTRY.json').read_text())
source_rows={Path(x['path']).name:x for x in registry['sources']}
pub={};priv={};bodies=[];owners=[];source_pins=[]
ns='JainFirst.Pairwise.NativeSelectedContinuationRegularity.'
for row in inv['owners']:
 meta=source_rows[row['file']];module=meta['logical_module'];owners.append(module)
 data=(root/(module.replace('.','/')+'.lean')).read_bytes()
 assert (len(data),sha(data),oid(data))==(meta['bytes'],meta['sha256'],meta['git_blob'])
 assert data==(review/'candidate'/row['file']).read_bytes()
 source_pins.append({'module':module,'bytes':len(data),'sha256':sha(data),'git_blob':oid(data)})
 for n in row['public_theorems']:pub[ns+n]={'module':module,'kind':'theorem'}
 for n in row['public_definitions']:pub[ns+n]={'module':module,'kind':'definition'};bodies.append(ns+n)
 for n in row['private_helpers']:priv[ns+n]={'module':module,'kind':'theorem'}
spec=importlib.util.spec_from_file_location('candidate_static_inventory',root/'verify_initial_readout_selection_audit_records.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
actual=m.inventory(a.decode())
assert set(actual['owners'])==set(owners) and len(actual['owners'])==9
assert actual['public']==pub and actual['private']==priv and set(actual['public_bodies'])==set(bodies)
assert not actual['private_bodies'] and not actual['structures']
assert len(pub)==46 and len(priv)==5 and len(bodies)==10
imports=re.findall(r'^(public import|import all|import) (\S+)$',a.decode(),re.M)
assert sorted(x[1] for x in imports if x[0]=='public import')==sorted(owners)
assert sorted(x[1] for x in imports if x[0]=='import all')==sorted(owners)
assert [x[1] for x in imports if x[0]=='import']==['Lean']
manifest_path=root/'ci/lean/contributions/continuation-initial-readout-selection-20261211-6e96.json'
mb=manifest_path.read_bytes();manifest=json.loads(mb)
assert set(manifest)=={'name','roots','audits','action'}
assert isinstance(manifest['action'],str) and manifest['action']=='continuation-maps--breaking-sliced-inverse'
assert len(manifest['roots'])==9 and set(manifest['roots'])==set(owners)
assert manifest['audits']==['JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutSelectionAudit']
assert not any('Consumer' in n for n in manifest['roots']+manifest['audits'])
for data in [p,q,(root/'check_candidate.py').read_bytes()]:ast.parse(data.decode())
full=q.decode()
for r in sub['parser_complete_literal_replacements']:
 assert full.count(r['from'])==1 and r['to'] not in full
 full=full.replace(r['from'],r['to'])
assert full==p.decode() and len(sub['parser_complete_literal_replacements'])==8
back=p.decode()
for r in reversed(sub['parser_complete_literal_replacements']):
 assert back.count(r['to'])==1
 back=back.replace(r['to'],r['from'])
assert back==q.decode()
suffix='def verify('+p.decode().split('def verify(',1)[1]
assert suffix=='def verify('+q.decode().split('def verify(',1)[1]
assert sha(suffix.encode())=='b66e537d4c14549c58d0a8482baf16d51926b863d35dc5688ba87b4a0e1c72b8'
negative=[]
for label,call in [('empty original log',lambda:m.verify('',actual)),('changed audit bytes',lambda:m.inventory(a.decode()+'\n'))]:
 try:call()
 except ValueError as e:negative.append({'case':label,'rejected':True,'message':str(e)})
 else:raise AssertionError(label)
report={'schema':'independent-initial-readout-audit-design-check-v1','status':'PASS source-design only; fresh compilation and actual contracts pending','candidate_commit':'2e1fb67621726df4e2c6fabd7260f1a548ce43aa','candidate_tree':'e5b0ee883b3ce2086a5bc59612a87233ebc776bb','base':'5ceb6c9142e135eea4224b002142c639a39c1206','audit':{'bytes':len(a),'sha256':sha(a),'git_blob':oid(a)},'parser':{'bytes':len(p),'sha256':sha(p),'git_blob':oid(p)},'manifest':{'bytes':len(mb),'sha256':sha(mb),'git_blob':oid(mb)},'accepted_audit_sha256':sha(b),'accepted_parser_sha256':sha(q),'nine_original_source_pins':source_pins,'source_counts':inv['counts'],'exact_inventory':actual,'engine_normalizations':counts,'audit_full_header_and_inverse_check':True,'accepted_audit_tail_sha256':sha(old_tail.encode()),'parser_literal_replacements':8,'parser_full_inverse_check':True,'parser_verify_through_main_sha256':sha(suffix.encode()),'parser_verify_through_main_identical':True,'direct_public_and_import_all_owners_exact':True,'fresh_root_count':10,'consumer_excluded':True,'no_predicted_generated_count':True,'static_negative_checks':negative,'no_lean_or_receipt_execution':True,'full_source_closure_not_independently_rerun':True}
(out/'INDEPENDENT-CHECKS.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','audit','parser','manifest','source_counts','fresh_root_count','static_negative_checks']},ensure_ascii=False,indent=2))
