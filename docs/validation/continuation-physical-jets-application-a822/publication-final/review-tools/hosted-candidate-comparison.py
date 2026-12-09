#!/usr/bin/env python3
"""Read-only semantic binding of the hosted candidate to the accepted local one."""
import copy, hashlib, json, subprocess
from pathlib import Path
REPO=Path('/tmp/jain-a822-publication-repo')
OUT=Path('/tmp/jain-a822-hosted-candidate-binding')
LOCAL='45cf3496d26e71fa563a9066cec4f1cd460eb5be'
HOSTED='20790f80688303995c0f0193709fd81f2c26e656'
INPUT='50f2ea3f66a0060104d62bc20ee336ff7e37d478'
INDEX='blueprint/index.html'
def sha(b): return hashlib.sha256(b).hexdigest()
def require(ok,msg):
 if not ok: raise ValueError(msg)
def git(*a): return subprocess.check_output(['git',*a],cwd=REPO)
def blob(rev,path): return git('show',rev+':'+path)
def tree(rev):
 out={}
 for row in git('ls-tree','-r','-z',rev).split(b'\0'):
  if row:
   header,name=row.split(b'\t',1); out[name.decode()]=tuple(header.decode().split())
 return out
accept_path=Path('/tmp/jain-a822-actual-candidate-review/actual-candidate-acceptance-v1.json')
require(sha(accept_path.read_bytes())=='3d1a15858f3e3ceac00d523cdc00d9cc7cf88194380b02e5633def6a90e89f63','Accepted local review identity')
accepted=json.loads(accept_path.read_bytes())
require(accepted['candidate_commit']==LOCAL and accepted['status']=='accepted-actual-candidate-relative-to-current-main','Local acceptance binding')
require(git('rev-list','--parents','-n','1',HOSTED).decode().split()==[HOSTED,INPUT],'Hosted candidate sole parent')
old,new=tree(LOCAL),tree(HOSTED)
require(old.keys()==new.keys(),'Full tree path inventory differs')
changed=sorted(p for p in old if old[p]!=new[p])
require(set(changed)<={INDEX},'A non-index tree entry differs')
old_raw,new_raw=blob(LOCAL,INDEX),blob(HOSTED,INDEX)
def extract(raw):
 s=raw.decode(); start=s.index('const data = ')+len('const data = ')
 obj,end=json.JSONDecoder().raw_decode(s[start:])
 return obj,s[start:start+end],s[:start],s[start+end:]
old_obj,old_json,old_pre,old_post=extract(old_raw)
new_obj,new_json,new_pre,new_post=extract(new_raw)
old_time,new_time=old_obj['meta']['generated'],new_obj['meta']['generated']
require(isinstance(old_time,str) and isinstance(new_time,str),'Generation timestamps are not strings')
old_obj['meta'].pop('generated'); new_obj['meta'].pop('generated')
require(old_obj==new_obj,'Embedded payload differs beyond meta.generated')
require(old_pre==new_pre and old_post==new_post,'Surrounding HTML differs')
old_literal,new_literal=json.dumps(old_time,ensure_ascii=False),json.dumps(new_time,ensure_ascii=False)
require(old_json.count(old_literal)==new_json.count(new_literal)==1,'Timestamp literal is not unique in payload')
require(old_json.replace(old_literal,'"<GENERATION_TIMESTAMP>"',1)==new_json.replace(new_literal,'"<GENERATION_TIMESTAMP>"',1),'Raw JSON serialization differs beyond timestamp literal')
for row in accepted['files']:
 if row['path']!=INDEX:
  raw=blob(HOSTED,row['path'])
  require(sha(raw)==row['sha256'] and len(raw)==row['bytes'] and new[row['path']][2]==row['git_blob_sha'],'Non-index accepted blueprint file changed')
report={
 'schema':'jain-a822-hosted-candidate-comparison-v1',
 'status':'exact-tree-and-index-timestamp-only-transfer-passed',
 'accepted_local_candidate':LOCAL,'hosted_candidate':HOSTED,
 'accepted_local_tree':git('rev-parse',LOCAL+'^{tree}').decode().strip(),
 'hosted_tree':git('rev-parse',HOSTED+'^{tree}').decode().strip(),
 'hosted_parent':[INPUT],
 'accepted_local_review_sha256':sha(accept_path.read_bytes()),
 'tree_entry_count':len(old),'changed_tree_entries':changed,
 'index_generation_timestamps':{'accepted_local':old_time,'hosted':new_time},
 'index_sha256':{'accepted_local':sha(old_raw),'hosted':sha(new_raw)},
 'index_git_blobs':{'accepted_local':old[INDEX][2],'hosted':new[INDEX][2]},
 'all_other_tree_entries_byte_and_mode_identical':True,
 'all_other_index_payload_fields_and_raw_serialization_identical':True,
 'surrounding_html_identical':True,
 'hosted_validation_report_binding':'pending separate final review',
 'checkout_or_remote_mutations':False,'Lean_execution':False,
}
OUT.mkdir(parents=True,exist_ok=True)
path=OUT/'candidate-comparison-v1.json'; path.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2)); print('comparison_sha256='+sha(path.read_bytes()))
