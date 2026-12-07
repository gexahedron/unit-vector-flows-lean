from pathlib import Path
import hashlib,json,zipfile
t=Path(__file__).parent
repo=t/'proof-source'
base=t/'authenticated-project-parts'
cfg=['lean-toolchain','lake-manifest.json','lakefile.toml']
closure=json.loads((t/'selected-graph-new-closure.json').read_text())
retained=set(json.loads((t/'restored-project-receipts.json').read_text())['artifacts'])
sha_cache={}
def sha(p):
 if p not in sha_cache:
  if not p.is_file():return None
  with p.open('rb') as f:sha_cache[p]=hashlib.file_digest(f,'sha256').hexdigest()
 return sha_cache[p]
missing=[]
changed=[]
verified=0
verified_project=0
verified_external=0
with zipfile.ZipFile(t/'selected-broken-weights-evidence-47800117891.zip') as e:
 for m in sorted(retained):
  q=json.loads(e.read('receipts/'+m+'.json'))
  assert q['source_and_imports_before']==q['source_and_imports_after']
  expected_root=q['cwd'].rstrip('/')+'/'
  for k,v in q['source_and_imports_before'].items():
   assert k.startswith(expected_root),(m,k)
   rel=k[len(expected_root):]
   external=rel.startswith('.lake/packages/')
   is_lean_output=rel.startswith('.lake/build/lib/lean/')
   f=(base/rel.removeprefix('.lake/build/lib/lean/')) if is_lean_output else (repo/rel)
   val=sha(f)
   if rel=='lake-manifest.json' and val!=v:
    # Parent metadata may name a different checkout path; any difference is recorded explicitly.
    changed.append((m,rel,'manifest'))
   elif val is None:missing.append((m,rel))
   elif val!=v:changed.append((m,rel,'bytes'))
   else:
    verified+=1
    verified_project+=not external
    verified_external+=external
r={'verified':verified,'verified_project':verified_project,'verified_external':verified_external,'missing':missing,'changed':changed}
(t/'selected-replay-input-audit.json').write_text(json.dumps(r,indent=2))
print({k:len(v) if isinstance(v,list) else v for k,v in r.items()})
print('Changed sample:', changed[:15])
from collections import Counter
print('Not yet restored:',Counter('/'.join(p.split('/')[:3]) for _,p in missing))
