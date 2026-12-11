import json, hashlib, re, subprocess
from pathlib import Path
root=Path('/home/agent/homotopy-blueprint-current-158e49')
out=Path('/home/agent/homotopy-evidence-resume-158e49')
actual_head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip()
assert actual_head=='844de0b8beaa113bbe1dacbf871737da4f50b42b', 'Unexpected current source commit'
inventory=json.loads((out/'project-source-inventory.json').read_text())
tracked=set(subprocess.check_output(['git','ls-tree','-r','--name-only','HEAD'],cwd=root,text=True).splitlines())
roots=['JainFirst.Unconditional.HomotopyEndBreakingPreglue.'+s for s in ['Generic','Main','Audit']]
def strip_comments(s):
 result=[];i=0;depth=0;string=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i):depth+=1;i+=2
   elif s.startswith('-/',i):depth-=1;i+=2
   else:
    if s[i]=='\n':result.append('\n')
    i+=1
  elif string:
   if s[i]=='\\':i+=2
   elif s[i]=='"':string=False;result.append(' ');i+=1
   else:
    if s[i]=='\n':result.append('\n')
    i+=1
  elif s.startswith('/-',i):depth=1;i+=2
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j
  elif s[i]=='"':string=True;result.append(' ');i+=1
  else:result.append(s[i]);i+=1
 return ''.join(result)
def imports(s):
 ans=[]
 for line in strip_comments(s).splitlines():
  line=line.strip()
  if not line or line in ('module','prelude'):continue
  match=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not match:break
  ans.extend(match[1].split())
 return ans
queue=list(roots);seen=set();files={};external=set();missing=[];changed=[];edges={}
while queue:
 mod=queue.pop()
 if mod in seen:continue
 seen.add(mod); path=mod.replace('.','/')+'.lean'
 if path not in tracked:
  if mod in roots:source=out/'accepted-source'/path
  elif mod.startswith('JainFirst'):
   missing.append(path);continue
  else:external.add(mod);continue
 else:source=root/path
 if not source.is_file():missing.append(path);continue
 raw=source.read_bytes();h=hashlib.sha256(raw).hexdigest()
 files[path]={'sha256':h,'expected_sha256':inventory.get(path)}
 if h!=inventory.get(path):changed.append(path)
 deps=imports(raw.decode());edges[mod]=deps;queue.extend(deps)
report={'main':'844de0b8beaa113bbe1dacbf871737da4f50b42b','roots':roots,'project_modules':len(files),'external_leaf_imports':len(external),'external_modules':sorted(external),'missing_project_sources':sorted(missing),'changed_project_sources':sorted(changed),'files':dict(sorted(files.items())),'direct_import_graph':dict(sorted(edges.items()))}
(out/'current-import-closure.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['files','direct_import_graph','external_modules']}))

