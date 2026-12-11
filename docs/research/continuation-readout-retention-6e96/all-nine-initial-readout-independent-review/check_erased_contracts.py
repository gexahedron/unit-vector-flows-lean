from pathlib import Path
import re,json,difflib,hashlib
root=Path('/tmp/jain-6e96-all-nine-initial-selection-review')
def clean(src):
 out=[];i=0;depth=0
 while i<len(src):
  if depth:
   if src.startswith('/-',i):depth+=1;i+=2
   elif src.startswith('-/',i):depth-=1;i+=2
   else:
    if src[i]=='\n':out.append('\n')
    i+=1
  elif src.startswith('/-',i):depth=1;i+=2
  elif src.startswith('--',i):
   j=src.find('\n',i);i=len(src) if j<0 else j
  elif src[i]=='"':
   out.append(src[i]);i+=1
   while i<len(src):
    out.append(src[i]);i+=1
    if out[-1]=='\\' and i<len(src):out.append(src[i]);i+=1
    elif out[-1]=='"':break
  else:out.append(src[i]);i+=1
 assert depth==0
 return ''.join(out)
def decls(path):
 s=clean(path.read_text());cmd=re.compile(r'^(?:(?:private|public|protected|noncomputable)\s+)*(theorem|def|variable|local|include|omit|section|end|set_option|open|namespace|import)\b',re.M)
 starts=list(cmd.finditer(s));out={}
 for k,m in enumerate(starts):
  if m.group(1) not in ['theorem','def']:continue
  e=starts[k+1].start() if k+1<len(starts) else len(s)
  b=s[m.start():e].strip();name=re.match(r'(?:(?:private|public|protected|noncomputable)\s+)*(?:theorem|def)\s+(\S+)',b).group(1)
  out[name]=(b,m.group(1))
 return out
def norm(x):return re.sub(r'\s+',' ',x).strip()
def erase(x):
 x=x.replace('NativeRegularAtWithChart','NativeRegularAt').replace('(fun C ↦ Nonempty (ChartReadoutGeometry incl C))','').replace('WithReadout','')
 return x
pd={}
for f in (root/'production').glob('*.lean'):
 for n,(b,k) in decls(f).items():pd[n]=(b,k,f.name)
rows=[]
for f in (root/'candidate').glob('*.lean'):
 for n,(b,k) in decls(f).items():
  if k!='def':continue
  oldname=n.replace('WithReadout','')
  assert oldname in pd,oldname
  old=pd[oldname][0]
  e=erase(b)
  ok=norm(e)==norm(old)
  row={'candidate':f.name,'name':n,'production':pd[oldname][2],'original_name':oldname,'erasure_equal_modulo_whitespace':ok}
  if not ok:row['diff']=''.join(difflib.unified_diff(norm(old).split(' '),norm(e).split(' '),lineterm='\n'))
  rows.append(row)
print(json.dumps(rows,indent=2,ensure_ascii=False))
(root/'ERASED-DEFINITION-CHECK.json').write_text(json.dumps({'method':'Comment-aware source-written command extraction; remove only WithReadout naming suffix, chart property argument and NativeRegularAtWithChart name; normalize whitespace. Not a Lean elaborated-type check.','definitions':rows},indent=2,ensure_ascii=False)+'\n')
