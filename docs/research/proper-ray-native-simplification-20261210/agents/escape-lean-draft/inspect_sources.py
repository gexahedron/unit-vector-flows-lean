#!/usr/bin/env python3
"""Read-only textual source/import inspection, not Lean dependency qualification."""
import collections,hashlib,json,pathlib,re,subprocess
HERE=pathlib.Path(__file__).resolve().parent
ROOT=HERE.parents[4]
WARM=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean')
TOOLCHAIN=pathlib.Path('/Users/n.ulyanov/.elan/toolchains/leanprover--lean4---v4.36.0')
sha=lambda b:hashlib.sha256(b).hexdigest()
manifest=json.loads((WARM/'lake-manifest.json').read_bytes())
assert (ROOT/'lake-manifest.json').read_bytes()==(WARM/'lake-manifest.json').read_bytes()
assert (ROOT/'lean-toolchain').read_bytes()==(WARM/'lean-toolchain').read_bytes()
roots=[(p['name'],WARM/'.lake/packages'/p['name']) for p in manifest['packages']]+[('toolchain',TOOLCHAIN/'src/lean'),('toolchainLake',TOOLCHAIN/'src/lean/lake')]
def clean(s):
 out=[];i=0;depth=0;quote=False
 while i<len(s):
  if depth:
   if s[i:i+2]=='/-':depth+=1;i+=2
   elif s[i:i+2]=='-/':depth-=1;i+=2
   else:out.append('\n' if s[i]=='\n' else ' ');i+=1
  elif quote:
   if s[i]=='\\':out.extend('  ');i+=2
   elif s[i]=='"':quote=False;out.append(' ');i+=1
   else:out.append('\n' if s[i]=='\n' else ' ');i+=1
  elif s[i:i+2]=='/-':depth=1;i+=2
  elif s[i:i+2]=='--':
   j=s.find('\n',i);i=len(s) if j<0 else j
  elif s[i]=='"':quote=True;out.append(' ');i+=1
  else:out.append(s[i]);i+=1
 return ''.join(out)
def imports(data):
 found=[]
 for m in re.finditer(r'(?m)^\s*(?:(?:public|meta)\s+)*import\s+([^\n]+)',clean(data.decode())):
  found.extend(t for t in m.group(1).split() if t not in {'all','meta'} and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*",t))
 return found
def locate(mod):
 rel=pathlib.Path(*mod.split('.')).with_suffix('.lean')
 for owner,root in roots:
  p=root/rel
  if p.is_file():return owner,root,p,rel
 return None
entry=HERE/'EscapeCompactDraft.lean';direct=imports(entry.read_bytes());queue=list(direct);seen={};missing=[]
while queue:
 m=queue.pop()
 if m in seen:continue
 loc=locate(m)
 if loc is None:missing.append(m);seen[m]={'unresolved':True};continue
 owner,root,p,rel=loc;b=p.read_bytes();deps=imports(b)
 artifact=(TOOLCHAIN/'lib/lean'/rel.with_suffix('.olean')) if owner.startswith('toolchain') else root/'.lake/build/lib/lean'/rel.with_suffix('.olean')
 seen[m]={'owner':owner,'path':str(p),'relativePath':rel.as_posix(),'sha256':sha(b),'bytes':len(b),'directImports':deps,'oleanPresentDiagnosticOnly':artifact.is_file(),'oleanPath':str(artifact)}
 queue.extend(d for d in deps if d not in seen)
used={x['owner'] for x in seen.values() if 'owner' in x};packages={}
for p in manifest['packages']:
 if p['name'] not in used:continue
 sourceRoot=WARM/'.lake/packages'/p['name'];actual=subprocess.check_output(['git','rev-parse','HEAD'],cwd=sourceRoot,text=True).strip();assert actual==p['rev'],(p['name'],actual,p['rev'])
 packages[p['name']]={'expectedCommit':p['rev'],'actualCommit':actual}
 if p['name']=='mathlib':
  tree={}
  for line in subprocess.check_output(['git','ls-tree','-rz','--full-tree','HEAD'],cwd=sourceRoot).split(b'\0'):
   if line:
    meta,path=line.split(b'\t',1);tree[path.decode()]=meta.decode().split()[2]
  for row in seen.values():
   if row.get('owner')=='mathlib':
    b=pathlib.Path(row['path']).read_bytes();oid=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest();assert oid==tree[row['relativePath']],row['path'];row['matchesPinnedGitBlob']=True;row['gitBlob']=oid
out={'schema':'textual-pinned-import-feasibility/v1','status':'SOURCE_INSPECTION_ONLY_UNCOMPILED','baseline':'82ac107abaf37ef4eb8740863f12d5bd90cf1bfd','draftSha256':sha(entry.read_bytes()),'directExternalImports':direct,'packages':packages,'toolchain':'leanprover/lean4:v4.36.0','warmCheckout':str(WARM),'manifestSha256':sha((ROOT/'lake-manifest.json').read_bytes()),'toolchainPinSha256':sha((ROOT/'lean-toolchain').read_bytes()),'closureCounts':dict(collections.Counter(x.get('owner','UNRESOLVED') for x in seen.values())),'moduleCount':len(seen),'unresolvedSourceModules':sorted(set(missing)),'missingOle anCount':sum(not x.get('oleanPresentDiagnosticOnly',False) for x in seen.values()),'noJainOrTauCetiImports':not any(m.startswith(('JainFirst','TauCeti')) for m in seen),'modules':dict(sorted(seen.items())),'limits':'Textual imports parsed from local source files; presence of old oleans is diagnostic only. This is not a Lean parser/type check, compiled lineage check, fresh audit or accepted checkpoint. No compiler, build, provisioning, copy, network or model called.'}
out['missingOleanCount']=out.pop('missingOle anCount')
(HERE/'import-closure.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='modules'},indent=2))
