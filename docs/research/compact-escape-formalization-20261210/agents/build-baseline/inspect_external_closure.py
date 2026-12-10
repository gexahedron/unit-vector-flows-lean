#!/usr/bin/env python3
"""Read-only textual closure/diagnostic-output inspection; never invokes Lean or mutates runtime."""
from pathlib import Path
import collections,hashlib,json,re,subprocess
TARGET=Path(__file__).resolve().parents[5]
HERE=Path(__file__).resolve().parent
PRODUCER=Path('/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1')
TOOLCHAIN=Path('/Users/n.ulyanov/.elan/toolchains/leanprover--lean4---v4.36.0')
def sha(x):return hashlib.sha256(x).hexdigest()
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
 result=[]
 for m in re.finditer(r'(?m)^\s*(?:(?:public|meta)\s+)*import\s+([^\n]+)',clean(data.decode())):
  result.extend(t for t in m.group(1).split() if t not in {'all','meta'} and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*",t))
 return result
manifest=json.loads((PRODUCER/'lake-manifest.json').read_text())
roots=[(p['name'],PRODUCER/'.lake/packages'/p['name']) for p in manifest['packages']]+[('toolchain',TOOLCHAIN/'src/lean'),('toolchainLake',TOOLCHAIN/'src/lean/lake')]
def locate(m):
 rel=Path(*m.split('.')).with_suffix('.lean')
 for owner,root in roots:
  path=root/rel
  if path.is_file():return owner,root,path,rel
 return None
external=['Mathlib.Topology.Sequences','Mathlib.Algebra.Order.Archimedean.Real.Basic','Lean','Init']
queue=list(external);seen={};missing=[]
while queue:
 m=queue.pop()
 if m in seen:continue
 loc=locate(m)
 if loc is None:missing.append(m);seen[m]={'unresolved':True};continue
 owner,root,path,rel=loc;data=path.read_bytes();deps=imports(data)
 artifact=(TOOLCHAIN/'lib/lean'/rel.with_suffix('.olean')) if owner.startswith('toolchain') else root/'.lake/build/lib/lean'/rel.with_suffix('.olean')
 seen[m]={'owner':owner,'relative_path':rel.as_posix(),'source_sha256':sha(data),'direct_imports':deps,'olean_present_diagnostic_only':artifact.is_file(),'olean_path':str(artifact)}
 queue.extend(d for d in deps if d not in seen)
oldpath=TARGET/'docs/research/proper-ray-native-simplification-20261210/agents/escape-lean-draft/import-closure.json'
old=json.loads(oldpath.read_text());old_bad=[];old_missing=[]
for m,row in old['modules'].items():
 loc=locate(m)
 if loc is None:old_bad.append(m+':source_missing');continue
 owner,root,path,rel=loc
 if sha(path.read_bytes())!=row['sha256']:old_bad.append(m+':source_diff')
 artifact=(TOOLCHAIN/'lib/lean'/rel.with_suffix('.olean')) if owner.startswith('toolchain') else root/'.lake/build/lib/lean'/rel.with_suffix('.olean')
 if not artifact.is_file():old_missing.append(m)
used={r['owner'] for r in seen.values() if 'owner' in r};packages={}
for p in manifest['packages']:
 root=PRODUCER/'.lake/packages'/p['name'];head=subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()
 packages[p['name']]={'expected':p['rev'],'actual':head,'matches':head==p['rev'],'used_in_textual_external_closure':p['name'] in used}
owned=['JainFirst.Analysis.CompactEscape','JainFirst.Analysis.CompactEscapeAudit']
proposal=TARGET/'docs/research/compact-escape-formalization-20261210/agents/implementation/proposed'
owned_headers={}
for m in owned:
 path=proposal/Path(*m.split('.')).with_suffix('.lean')
 owned_headers[m]={'present':path.is_file(),'planned_imports':['Mathlib.Topology.Sequences','Mathlib.Algebra.Order.Archimedean.Real.Basic'] if m==owned[0] else [owned[0],'Lean']}
 if path.is_file():owned_headers[m].update(sha256=sha(path.read_bytes()),actual_textual_imports=imports(path.read_bytes()))
project_seen={m for m in seen if m.startswith(('JainFirst','TauCeti'))}
result={'status':'TEXTUAL_PREFLIGHT_ONLY_NOT_COMPILER_QUALIFICATION','producer':str(PRODUCER),'producer_head':subprocess.check_output(['git','-C',str(PRODUCER),'rev-parse','HEAD'],text=True).strip(),'target_head':subprocess.check_output(['git','-C',str(TARGET),'rev-parse','HEAD'],text=True).strip(),'owned_roots':owned,'owned_headers':owned_headers,'external_start_modules':external,'implicit_Init_explicitly_accounted':True,'nonowned_Jain_or_TauCeti_roots':sorted(project_seen),'nonowned_project_baseline':[],'empty_nonowned_project_scope':not project_seen,'external_module_count':len(seen),'external_owner_counts':dict(collections.Counter(r.get('owner','UNRESOLVED') for r in seen.values())),'unresolved':missing,'missing_olean_diagnostic_only':[m for m,r in seen.items() if not r.get('olean_present_diagnostic_only')],'prior_2693_source_hash_mismatches':old_bad,'prior_2693_missing_oleans':old_missing,'prior_inventory_sha256':sha(oldpath.read_bytes()),'packages':packages,'modules':dict(sorted(seen.items())),'limits':'Comment/string-aware textual imports are a preflight, not Lean --src-deps or Lake recipe admission. Existing output presence proves no source/compiler/options/import/output lineage. No .olean hashes, compiler/build/provision/apply/copy/download were performed.'}
(HERE/'external-closure.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in {'modules','packages'}},indent=2))
