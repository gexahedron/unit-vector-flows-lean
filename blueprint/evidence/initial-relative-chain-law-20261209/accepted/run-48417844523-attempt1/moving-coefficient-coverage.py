"""Read-only bounded source-header estimate; this does not execute Lean."""
from pathlib import Path
import json,re,hashlib,zipfile,subprocess
repo=Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean')
out=repo/'blueprint/evidence/initial-relative-chain-law-20261209/acceptance-candidate/run-48417844523-attempt1'
dag=json.loads((out/'extracted/qualification/current-source-dag.json').read_text())
old=zipfile.ZipFile('/tmp/jain-base-breaking-47977004173-independent/provider.zip')
old_dag=json.loads(old.read('source-dag-final.json'))
original=json.loads(old.read('controls/expected-sources.json'))['dependencies']
roots={
 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry':'8019ed199f8f5f49b4eb74437c059a7916db884a4e8fe40f57f7c04bc18efc57',
 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView':'f2ab5454e3ba4d4613b1cb67be76ff3cab2abcc18cad9a5065b885c62708c672'}
def sha(b):return hashlib.sha256(b).hexdigest()
def strip_comments(s):
 out=[];i=0;depth=0;line=False;string=False
 while i<len(s):
  if line:
   out.append('\n' if s[i]=='\n' else ' ')
   if s[i]=='\n':line=False
   i+=1;continue
  if depth:
   if s[i:i+2]=='/-':depth+=1;out.extend('  ');i+=2;continue
   if s[i:i+2]=='-/':depth-=1;out.extend('  ');i+=2;continue
   out.append('\n' if s[i]=='\n' else ' ');i+=1;continue
  if string:
   if s[i]=='\\':out.extend('  ');i+=2;continue
   if s[i]=='"':string=False
   out.append('\n' if s[i]=='\n' else ' ');i+=1;continue
  if s[i:i+2]=='/-':depth=1;out.extend('  ');i+=2;continue
  if s[i:i+2]=='--':line=True;out.extend('  ');i+=2;continue
  if s[i]=='"':string=True;out.append(' ');i+=1;continue
  out.append(s[i]);i+=1
 assert depth==0
 return ''.join(out)
def header(raw):
 imports=[]
 for line in strip_comments(raw.decode('utf-8-sig')).splitlines():
  line=line.strip()
  if not line or line in ('module','prelude'):continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)',line)
  if not m:break
  names=m[1].split()
  assert all(re.fullmatch(r'[A-Za-z0-9_\u0080-\uffff.]+',n) for n in names)
  imports.extend(names)
 return list(dict.fromkeys(imports))
visited=set();missing={};unresolved=set();builtins=set(old_dag['builtins'])
def path_for(m):
 p=repo/(m.replace('.','/')+'.lean')
 if p.is_file():return p
 found=[p for p in (repo/'.lake/packages').glob('*/'+m.replace('.','/')+'.lean') if p.is_file()]
 assert len(found)<=1
 return found[0] if found else None
def visit(m):
 if m in visited:return
 visited.add(m)
 if m in dag:
  for d in dag[m]['imports']:visit(d)
  return
 if m in builtins:return
 path=path_for(m)
 if path is None:unresolved.add(m);return
 raw=path.read_bytes();imports=header(raw)
 row={'source_relative_path':path.relative_to(repo).as_posix(),'source_sha256':sha(raw),'statically_scanned_header_imports':imports,
      'authenticated_PR185_DAG_coverage':False,'original_3570_project_source_identical':m in original and original[m]['sha256']==sha(raw),
      'original_full_DAG_source_identical':m in old_dag['nodes'] and old_dag['nodes'][m]['source_sha256']==sha(raw)}
 missing[m]=row
 for d in imports:visit(d)
for m,h in roots.items():
 assert sha(path_for(m).read_bytes())==h
 visit(m)
project={m:r for m,r in missing.items() if not r['source_relative_path'].startswith('.lake/')}
external={m:r for m,r in missing.items() if r['source_relative_path'].startswith('.lake/')}
report={'schema':'initial-law-moving-coefficient-source-coverage-20261210/v1','source_commit':'70f879b8eedad0d8814643051272a71b029b7fcc',
 'baseline_run':48417844523,'baseline_artifact':16342343621,'decision':'NOT_COVERED_BY_PR185_AUTHENTICATED_INHERITED_NAMESPACE',
 'roots':{m:{'source_sha256':h,'in_authenticated_DAG':m in dag,'in_authenticated_six_part_map':m in dag} for m,h in roots.items()},
 'bounded_static_header_estimate_only':True,'actual_Lean_header_parser_not_executed':True,
 'missing_project_source_modules':len(project),'missing_external_source_modules':len(external),
 'missing_project_dependencies_excluding_two_targets':len(set(project)-set(roots)),
 'existing_PR185_authenticated_DAG_modules_in_static_closure':len(set(dag)&visited),
 'unresolved_nonbuiltin_modules':sorted(unresolved),'missing_modules':missing,
 'original_3570_project_source_identical_missing_count':sum(r['original_3570_project_source_identical'] for r in project.values()),
 'original_full_DAG_source_identical_missing_count':sum(r['original_full_DAG_source_identical'] for r in missing.values()),
 'new_audit_still_required':True,'exhaustive_owned_origin_audit_found':False,
 'no_build_controller_or_namespace_prepared':True,
 'remaining_gate':'Both implementation roots are absent. A future scoped replay needs actual header admission and qualification or compilation of each missing dependency, fresh checks of both roots, a new exhaustive audit and independent original-contract/evidence acceptance. This is not a two-root-plus-audit replay on the PR185 subset alone.'}
(out/'moving-coefficient-coverage.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('missing_modules','roots')},sort_keys=True))
