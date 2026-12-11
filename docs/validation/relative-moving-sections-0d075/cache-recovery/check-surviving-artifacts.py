from pathlib import Path
import json,hashlib,os,stat,time,collections

BASE=Path('/tmp/jain-0d075/local-cohort-feasibility')
E=Path('/tmp/jain-0d075/build/hosted/48411989599/artifact/expanded/evidence')
reqbytes=(E/'exact-inherited-cohort-requirements.json').read_bytes()
assert hashlib.sha256(reqbytes).hexdigest()=='95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c'
req=json.loads(reqbytes);del reqbytes
compiler='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
roots=[Path(p) for p in [
 '/workspace/library-files/jain-0b33-historical-cache-1yex9af3/restored/unit-vector-flows-lean/.lake/build/lib/lean',
 '/workspace/scratch/c70ead4e90cf/lean-build/historical-actual-diagnostics/namespace',
 '/workspace/library-files/jain-d032-local/old-cohort-extra-transfer/namespace',
 '/workspace/library-files/jain-d032-local/old-cohort-transfer/namespace',
 '/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/build/lib/lean']]
packages=Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages')
package_names={'Mathlib':'mathlib','TauCeti':'TauCeti','Batteries':'batteries','Aesop':'aesop','Qq':'Qq','Plausible':'plausible','ProofWidgets':'proofwidgets','ImportGraph':'importGraph','LeanSearchClient':'LeanSearchClient','Cli':'Cli'}
hinted=collections.defaultdict(list);index_records=[]
for p in [Path('/workspace/library-files/jain-d032-local/old-cohort-transfer/cohort-index.json'),Path('/workspace/library-files/jain-d032-local/old-cohort-extra-transfer/cohort-index.json')]:
 raw=p.read_bytes();d=json.loads(raw)
 index_records.append({'path':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'modules':d['module_count'],'acceptance':d['acceptance']})
 for m,r in d['modules'].items():
  if m not in req['expected_artifacts'] or r['compiler_sha256']!=compiler:continue
  for suf,row in r['outputs'].items():
   if row['sha256']==req['expected_artifacts'][m].get(suf):
    key=m.replace('.','/')+suf
    for field in ['path','source_path']:
     if field in row:hinted[key].append(Path(row[field]))
 del raw,d

seen={};matched={};missing=[];mismatches=[];unstable=[];read_bytes=0
def digest(p):
 global read_bytes
 before=p.stat();key=(before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns)
 if key in seen:return seen[key],before
 h=hashlib.sha256()
 with p.open('rb') as f:
  while b:=f.read(1048576):h.update(b);read_bytes+=len(b)
 after=p.stat()
 if key!=(after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns):
  unstable.append(str(p));return None,after
 seen[key]=h.hexdigest();return seen[key],after

started=time.time()
for i,(m,parts) in enumerate(sorted(req['expected_artifacts'].items())):
 for suf,want in parts.items():
  rel=m.replace('.','/')+suf
  paths=list(hinted.get(rel,[]))
  if m.startswith('JainFirst.'):
   paths.extend(root/rel for root in roots)
  else:
   package=package_names.get(m.split('.')[0])
   if package:paths.append(packages/package/'.lake/build/lib/lean'/rel)
   paths.extend(root/rel for root in roots)
  unique=[];distinct=set()
  for p in paths:
   if str(p) not in distinct:unique.append(p);distinct.add(str(p))
  found=None;tested=[]
  for p in unique:
   try:
    if not p.is_file():continue
    got,st=digest(p);tested.append(str(p))
   except FileNotFoundError:continue
   if got==want:
    found={'path':str(p),'resolved_path':str(p.resolve()),'sha256':got,'bytes':st.st_size,'device':st.st_dev,'inode':st.st_ino,'mtime_ns':st.st_mtime_ns}
    break
   mismatches.append({'relative':rel,'path':str(p),'expected':want,'actual':got,'bytes':st.st_size})
  if found:matched[rel]=found
  else:missing.append({'module':m,'suffix':suf,'expected':want,'existing_candidates_tested':tested,'candidate_paths':[str(p) for p in unique]})
 if (i+1)%500==0:
  print(json.dumps({'checked_modules':i+1,'matched_parts':len(matched),'missing_parts':len(missing),'physical_bytes_hashed':read_bytes}),flush=True)

report={'schema':'jain-0d075-surviving-exact-artifact-feasibility/v1','assessment_only':True,'compiler_invoked':False,'namespace_created':False,'requirements_sha256':'95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c','authenticated_candidate_indexes':index_records,'expected_project_modules':len(req['selected_modules']),'expected_external_boundary_modules':len(req['external_boundaries']),'expected_parts':sum(map(len,req['expected_artifacts'].values())),'matched_parts':len(matched),'missing_parts':missing,'candidate_variant_mismatches':mismatches,'unstable_candidates':unstable,'matched_body_bytes':sum(r['bytes'] for r in matched.values()),'physical_bytes_hashed':read_bytes,'unique_file_objects_hashed':len(seen),'seconds':time.time()-started,'artifacts':matched}
(BASE/'surviving-artifacts.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['artifacts','candidate_variant_mismatches','missing_parts']},indent=2))
print('MISSING',json.dumps([{'module':r['module'],'suffix':r['suffix']} for r in missing]))
