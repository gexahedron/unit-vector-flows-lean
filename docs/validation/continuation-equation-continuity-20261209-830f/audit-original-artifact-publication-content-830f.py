#!/usr/bin/env python3
"""Read-only, redacted inspection of the exact original compiler evidence ZIP."""
import collections, hashlib, io, json, os, re, subprocess, tarfile, zipfile
from pathlib import Path
ROOT=Path('/home/agent/jain-830f');HOST=ROOT/'hosted/run-48302958398';OUT=ROOT/'review'
C='6f8e253b4d31f85943402b7810f9375e7a2dea9f';H='ce64be11f681e2d7f4a14d503af8c8fc723df174'
ZIP_SHA='8db05124dc0728c3e11c62868eb9bbb6d7bded7151f653d616c0022421de4482'
INNER_SHA='842d882d1c95ab03258f4e586111175bc04878a1042240fc49aad6f2603c5ad5'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def metadata(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}

def main():
 zip_bytes=(HOST/'evidence.zip').read_bytes();assert len(zip_bytes)==29499366 and sha(zip_bytes)==ZIP_SHA
 with zipfile.ZipFile(io.BytesIO(zip_bytes)) as z:
  assert set(z.namelist())=={'manifest.json','evidence.tar.gz','evidence.sha256'} and len(z.namelist())==3
  outer={n:z.read(n) for n in z.namelist()}
 assert sha(outer['evidence.tar.gz'])==INNER_SHA==outer['evidence.sha256'].decode().split()[0]
 manifest=json.loads(outer['manifest.json']);assert manifest['source_commit']==C
 assert manifest['producer']['PR_HEAD_SHA']==H and manifest['producer']['GITHUB_RUN_ID']=='48302958398'
 run=json.loads((HOST/'run-metadata.json').read_bytes());api=json.loads((HOST/'git-bindings.json').read_bytes())
 assert run['repository']['full_name']=='gexahedron/unit-vector-flows-lean' and run['repository']['private'] is False
 assert run['head_repository']['private'] is False and run['head_sha']==H
 assert api['commit']==C and api['parents'][1]==H
 git_tree=subprocess.check_output(['git','ls-tree','-r','-z',C],cwd=ROOT/'repo',env={**os.environ,'GIT_NO_LAZY_FETCH':'1'})
 tree={}
 for line in git_tree.split(b'\0'):
  if line:
   header,path=line.split(b'\t',1);tree[path.decode()]=header.decode().split()[2]
 with tarfile.open(fileobj=io.BytesIO(outer['evidence.tar.gz']),mode='r:gz') as t:
  members=t.getmembers();assert len(members)==471 and len({m.name for m in members})==471
  assert all(m.isfile() and not Path(m.name).is_absolute() and '..' not in Path(m.name).parts for m in members)
  payloads={m.name:t.extractfile(m).read() for m in members}
 strict=json.loads(payloads['run/strict-results.json']);records={r['module']:r for r in strict['records']}
 owned=set(manifest['owned_roots']);assert set(records)==owned and len(owned)==57
 parts=('.olean.private','.olean.server','.ir.sig','.olean','.ilean','.ir')
 allowed_source_controls={'lean-toolchain':'toolchain-pin','lakefile.toml':'Lake-project-config','lake-manifest.json':'locked-public-package-config',
  'tools/lean/ci.py':'common-build-driver-source','tools/lean/lean_gate.py':'compiler-gate-source',
  'tools/lean/continuation_equation_continuity_evidence_830f.py':'scoped-producer-source',
  '.github/workflows/continuation-equation-continuity-check-830f.yml':'scoped-workflow-source',
  'ci/lean/contributions/continuation-equation-continuity-20261209-830f.json':'owned-root-manifest-source'}
 rules={
  'github-classic-token':rb'gh[pousr]_[A-Za-z0-9]{20,}',
  'github-fine-grained-token':rb'github_pat_[A-Za-z0-9_]{20,}',
  'openai-shaped-secret-key':rb'sk-(?:proj-|svcacct-)?[A-Za-z0-9_-]{20,}',
  'google-api-key':rb'AIza[0-9A-Za-z_-]{35}',
  'slack-shaped-token':rb'xox[baprs]-[A-Za-z0-9-]{15,}',
  'stripe-live-secret-key':rb'sk_live_[A-Za-z0-9]{16,}',
  'aws-access-key-id':rb'(?:AKIA|ASIA)[A-Z0-9]{16}',
  'private-key-header':rb'-----BEGIN (?:RSA |EC |DSA |OPENSSH |ENCRYPTED )?PRIVATE KEY-----',
  'jwt-shaped-token':rb'eyJ[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}',
  'authorization-header-literal':rb'(?i)authorization\s*[:=]\s*[\"\x27]?(?:Bearer|Basic)\s+[A-Za-z0-9_+/.=-]{12,}',
  'literal-secret-assignment':rb'(?i)(?:api[_-]?key|client[_-]?secret|secret[_-]?access[_-]?key|password|passwd|access[_-]?token|refresh[_-]?token)\s*[:=]\s*[\"\x27]?[^\s\"\x27{}]{8,}',
  'credential-bearing-url':rb'(?i)https?://[^\s/\"\x27:@]{1,80}:[^\s/\"\x27@]{1,160}@',
  'signed-or-tokenized-url':rb'(?i)https?://[^\s\"\x27<>\x00]{1,2000}[?&](?:sig|signature|x-amz-signature|x-goog-signature|access_token|token|authorization|auth)=',
  'private-network-url':rb'(?i)https?://(?:localhost|127(?:\.[0-9]{1,3}){3}|10(?:\.[0-9]{1,3}){3}|192\.168(?:\.[0-9]{1,3}){2}|172\.(?:1[6-9]|2[0-9]|3[01])(?:\.[0-9]{1,3}){2})(?::[0-9]+)?(?:/|\b)',
 }
 compiled_rules={k:re.compile(v) for k,v in rules.items()}
 unsafe_components={'.git','.ssh','.aws','.azure','.config','.netrc','.npmrc','.pypirc','id_rsa','id_ed25519','credentials'}
 findings=[];path_findings=[];environment_keys=[];urls=collections.Counter();host_paths=collections.Counter();unknown_paths=[];rows=[];counts=collections.Counter();sizes=collections.Counter();compiled_seen=collections.defaultdict(set)
 def scan(name,data,role):
  for tag,rx in compiled_rules.items():
   for m in rx.finditer(data):findings.append({'member':name,'role':role,'rule':tag,'offset':m.start(),'matched_bytes':len(m.group()),'match_sha256':sha(m.group()),'value':'REDACTED'})
  for m in re.finditer(rb'(?i)https?://([A-Za-z0-9.-]+)(?::[0-9]+)?(?:/|\b)',data):urls[m.group(1).decode().lower()]+=1
  for m in re.finditer(rb'(?:/home/|/Users/|/root/|/workspace/|/tmp/)[^\s\x00\"\x27<>]{1,220}',data):
   v=m.group()
   if v.startswith(b'/home/runner/'):host_paths['standard-GitHub-hosted-runner-path']+=1
   elif v.startswith(b'/tmp/'):host_paths['temporary-path']+=1
   else:unknown_paths.append({'member':name,'offset':m.start(),'matched_bytes':len(v),'match_sha256':sha(v),'value':'REDACTED'})
  if role in {'receipt-or-manifest','outer-manifest'}:
   try:j=json.loads(data)
   except (ValueError,UnicodeDecodeError):return
   def visit(v,pointer=''):
    if isinstance(v,dict):
     for k,w in v.items():
      if re.search(r'(?i)(environment|credential|password|authorization|cookie|secret|(?:^|_)token(?:$|_)|(?:^|_)(?:private|nonpublic)(?:$|_))',k):
       environment_keys.append({'member':name,'json_pointer':pointer+'/'+k,'value_type':type(w).__name__,'value':'REDACTED'})
      visit(w,pointer+'/'+k)
    elif isinstance(v,list):
     for i,w in enumerate(v):visit(w,pointer+'/'+str(i))
   visit(j)
 for name,data in sorted(payloads.items()):
  row={'member':name,'bytes':len(data),'sha256':sha(data)}
  components=Path(name).parts
  if any(p in unsafe_components or p=='.env' or p.startswith('.env.') or p.endswith(('.pem','.key')) for p in components):path_findings.append({'member':name,'rule':'credential-or-environment-file-component'})
  if name.startswith('source/'):
   path=name.removeprefix('source/');assert blob(data)==tree[path]==api['files'][path]
   if path.endswith('.lean'):
    module=path[:-5].replace('/','.');assert module in owned;role='public-owned-Lean-source';assert sha(data)==records[module]['source_sha256']
   else:assert path in allowed_source_controls;role='public-'+allowed_source_controls[path]
   row.update(role=role,repository_path=path,checked_commit=C,git_blob_sha1=blob(data),matches_independent_public_git_binding=True)
  elif name.startswith('run/strict/'):
   rel=name.removeprefix('run/strict/');suffix=next((x for x in parts if rel.endswith(x)),None);assert suffix is not None
   module=rel[:-len(suffix)].replace('/','.');assert module in owned;rec=records[module]
   matches=[v for k,v in rec['outputs_sha256'].items() if k.endswith('/'+rel)];assert matches==[sha(data)]
   compiled_seen[module].add(suffix);role='fresh-owned-compiled-companion';row.update(role=role,module=module,companion=suffix,source_sha256=rec['source_sha256'],matches_original_strict_receipt=True,leading_16_bytes_hex=data[:16].hex())
  elif name.startswith('run/logs/'):
   short=name.removeprefix('run/logs/');role='compiler-or-driver-log'
   if short.endswith('.log') and short[:-4] in owned:
    module=short[:-4];assert sha(data)==records[module]['log_sha256'];row.update(module=module,matches_original_strict_receipt=True)
   else:assert short in {'incremental.log','fresh-driver.log'}
   data.decode('utf-8');row['role']=role
  else:
   assert name in {'manifest.json','run/plan.json','run/strict-inherited.json','run/strict-results.json','run/summary.json'}
   role='receipt-or-manifest';json.loads(data);row['role']=role
  counts[role]+=1;sizes[role]+=len(data);scan(name,data,role);rows.append(row)
 assert all(v==set(parts) for v in compiled_seen.values()) and len(compiled_seen)==57
 scan('ZIP:manifest.json',outer['manifest.json'],'outer-manifest')
 extra=HOST/'job.log'
 if extra.exists():scan('SUPPLEMENT:original-provider-job.log',extra.read_bytes(),'supplemental-provider-log')
 # Source code can legitimately name GH_TOKEN and symbolic workflow secret references;
 # this report records potential credential values, not the mere language word token/private.
 inventory={'schema':'original-compiler-artifact-complete-content-inventory-830f/v1','run_id':48302958398,'artifact_id':16288050965,'zip_sha256':ZIP_SHA,'inner_sha256':INNER_SHA,'members':rows}
 ip=OUT/'original-artifact-content-inventory-48302958398.json';ip.write_text(json.dumps(inventory,sort_keys=True,indent=2)+'\n')
 report={'schema':'original-compiler-artifact-publication-eligibility-inspection-830f/v1','reviewer':'cache_scout','purpose':'Read-only materially new content/provenance evidence after automatic publication rejection; not an approval bypass or permission decision.',
  'repository':'gexahedron/unit-vector-flows-lean','public_repository_evidence':{'original_authenticated_run_metadata':metadata(HOST/'run-metadata.json'),'repository_id':run['repository']['id'],'repository_private':run['repository']['private'],'head_repository_private':run['head_repository']['private']},
  'original_zip':metadata(HOST/'evidence.zip'),'inner_archive_sha256':INNER_SHA,'proof_head':H,'checked_commit':C,'checked_tree':api['tree'],'independent_git_bindings':metadata(HOST/'git-bindings.json'),
  'inspection_script':metadata(Path(__file__)),
  'tar_member_count':len(rows),'uncompressed_bytes_inspected':sum(len(v) for v in payloads.values()),'classification_counts':dict(counts),'classification_bytes':dict(sizes),'complete_member_inventory':metadata(ip),
  'public_source_binding':{'packaged_source_files':65,'all_source_bytes_match_public_repository_git_blobs_at_checked_commit':True,'owned_Lean_sources':57,'build_config_workflow_and_driver_sources':8},
  'compiled_binding':{'owned_modules':57,'companions':342,'all_six_companions_exactly_bound_to_original_fresh_strict_receipts':True,'borrowed_dependency_bodies_in_archive':0,'private_suffix_interpretation':'The57 .olean.private files are standard fresh Lean companion outputs for public source modules. This filename denotes language/compiler visibility, not a separately supplied private repository or credential file.'},
  'credential_or_environment_archive_paths':path_findings,'sensitive_indicator_matches_redacted':findings,'environment_or_credential_json_field_names':environment_keys,
  'network_hostnames_in_uncompressed_bytes':dict(sorted(urls.items())),'absolute_path_classes':dict(host_paths),'unclassified_absolute_paths_redacted':unknown_paths,
  'scan_patterns':{k:v.decode() for k,v in rules.items()},'supplemental_original_job_log':metadata(extra) if extra.exists() else None,
  'source_and_binary_bytes_executed':False,'network_writes':False,'automatic_rejection_remains_respected':True,
  'limitations':['An exact source/public-repository binding and pattern scan are evidence of content provenance and low risk, not a mathematical guarantee against arbitrary hidden encodings or compiler compromise.','Compiled companions are opaque binary data; they were inspected as bytes and source/receipt-bound, never executed.','Producer environment/file-selection analysis is a separate independent review by equation_transport.','No claim that authenticated artifact downloads are already anonymously public.','No raw upload may be resumed merely because this report exists; root must assess the new evidence through the permitted approval process.']}
 rp=OUT/'original-artifact-publication-eligibility-48302958398.json';rp.write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
 print(json.dumps({'report':metadata(rp),'inventory':metadata(ip),'classification':dict(counts),'sensitive_indicator_count':len(findings),'credential_path_count':len(path_findings),'environment_field_count':len(environment_keys),'unclassified_absolute_path_count':len(unknown_paths)},sort_keys=True))

if __name__=='__main__':main()
