import json,hashlib,subprocess,pathlib,os
repo=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean');old=pathlib.Path('/tmp/jain-pr101-cache-inspection-20261209');out=pathlib.Path('/tmp/jain-base-actual-48389201775-independent');out.mkdir(exist_ok=True)
source='302100deefd4ac931e732174e2081ee67ed6f142';spec=json.loads((old/'controls/expected-sources.json').read_text());paths={m:r['path']for m,r in spec['dependencies'].items()};paths.update({'JainFirst.Unconditional.NativeBaseIndexTwoBreaking.'+n:'JainFirst/Unconditional/NativeBaseIndexTwoBreaking/'+n+'.lean'for n in ['KernelBound','Isolation','Smooth','Profiles','Main','Consumer','Audit','CompleteAudit']})
parser=out/'independent-import-headers.lean';body=(old/'controls/ImportHeaders.lean.txt').read_bytes();assert hashlib.sha256(body).hexdigest()=='62e50db628039902bc12288dcf16522b2c2071bfcb4a25b705298458fc4a2eee';parser.write_bytes(body)
compiler=pathlib.Path(subprocess.check_output(['lean','--print-prefix'],cwd=repo,text=True).strip())/'bin/lean';env=dict(os.environ,LEAN_PATH=str(compiler.parent.parent/'lib/lean'))
rows={};error=out/'independent-import-headers.stderr'
with error.open('wb')as err:
 proc=subprocess.Popen([str(compiler),'-j1','-M2048','--run',str(parser)],cwd=repo,env=env,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=err,text=True)
 try:
  for module,name in sorted(paths.items()):
   path=repo/name;raw=path.read_bytes();sha=hashlib.sha256(raw).hexdigest();gitraw=subprocess.check_output(['git','show',source+':'+name],cwd=repo);assert gitraw==raw,module
   proc.stdin.write(str(path)+'\n');proc.stdin.flush();line=proc.stdout.readline();assert line,('parserstopped',module);row=json.loads(line);assert row['ok'] and all(len(r)==4 and isinstance(r[0],str) and all(type(x)is bool for x in r[1:])for r in row['imports']),module;assert hashlib.sha256(path.read_bytes()).hexdigest()==sha;rows[module]={'path':name,'source_sha256':sha,'imports':row['imports']}
 finally:proc.stdin.close();proc.wait(timeout=30)
assert proc.returncode==0 and len(rows)==3578
receipt={'schema':'independent-base-source-header-preflight/v1','decision':'SOURCE_HEADER_PREFLIGHT_ONLY','reviewer':'trine_contract_review','source_commit':source,'modules':rows,'parser_sha256':hashlib.sha256(body).hexdigest(),'compiler_version':subprocess.check_output([str(compiler),'--version'],text=True).strip(),'native_compiler_sha256':hashlib.sha256(compiler.read_bytes()).hexdigest(),'proof_acceptance':False,'scope':'Independent exact-source native Lean4.36 header parsing only; no project module elaboration or compiler-basis acceptance. Compare these full import/flag rows with actual Linux packet after terminal.'}
(out/'independent-project-source-headers.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n');print(json.dumps({'project_modules':len(rows),'source_commit':source,'parser_sha256':receipt['parser_sha256'],'native_compiler_sha256':receipt['native_compiler_sha256'],'decision':receipt['decision']}))
