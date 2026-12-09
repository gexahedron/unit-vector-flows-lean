#!/usr/bin/env python3
"""Verify split progress; optionally replay source/exact-input-qualified outputs.

A replay is dependency acceleration, never a fresh owned-root acceptance gate.
Only private destination namespaces should be supplied. Existing different bytes
are never overwritten. The final gate must still exclude every owned artifact.
"""
import argparse,hashlib,json,pathlib,shutil,tarfile,subprocess,os

if not __debug__:
 raise RuntimeError('Optimized Python disables required assertions; run without -O/PYTHONOPTIMIZE')

PREFIX={'Mathlib':'mathlib','TauCeti':'TauCeti','Aesop':'aesop','Batteries':'batteries',
        'Qq':'Qq','Plausible':'plausible','LeanSearchClient':'LeanSearchClient',
        'ProofWidgets':'proofwidgets','ImportGraph':'importGraph','Cli':'Cli'}

def digest(path):
 h=hashlib.sha256()
 with pathlib.Path(path).open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()

def safe_relative(name):
 p=pathlib.PurePosixPath(name)
 if p.is_absolute() or '..' in p.parts or not p.parts:raise ValueError('Unsafe archive/part name: '+name)
 return pathlib.Path(*p.parts)

class JoinedParts:
 def __init__(self,paths):self.paths=iter(paths);self.current=None
 def read(self,size=-1):
  if size<0:raise ValueError('Unbounded concatenation read forbidden')
  pieces=[]
  while size:
   if self.current is None:
    try:self.current=next(self.paths).open('rb')
    except StopIteration:break
   b=self.current.read(size)
   if b:pieces.append(b);size-=len(b)
   else:self.current.close();self.current=None
  return b''.join(pieces)
 def close(self):
  if self.current:self.current.close()

def verify(parts_path,extract):
 parts=json.loads(parts_path.read_bytes());assert parts['schema']=='jain-1d3d-fresh-progress-parts/v1'
 combined=hashlib.sha256();paths=[];size=0
 for row in parts['parts']:
  p=parts_path.parent/safe_relative(row['path']);assert p.is_file() and p.stat().st_size==row['bytes']
  h=hashlib.sha256()
  with p.open('rb') as f:
   for b in iter(lambda:f.read(1024*1024),b''):h.update(b);combined.update(b);size+=len(b)
  assert h.hexdigest()==row['sha256'],p
  paths.append(p)
 assert size==parts['archive_bytes'] and combined.hexdigest()==parts['archive_sha256']
 if extract:extract.mkdir(parents=True,exist_ok=False)
 joined=JoinedParts(paths);seen=set();manifest=None
 try:
  with tarfile.open(fileobj=joined,mode='r|gz') as tar:
   for item in tar:
    relative=safe_relative(item.name)
    assert item.isfile() and item.name not in seen,item.name
    f=tar.extractfile(item)
    if manifest is None:
     assert item.name=='manifest.json' and item.size<16*1024*1024
     raw=f.read();manifest=json.loads(raw)
     assert manifest['schema']=='jain-source-bound-fresh-progress/v1'
     if extract:(extract/relative).write_bytes(raw)
    else:
     row=manifest['files'][item.name];assert item.size==row['bytes'],item.name
     out=None
     if extract:
      target=extract/relative;target.parent.mkdir(parents=True,exist_ok=True);out=target.open('xb')
     try:
      h=hashlib.sha256()
      for block in iter(lambda:f.read(1024*1024),b''):
       h.update(block)
       if out:out.write(block)
      assert h.hexdigest()==row['sha256'],item.name
     finally:
      if out:out.close()
    seen.add(item.name)
 finally:joined.close()
 assert seen=={'manifest.json',*manifest['files']}
 print(json.dumps({'verification':'passed','archive_sha256':combined.hexdigest(),'members':len(seen),
                   'completed_module_receipts':manifest['passed_module_count'],
                   'fresh_output_artifacts':manifest['fresh_artifact_count'],
                   'acceptance':'none; compiler-progress cache only'},indent=2))
 return manifest

def replay(root,manifest,args):
 repo=args.repo.resolve();ns=args.namespace.resolve();runtime=args.runtime.resolve();packages=args.packages.resolve()
 assert digest(runtime/'bin/lean')==manifest['compiler_sha256']
 for name in ['lean-toolchain','lakefile.toml','lake-manifest.json']:
  assert digest(repo/name)==manifest['files']['configuration/'+name]['sha256'],name
 qualification=json.loads((root/'metadata/qualification.json').read_bytes())
 # Source-qualify every reusable baseline module. This deliberately fails closed
 # when the target checkout/packages differ from the preserved coherent cohort.
 for package in json.loads((repo/'lake-manifest.json').read_bytes())['packages']:
  head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=packages/package['name'],text=True).strip()
  assert head==package['rev'],('package revision mismatch',package['name'])
 for m,row in qualification['modules'].items():
  relative=pathlib.Path(*m.split('.')).with_suffix('.lean');top=m.split('.')[0]
  source=repo/relative if top=='JainFirst' else packages/PREFIX[top]/relative
  assert source.is_file() and digest(source)==row['source_sha256'],('baseline source mismatch',m)
  stem=ns/pathlib.Path(*m.split('.'))
  assert len(row['outputs'])==6,('incomplete baseline output identity',m)
  for suffix,output in row['outputs'].items():
   artifact=pathlib.Path(str(stem)+suffix)
   assert artifact.is_file() and digest(artifact)==output['sha256'],('baseline artifact mismatch',m,suffix)
 runtime_identity=json.loads((root/'metadata/runtime-qualification.json').read_bytes())
 for rel,row in runtime_identity['verified'].items():
  assert digest(runtime/safe_relative(rel))==row['sha256'],('runtime member mismatch',rel)
 old_ns=pathlib.Path(manifest['original_namespace']);old_runtime=pathlib.Path(manifest['original_runtime'])
 def relocated(name):
  p=pathlib.Path(name)
  if p.is_relative_to(old_ns):return ns/p.relative_to(old_ns)
  if p.is_relative_to(old_runtime):return runtime/p.relative_to(old_runtime)
  raise ValueError('Unrecognized recorded imported-artifact path: '+name)
 rows={m:json.loads((root/data['receipt']).read_bytes()) for m,data in manifest['passed_modules'].items()}
 pending=sorted(rows,key=lambda m:rows[m]['started_unix']);admitted={};blocked={}
 ns.mkdir(parents=True,exist_ok=True)
 while pending:
  progress=False
  for m in pending[:]:
   row=rows[m];source=repo/pathlib.Path(*m.split('.')).with_suffix('.lean')
   reason=None
   if not source.is_file() or digest(source)!=row['source_sha256']:reason='current source differs'
   if row['status']!='passed' or row['exit_code']!=0 or not row['inputs_stable']:raise ValueError('Invalid receipt: '+m)
   assert row['compiler_sha256']==manifest['compiler_sha256'] and '-DwarningAsError=true' in row['command']
   if reason is None:
    for old,h in row['imports_sha256'].items():
     p=relocated(old)
     original=pathlib.Path(old)
     if original.is_relative_to(old_ns) and original.suffix=='.olean':
      dep='.'.join(original.relative_to(old_ns).with_suffix('').parts)
      if dep in rows and dep not in admitted:
       reason='fresh dependency not source/input-qualified yet: '+dep;break
     if not p.is_file() or digest(p)!=h:reason='import artifact missing/different: '+str(p);break
   outputs=manifest['passed_modules'][m]['outputs']
   if reason is None:
    for rel,h in outputs.items():
     p=ns/safe_relative(rel)
     if p.exists() and digest(p)!=h:reason='existing destination differs: '+str(p);break
   if reason is not None:blocked[m]=reason;continue
   admitted_outputs={}
   for rel,h in outputs.items():
    relative=safe_relative(rel);p=ns/relative
    if not p.exists():
     p.parent.mkdir(parents=True,exist_ok=True)
     temporary=p.with_name(p.name+'.replay-tmp')
     with (root/'outputs'/relative).open('rb') as src,temporary.open('xb') as dst:shutil.copyfileobj(src,dst)
     try:
      assert digest(temporary)==h
      try:os.link(temporary,p)
      except FileExistsError:
       if not p.is_file() or digest(p)!=h:raise ValueError('Concurrent different destination: '+str(p))
     finally:temporary.unlink()
    assert digest(p)==h
    suffix=str(p)[len(str(ns/pathlib.Path(*m.split('.')))):]
    admitted_outputs[suffix]={'path':str(p),'sha256':h}
   admitted[m]={'source_sha256':row['source_sha256'],'outputs':admitted_outputs,
                'producer':'verified-fresh-progress-receipt-replay',
                'original_receipt_sha256':manifest['files'][manifest['passed_modules'][m]['receipt']]['sha256']}
   pending.remove(m);blocked.pop(m,None);progress=True
  if not progress:break
 result={'schema':'jain-verified-fresh-progress-replay/v1','acceptance':'dependency acceleration only',
         'modules':admitted,'blocked':blocked,'complete':not pending}
 (root/'replay-result.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
 print(json.dumps({'replayed':len(admitted),'blocked':len(blocked),'result':str(root/'replay-result.json')},indent=2))
 return 0 if not pending else 1

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--parts-manifest',type=pathlib.Path,required=True)
 p.add_argument('--extract-to',type=pathlib.Path);p.add_argument('--replay',action='store_true')
 for n in ['repo','namespace','runtime','packages']:p.add_argument('--'+n,type=pathlib.Path)
 args=p.parse_args();manifest=verify(args.parts_manifest,args.extract_to)
 if args.replay:
  if not args.extract_to or any(getattr(args,n) is None for n in ['repo','namespace','runtime','packages']):p.error('--replay requires --extract-to, --repo, --namespace, --runtime and --packages')
  return replay(args.extract_to,manifest,args)
 return 0
if __name__=='__main__':raise SystemExit(main())
