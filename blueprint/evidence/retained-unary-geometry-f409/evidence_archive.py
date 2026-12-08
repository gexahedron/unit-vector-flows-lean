#!/usr/bin/env python3
"""Byte-preserving evidence storage. Integrity verification is not proof acceptance.

A descriptor supplies explicit files and context. This program never runs Lean,
changes source, accepts mathematical claims, follows archive links, or overwrites
an extraction destination. The independent reviewer must validate the receipts,
source/input/output graph, actual-origin audit, and public theorem contracts.
"""
import argparse, gzip, hashlib, io, json, pathlib, shutil, tarfile, tempfile

SCHEMA='actual-continuation-endpoint-byte-evidence/v1'
PART_BYTES=4*1024*1024
MAX_TOTAL=1024*1024*1024

def require(value,message):
 if not value:raise ValueError(message)

def unique_json(raw):
 def pairs(rows):
  out={}
  for k,v in rows:
   require(k not in out,'Duplicate JSON key: '+k);out[k]=v
  return out
 return json.loads(raw,object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in ()).throw(ValueError('Nonfinite JSON value: '+x)))

def safe_name(name):
 require(isinstance(name,str) and name and '\\' not in name and '\0' not in name,'Unsafe path')
 p=pathlib.PurePosixPath(name)
 require(not p.is_absolute() and '..' not in p.parts and str(p)==name,'Noncanonical path: '+name)
 return name

def identity(path):
 with pathlib.Path(path).open('rb') as f:
  h=hashlib.file_digest(f,'sha256').hexdigest()
 return {'bytes':pathlib.Path(path).stat().st_size,'sha256':h}

def pretty(x):return (json.dumps(x,ensure_ascii=False,indent=2,sort_keys=True)+'\n').encode()

def write_json(path,x):path.write_bytes(pretty(x))

def pack(descriptor_path,destination):
 spec=unique_json(descriptor_path.read_bytes());require(set(spec)=={'context','files'},'Descriptor requires context and explicit files')
 require(not destination.exists(),'Destination already exists')
 entries={};files={};total=0
 for name,path in sorted(spec['files'].items()):
  safe_name(name);p=pathlib.Path(path);require(p.is_absolute() and p.is_file(),'Not an absolute source file: '+str(p))
  meta=identity(p);total+=meta['bytes'];require(total<=MAX_TOTAL,'Payload exceeds size limit');entries[name]=meta;files[name]=p
 destination.mkdir(parents=True)
 temporary=destination/'payload.tmp'
 with temporary.open('xb') as raw:
  with gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=9,filename='') as gz:
   with tarfile.open(fileobj=gz,mode='w|',format=tarfile.PAX_FORMAT) as tar:
    for name,p in files.items():
     info=tarfile.TarInfo(name);info.size=entries[name]['bytes'];info.mtime=0;info.mode=0o644;info.uid=info.gid=0;info.uname=info.gname=''
     with p.open('rb') as source:tar.addfile(info,source)
     require(identity(p)==entries[name],'Source changed during packing: '+name)
 payload=identity(temporary);parts=[];part_dir=destination/'payload.parts';part_dir.mkdir()
 with temporary.open('rb') as source:
  i=0
  while chunk:=source.read(PART_BYTES):
   name=f'payload.parts/part-{i:04d}';p=destination/name;p.write_bytes(chunk);parts.append(dict(identity(p),path=name));i+=1
 script=destination/'evidence_archive.py';shutil.copyfile(pathlib.Path(__file__),script)
 index={'schema':SCHEMA,'scope':'Storage integrity only; independent executable and mathematical review remains separate.','context':spec['context'],'payload':payload,'part_bytes':PART_BYTES,'parts':parts,'uncompressed_file_bytes':total,'entries':entries,'verifier':dict(identity(script),path=script.name)}
 write_json(destination/'index.json',index)
 verify(destination,None)
 temporary.unlink()
 print(json.dumps({'index':str(destination/'index.json'),'files':len(entries),'payload':payload,'parts':len(parts)},indent=2))

def verify(root,extract):
 index=unique_json((root/'index.json').read_bytes());require(index['schema']==SCHEMA,'Wrong schema')
 entries=index['entries'];require(isinstance(entries,dict),'Invalid entries')
 for name in entries:safe_name(name)
 require(sum(x['bytes'] for x in entries.values())<=MAX_TOTAL,'Oversized entries')
 verifier=index['verifier'];require(identity(root/safe_name(verifier['path']))=={k:verifier[k] for k in ['bytes','sha256']},'Verifier file hash mismatch')
 if extract is not None:require(not extract.exists(),'Extraction destination must not exist')
 seen_parts=set();combined=hashlib.sha256();count=0
 with tempfile.TemporaryFile() as raw:
  for i,part in enumerate(index['parts']):
   name=safe_name(part['path']);require(name==f'payload.parts/part-{i:04d}' and name not in seen_parts,'Duplicate or unordered part');seen_parts.add(name)
   p=root/name;require(p.is_file() and not p.is_symlink(),'Missing or linked payload part')
   expected={k:part[k] for k in ['bytes','sha256']};require(identity(p)==expected,'Payload part hash mismatch: '+name)
   require(0<expected['bytes']<=index['part_bytes'],'Invalid part size')
   with p.open('rb') as source:
    while chunk:=source.read(1024*1024):raw.write(chunk);combined.update(chunk);count+=len(chunk)
  require({'bytes':count,'sha256':combined.hexdigest()}==index['payload'],'Combined payload mismatch')
  raw.seek(0);seen=set();total=0
  if extract is not None:extract.mkdir(parents=True)
  with tarfile.open(fileobj=raw,mode='r|gz') as tar:
   for info in tar:
    name=safe_name(info.name);require(info.isfile() and name in entries and name not in seen,'Unexpected/duplicate/non-file entry: '+name);seen.add(name)
    expected=entries[name];require(info.size==expected['bytes'],'Entry size mismatch: '+name);total+=info.size;require(total<=MAX_TOTAL,'Oversized payload')
    h=hashlib.sha256();size=0;target=None
    if extract is not None:
     p=extract/name;require(p.resolve().is_relative_to(extract.resolve()),'Extraction path escape');p.parent.mkdir(parents=True,exist_ok=True);target=p.open('xb')
    try:
     source=tar.extractfile(info);require(source is not None,'Missing entry data')
     with source:
      while chunk:=source.read(1024*1024):
       h.update(chunk);size+=len(chunk)
       if target is not None:target.write(chunk)
    finally:
     if target is not None:target.close()
    require({'bytes':size,'sha256':h.hexdigest()}==expected,'Entry content mismatch: '+name)
  require(seen==set(entries),'Missing payload entries');require(total==index['uncompressed_file_bytes'],'Uncompressed size mismatch')
 return index

def main():
 p=argparse.ArgumentParser(description=__doc__);g=p.add_mutually_exclusive_group(required=True);g.add_argument('--pack',type=pathlib.Path);g.add_argument('--verify',type=pathlib.Path);p.add_argument('--out',type=pathlib.Path);p.add_argument('--extract',type=pathlib.Path);a=p.parse_args()
 if a.pack:
  require(a.out is not None and a.extract is None,'Pack requires --out and forbids --extract');pack(a.pack,a.out)
 else:
  require(a.out is None,'Verify forbids --out');x=verify(a.verify,a.extract);print(json.dumps({'schema':x['schema'],'verified_files':len(x['entries']),'payload':x['payload'],'scope':'Byte integrity verified; this does not assert proof acceptance.'},indent=2))
if __name__=='__main__':main()
