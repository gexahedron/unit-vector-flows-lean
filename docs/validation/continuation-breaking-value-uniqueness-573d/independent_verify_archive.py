#!/usr/bin/env python3
"""Read-only common-checkpoint archive verification; extracts no files.

Reconstructed after host replacement. No archive has yet been accepted.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import tarfile

def require(ok,message):
    if not ok:
        raise ValueError(message)

def sha_stream(stream):
    h=hashlib.sha256()
    for block in iter(lambda:stream.read(1024*1024),b''):
        h.update(block)
    return h.hexdigest()

def sha(path):
    with Path(path).open('rb') as f:
        return sha_stream(f)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--archive',type=Path,required=True)
    p.add_argument('--state',type=Path,required=True)
    p.add_argument('--run-id',required=True)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    prefix=PurePosixPath('runs')/args.run_id
    archive=args.archive.resolve()
    with tarfile.open(archive,'r:gz') as packed:
        members=packed.getmembers()
        by_name={m.name:m for m in members}
        require(len(by_name)==len(members),'Duplicate archive members')
        for name,member in by_name.items():
            path=PurePosixPath(name)
            require(member.isfile(),'Nonregular member '+name)
            require(not path.is_absolute() and '..' not in path.parts,'Unsafe member '+name)
        require('checkpoint.json' in by_name,'Missing checkpoint manifest')
        stream=packed.extractfile(by_name['checkpoint.json'])
        require(stream is not None,'Missing manifest payload')
        with stream:
            manifest=json.load(stream)
        inventory=manifest['files_sha256']
        require(set(by_name)=={'checkpoint.json',*inventory},'Manifest inventory mismatch')
        total_bytes=0
        for name,digest in inventory.items():
            require(PurePosixPath(name).is_relative_to(prefix),'Payload from another run '+name)
            stream=packed.extractfile(by_name[name])
            require(stream is not None,'Missing payload '+name)
            with stream:
                require(sha_stream(stream)==digest,'Archive digest mismatch '+name)
            require(sha(args.state/name)==digest,'Payload differs from actual reviewed run '+name)
            total_bytes+=by_name[name].size
    report={'status':'accepted','scope':'Independent exact archive inventory/hash and actual-run identity verification',
            'archive':str(archive),'archive_sha256':sha(archive),'archive_bytes':archive.stat().st_size,
            'payload_files':len(inventory),'payload_bytes':total_bytes,'run_id':args.run_id,
            'recorded_checkpoint_source_commit':manifest['source_commit'],
            'checkpoint_acceptance':manifest['acceptance'],'manifest_payload_sha256':inventory}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='manifest_payload_sha256'},indent=2))

if __name__=='__main__':
    main()
