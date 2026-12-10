#!/usr/bin/env python3
"""Verify original text records; --output-directory is optional and explicit."""
import argparse,hashlib,json,pathlib
p=argparse.ArgumentParser();p.add_argument("--output-directory",type=pathlib.Path);a=p.parse_args()
base=pathlib.Path(__file__).resolve().parent;m=json.loads((base/"original-records.json").read_bytes())
for r in m["records"]:
    if "direct_path" in r: data=(base/r["direct_path"]).read_bytes()
    else:
        pieces=[]
        for s in r["parts"]:
            q=pathlib.PurePosixPath(s["path"]);assert not q.is_absolute() and ".." not in q.parts
            b=(base/q).read_bytes();assert len(b)==s["bytes"] and hashlib.sha256(b).hexdigest()==s["sha256"];pieces.append(b)
        data=b"".join(pieces)
    assert len(data)==r["bytes"] and hashlib.sha256(data).hexdigest()==r["sha256"]
    assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==r["git_blob"]
    if a.output_directory:
        q=pathlib.PurePosixPath(r["logical_path"]);assert not q.is_absolute() and ".." not in q.parts
        dst=a.output_directory/q;dst.parent.mkdir(parents=True,exist_ok=True)
        if dst.exists():assert dst.read_bytes()==data
        else:dst.write_bytes(data)
print(json.dumps({"status":"PASS-lossless-originals","run":m["run"],"records":len(m["records"]),"written":bool(a.output_directory)}))
