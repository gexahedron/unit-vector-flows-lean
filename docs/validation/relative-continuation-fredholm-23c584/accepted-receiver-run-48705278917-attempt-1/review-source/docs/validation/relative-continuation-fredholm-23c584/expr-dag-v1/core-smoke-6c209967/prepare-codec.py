#!/usr/bin/env python3
from pathlib import Path
import argparse, hashlib, json, shutil
p=argparse.ArgumentParser()
p.add_argument("--label",required=True)
p.add_argument("--source-sha",required=True)
p.add_argument("--helper-sha",required=True)
p.add_argument("--source-commit")
a=p.parse_args()
root=Path(__file__).resolve().parent
src=Path("/workspace/scratch/23c584070777/codec-author/RawSectionAudit.lexical.lean")
data=src.read_bytes()
assert hashlib.sha256(data).hexdigest()==a.source_sha
start=b"-- BEGIN RELATIVE_FREDHOLM_EXPR_DAG\n"
end=b"-- END RELATIVE_FREDHOLM_EXPR_DAG\n"
assert data.count(start)==data.count(end)==1
helper=data[data.index(start):data.index(end)+len(end)]
assert hashlib.sha256(helper).hexdigest()==a.helper_sha
assert b"\npublic import Lean\n" in data
prefix=b"module\npublic import Lean\n\n"
module=prefix+helper
inputs=root/"inputs"
inputs.mkdir(exist_ok=True)
for filename in ["ExprDagCodec.lean","ExprDagSmoke.lean","codec-binding.json"]:
 old=root/filename
 if old.exists():
  b=old.read_bytes()
  (inputs/(filename+"."+hashlib.sha256(b).hexdigest()+".txt")).write_bytes(b)
(root/"ExprDagCodec.lean").write_bytes(module)
(inputs/("RawSectionAudit."+a.label+".lean.txt")).write_bytes(data)
receipt={"label":a.label,"codec_source_commit":a.source_commit,"local_uncommitted":a.source_commit is None,
 "source_bytes":len(data),"source_sha256":a.source_sha,
 "helper_bytes":len(helper),"helper_sha256":a.helper_sha,
 "module_bytes":len(module),"module_sha256":hashlib.sha256(module).hexdigest(),
 "prefix":prefix.decode(),"helper_bytes_modified":False,"project_proof_acceptance":False}
(root/"codec-binding.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt))
