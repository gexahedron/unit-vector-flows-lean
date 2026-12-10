
from pathlib import Path
import json,hashlib,os,resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024*1024,256*1024*1024))
base=Path("/tmp/jain-0d075")
author=base/"future60/external-physical-review.json"
raw=author.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="a622cc85149aa053acc137f6615b3a6d769f890a34a49c6411f98bcad9fa1997"
a=json.loads(raw)
original=json.loads((base/"claims-review/future60-new-external-selection.json").read_text())
source_review=json.loads((base/"future60/external-source-review.json").read_text())
assert set(a["selected"])==set(original)==set(source_review["sources"]) and len(original)==4
def sig(st):return (st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns)
def observe(path):
 p=Path(path);lbefore=p.lstat();resolved=p.resolve(strict=True);h=hashlib.sha256()
 with p.open("rb") as f:
  before=os.fstat(f.fileno())
  for b in iter(lambda:f.read(1048576),b""):h.update(b)
  after=os.fstat(f.fileno())
 assert sig(before)==sig(after)==sig(p.stat()) and sig(lbefore)==sig(p.lstat()) and p.resolve(strict=True)==resolved
 return {"path":str(p),"resolved_path":str(resolved),"bytes":before.st_size,"sha256":h.hexdigest(),"stable_before_during_after":True}
out={}
for n,row in a["selected"].items():
 s=observe(row["source"]["path"])
 assert s["sha256"]==original[n]["source_sha256"]==source_review["sources"][n]["sha256"]
 assert s["bytes"]==source_review["sources"][n]["bytes"]
 parts={}
 assert set(row["parts"])==set(original[n]["artifacts"])
 for suffix,claimed in row["parts"].items():
  part=observe(claimed["path"]);expected=original[n]["artifacts"][suffix]
  assert part["sha256"]==expected["sha256"]==claimed["sha256"]
  assert part["bytes"]==expected["bytes"]==claimed["bytes"]
  parts[suffix]=part
 out[n]={"source":s,"parts":parts}
report={"schema":"independent-four-package-body-observation/v1","status":"PASS selected source and all24 compiler-part bytes against authenticated original external inventory","author_report_git_blob":"53d4641422b8527a24489b7aedd1d27f41f55f09","author_report_sha256":hashlib.sha256(raw).hexdigest(),"original_external_inventory_sha256":"de2a5497c5225def49e8577e556c801da2a416b132b1e8dca693bcd79e145f3a","independent_record_review_git_blob":"0a0076ea9a5b2d2f3afe8dba4c83422a9742b781","selected":out,"source_files":len(out),"parts":sum(len(x["parts"]) for x in out.values()),"part_bytes":sum(p["bytes"] for x in out.values() for p in x["parts"].values()),"limits":["Only the four selected families were independently rehashed; the other eight candidates in the author report were not reread.","This is current physical availability, not installation or qualification of a whole surviving cache namespace.","A hosted consumer must recheck actual restored package sources,compiler,transitive availability and part identities before reuse.","No360 new project body, Lean, cache install, reference mutation, theorem acceptance or original-action closure."],"peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
target=base/"claims-review/future60-external-physical-independent-review.json"
target.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
print(json.dumps({k:v for k,v in report.items() if k!="selected"}))
