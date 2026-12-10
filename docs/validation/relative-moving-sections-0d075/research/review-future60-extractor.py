
from pathlib import Path
import ast,json,hashlib,resource,sys
resource.setrlimit(resource.RLIMIT_AS,(512*1024*1024,512*1024*1024))
root=Path("/tmp/jain-0d075/claims-review")
fixture=Path("/tmp/jain-0d075/future60/extractor")
def sha(b):return hashlib.sha256(b).hexdigest()
old=Path("/tmp/jain-0d075/recovery-three/extracted/evidence/executed-helper/extract.py").read_text()
new=(fixture/"extract.py").read_text()
spec_raw=(fixture/"transfer-spec.json").read_text()
assert sha(old.encode())=="5e83cca7665b1d7fb5e43af07e794f9b48cf8a0f1810c0c2c138963f205a0c0a"
assert sha(new.encode())=="b3d00aa013864cd066c723fe03169db2850c00fda03f1d5edb882f01cbf65bc8"
assert sha(spec_raw.encode())=="a3109bffc35d236561bb31889296070e7d0d5ce86fca1c98c86f1331cdb345eb"
def nodes(s):
 t=ast.parse(s)
 return {n.name:ast.get_source_segment(s,n) for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a,b=nodes(old),nodes(new)
expected=["ReadOnlyGithub","checked_json","save","write","stream_copy","part_id","input_id","read_inventory","CountedStream","extract_checkpoint","package"]
assert set(a)==set(b)
unchanged=[n for n in a if a[n]==b[n]]
changed=[n for n in a if a[n]!=b[n]]
assert set(unchanged)==set(expected) and set(changed)=={"check_spec","qualify_records","main"}
assert sha((fixture/"transport.py").read_bytes())=="f41f0556113c2fa4f0d85437815dca410ebb0cea060c8f09bb81ec1e35ff3440"
assert sha((fixture/"stream_json_tables.py").read_bytes())=="4161c2ecba5b5a3cdae2d7c71c6bc5c8fc11c4c0ec4bb56d22c36efe8b0caeec"
sys.path.insert(0,str(fixture)); import extract
future=fixture.parent
sp=json.loads(spec_raw)
frontier=json.loads((future/"frontier.json").read_text())
records=json.loads((future/"record-qualification.json").read_text())
extension=json.loads((future/"extension.json").read_text())
packages=json.loads((future/"external-source-review.json").read_text())
extract.check_spec(sp,frontier,records,extension,packages)
ind=json.loads((root/"future60-original-inventory-selection.json").read_text())
assert set(sp["modules"])==set(ind["modules"])
selected={}
for n,row in sp["modules"].items():
 ours=ind["modules"][n]
 assert row["source_sha256"]==ours["source_sha256"]
 assert row["receipt"]["sha256"]==ours["receipt_identity"]["sha256"]
 assert row["log"]["sha256"]==ours["log_identity"]["sha256"]
 for tag in ("receipt","log"):
  selected[row[tag]["checkpoint_member"]]=ours[tag+"_identity"]
 for suffix,item in ours["artifact_identities"].items():
  name="unit-vector-flows-lean/.lake/build/lib/lean/"+n.replace(".","/")+suffix
  selected[name]=item
 assert row["expected_artifacts"]=={k:v["sha256"] for k,v in ours["artifact_identities"].items()}
assert selected==sp["selected_checkpoint_members"] and len(selected)==480
result={"status":"PASS-source-specification-and-actual-record-fixture","source_sha256":sha(new.encode()),"spec_sha256":sha(spec_raw.encode()),"unchanged_top_level_functions_and_classes":unchanged,"changed_top_level_functions":changed,"selected_modules":len(sp["modules"]),"selected_original_records_and_parts":len(selected),"original_record_pairs":60,"compiler_parts":360,"selected_matches_independent_historical_inventory":True,"actual_check_spec_passed":True,"compiler_invoked":False,"network_or_cache_operations_invoked":False,"peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
(root/"future60-extractor-independent-checks.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print(json.dumps(result))
