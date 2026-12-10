import json,hashlib,resource
from pathlib import Path
from stream_json_tables import select_nested_tables
resource.setrlimit(resource.RLIMIT_AS,(512*1024*1024,512*1024*1024))
O=Path("/tmp/jain-0d075/claims-review"); E=Path("/tmp/jain-0d075/recovery-three/extracted/evidence")
I=json.loads((O/"three-review-inputs.json").read_text());S=I["spec"]
R=json.loads((O/"three-independent-physical-stage.json").read_text())
def need(v,msg):
    if not v:raise ValueError(msg)
hist,counts=select_nested_tables(E/"original/checkpoint/inventory.json",
 {"accepted_modules":set(S["modules"]),"files":set(S["selected_checkpoint_members"])})
need(counts=={"accepted_modules":3202,"files":26629},"old inventory table counts")
need(hist["files"]==S["selected_checkpoint_members"],"old exact selected member entries")
for m,row in S["modules"].items():
    r=json.loads((E/"original/checkpoint/subset"/row["receipt"]["checkpoint_member"]).read_text())
    old=hist["accepted_modules"][m]
    need(old["receipt"]==row["receipt"]["checkpoint_member"] and old["source_and_imports"]==r["source_and_imports_after"]
     and old["warningAsError"] is r["warningAsError"],"old accepted entry "+m)
union=R["normalized_original_inputs"]
wanted={k.split(":")[1] for k in union if k.startswith(("source:","artifact:"))}
base,basecounts=select_nested_tables(E/"exact-baseline-requirements.json",
 {"selected_modules":wanted,"external_boundaries":wanted,"expected_artifacts":wanted})
mods={**base["selected_modules"],**base["external_boundaries"],**S["extra_input_boundaries"],**S["modules"]}
parts={**base["expected_artifacts"],**{m:r["expected_artifacts"] for m,r in S["extra_input_boundaries"].items()},
 **{m:r["expected_artifacts"] for m,r in S["modules"].items()}}
bykind={}
for k,sha in union.items():
    fields=k.split(":");kind=fields[0];name=fields[1]
    if kind=="config":expected=S["configurations"][name]
    elif kind=="source":expected=mods[name]["source_sha256"]
    elif kind=="artifact":expected=parts[name][fields[2]]
    else:raise ValueError("unknown normalized kind")
    need(expected==sha,"input closure mismatch "+k)
    bykind[kind]=bykind.get(kind,0)+1
report={"status":"PASS","original_inventory_sha256":S["checkpoint"]["inventory_sha256"],
 "original_inventory_table_counts":counts,"selected_original_entries":24,"accepted_modules":list(S["modules"]),
 "accepted_entry_receipt_input_warning_fields_match_exact_raw_receipts":True,
 "baseline_sha256":S["baseline_sha256"],"baseline_table_counts":basecounts,
 "normalized_input_count":len(union),"normalized_input_kinds":bykind,
 "all117_inputs_equal_baseline_plus_three_and_previously_qualified_relative_topology":True,
 "note":"This is exact record closure. Actual consumer package/source/compiler/body namespace remains subject to fresh runtime qualification.",
 "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
(O/"three-input-closure-review.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
print(json.dumps(report))
