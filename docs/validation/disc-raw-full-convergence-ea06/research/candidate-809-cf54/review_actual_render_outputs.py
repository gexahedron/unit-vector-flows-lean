#!/usr/bin/env python3
"""Read-only complete actual candidate rendering/document comparison; no builder."""
from pathlib import Path
from collections import Counter
import copy
import datetime as dt
import hashlib
import json
import stat
import xml.etree.ElementTree as ET

OUT = Path("/home/agent/ea06-gap-review-809-render")
BASE = OUT / "baseline"
COMMON = Path("/home/agent/jain-rawdisc-ea06/candidate-success-48649000450-attempt-1")
AFTER = COMMON / "files"
BEFORE = Path("/home/agent/jain-rawdisc-ea06/candidate-failure-48645453870-attempt-1/extracted")
TARGET = "collar-coverage--disc-raw-full-convergence"
EVIDENCE = "docs/validation/disc-raw-full-convergence-ea06/"
RECEIPTS = EVIDENCE + "candidate-48649000450-1/"
META = ("blueprint/milestones.json","blueprint/atomic/catalogue.json",
        "blueprint/evidence/complete-source-audit.json","blueprint/index.html",
        "blueprint/dependency_graph.svg","README.md","blueprint/README.md",
        "leftover_plan.md","blueprint/layout-audit.json")
seen = {}
def sha(b):
    return hashlib.sha256(b).hexdigest()
def oid(b):
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def read(p, expected=None):
    p = p.resolve()
    assert p.is_file() and not p.is_symlink()
    b = p.read_bytes()
    digest = sha(b)
    if expected is not None:
        assert digest == expected, str(p)
    if str(p) in seen:
        assert seen[str(p)] == digest
    seen[str(p)] = digest
    return b
def pairs(items):
    d={}
    for k,v in items:
        assert k not in d
        d[k]=v
    return d
def parsed(b):
    return json.loads(b,object_pairs_hook=pairs)
def payload(b):
    text=b.decode()
    marker="\nconst data = "
    assert text.count(marker)==1
    start=text.index(marker)+len(marker)
    value,end=json.JSONDecoder(object_pairs_hook=pairs).raw_decode(text,start)
    assert text[end:].startswith(";\nconst nodes = new Map(")
    return value

index_raw=read(COMMON/"export-index.json","8bf5fe88f313543cd63a4d912d114812786f1460da0edac6d2074f622efe1eca")
index=parsed(index_raw)
expected_paths=set(META)|{EVIDENCE+"full-packet-verification-report.json.gz","blueprint/archived.html"}|{
    RECEIPTS+n for n in ("admitted-inputs.json","builder-invocation.json","builder.log",
                         "candidate-render-review.json","build-result.json","materialized-files.json","preparer.log")}
assert len(index["files"])==18 and {r["path"] for r in index["files"]}==expected_paths
identities={}
for row in index["files"]:
    assert row["mode"]=="100644" and ".." not in Path(row["path"]).parts
    b=read(AFTER/row["path"],row["sha256"])
    assert len(b)==row["bytes"] and oid(b)==row["git_blob"]
    if "returned_git_blob" in row:
        assert row["returned_git_blob"]==row["git_blob"]
    identities[row["path"]]={k:row[k] for k in ("path","mode","bytes","sha256","git_blob")}
assert index["baseline_commit"]=="80916e15e17f9cc73a478479c25a09e7954d1329"
assert index["proof_commit"]=="cf54ead3f85dcc25709e95a5079e4182fee5bf8a"
assert index["admission_sha256"]=="bd4b5af4953ba4147ab52fac841b1a8f7604eaa6b4dbf2a97c37c9f3fcc9ddc8"
assert index["request_sha256"]=="fd91bbe7aa2ce6206ad30dd72df9f5f35ee7c94279d85db87bca6457ee4cd3df"
review=parsed(read(AFTER/(RECEIPTS+"candidate-render-review.json")))
build=parsed(read(AFTER/(RECEIPTS+"build-result.json")))
invocation=parsed(read(AFTER/(RECEIPTS+"builder-invocation.json")))
materialized=parsed(read(AFTER/(RECEIPTS+"materialized-files.json")))
assert build["controller"]["commit"]=="79103f23505b8c2f82232dda4e0fc94363c7fb63"
assert build["controller"]["run"]=="48649000450" and build["controller"]["attempt"]=="1"
assert build["input_files_sha256"]==build["input_files_sha256_after"]
assert build["preparer_exit_code"]==0 and build["all_other_candidate_files_unchanged"] is True
assert build["candidate_review_sha256"]==sha(read(AFTER/(RECEIPTS+"candidate-render-review.json")))
assert invocation["exit_code"]==0 and invocation["builder_sha256"]=="1c63b6186cec1839127b77a60b1dcc733f2db9164975c8f35efab80e139e5c22"
assert [materialized[k] for k in ("baseline_input_count","pinned_proof_input_count","additional_pinned_lean_count","source_input_count","evidence_file_count","file_count")]==[5430,2953,1634,7083,6,7089]
assert len(materialized["files"])==len({r["path"] for r in materialized["files"]})==7089

old_raw=read(BEFORE/"candidate/blueprint/milestones.json","16cba61e33740766298dcd53564854906829e4d43e3e61b6645648ec15d63e83")
new_raw=read(AFTER/"blueprint/milestones.json")
old_nodes=parsed(old_raw); new_nodes=parsed(new_raw)
on={n["id"]:n for n in old_nodes["nodes"]}; nn={n["id"]:n for n in new_nodes["nodes"]}
assert len(on)==len(nn)==688 and set(on)==set(nn)
assert sum(len(n["needs"]) for n in nn.values())==1696
assert {p for p in on if on[p]!=nn[p]}=={TARGET}
allowed={"status","files","evidence","conditionalOn"}
assert {k:v for k,v in on[TARGET].items() if k not in allowed}=={k:v for k,v in nn[TARGET].items() if k not in allowed}
assert on[TARGET]["status"]=="open" and nn[TARGET]["status"]=="conditional"
assert on[TARGET]["needs"]==nn[TARGET]["needs"] and len(nn[TARGET]["needs"])==5
reverse=copy.deepcopy(new_nodes)
reverse["nodes"]=[copy.deepcopy(on[TARGET]) if n["id"]==TARGET else n for n in reverse["nodes"]]
assert reverse==old_nodes
assert dict(Counter(n["status"] for n in nn.values()))=={"proved":606,"open":77,"conditional":5}

old_page=read(BASE/"blueprint/index.html","db41d9b96c52d6204effcab2a27b3a551d1d07dee15365c1f93d3cb7e1515c74")
new_page=read(AFTER/"blueprint/index.html")
bp=payload(old_page); ap=payload(new_page)
old_generated={n["id"]:n for n in bp["nodes"]}
acceptance=parsed(read(BEFORE/("accepted-evidence/"+EVIDENCE+"original-contract-acceptance.json"),
    "9876fe7e8adf38bf08f183bd948c9bd8826ea2ca0011d4c3afcf47be2d10b386"))
source_map={r["path"]:r["sha256"] for r in old_generated[TARGET]["sources"]}
source_map.update(acceptance["source_sha256"])
generated_target=copy.deepcopy(nn[TARGET])
for key,value in old_generated[TARGET].items():
    if key in {"sources","mathReferences","mathContext","mathReferenceNote"}:
        generated_target[key]=[{"path":p,"sha256":source_map[p]} for p in nn[TARGET]["files"]] if key=="sources" else copy.deepcopy(value)
expected=copy.deepcopy(bp)
expected["nodes"]=[generated_target if n["id"]==TARGET else n for n in expected["nodes"]]
stamp=ap["meta"]["generated"]
assert dt.datetime.fromisoformat(invocation["started"])<=dt.datetime.fromisoformat(stamp)<=dt.datetime.fromisoformat(invocation["finished"])
expected["meta"]["generated"]=stamp
expected["meta"]["source_digest"]=sha(new_raw)
assert ap==expected
assert len(ap["nodes"])==688

SVG="http://www.w3.org/2000/svg"; XLINK="http://www.w3.org/1999/xlink"
ET.register_namespace("",SVG); ET.register_namespace("xlink",XLINK)
old_svg=read(BASE/"blueprint/dependency_graph.svg","b6642102cf3038963ff87ccea9cda4ddf70919b6bd3e5c083ccc544d79b7e086")
new_svg=read(AFTER/"blueprint/dependency_graph.svg")
bt=ET.fromstring(old_svg); at=ET.fromstring(new_svg)
serialize=lambda x:(ET.tostring(x,encoding="unicode")+"\n").encode()
assert serialize(bt)==old_svg and serialize(at)==new_svg
bg=[x for x in bt.iter("{"+SVG+"}g") if x.get("id")=="node-"+TARGET]
ag=[x for x in at.iter("{"+SVG+"}g") if x.get("id")=="node-"+TARGET]
assert len(bg)==len(ag)==1 and bg[0].get("class")==ag[0].get("class")=="node"
assert bg[0].get("data-inputs-formalized")==ag[0].get("data-inputs-formalized")=="false"
eg=copy.deepcopy(bg[0])
shapes=0; links=0
for x in eg.iter():
    if x.tag in {"{"+SVG+"}ellipse","{"+SVG+"}polygon","{"+SVG+"}path"}:
        x.set("fill","#e5d9f2"); x.set("stroke","#8a6ba6"); x.set("stroke-width","1")
        x.attrib.pop("vector-effect",None); shapes+=1
    elif x.tag=="{"+SVG+"}a":
        x.set("{"+XLINK+"}title",nn[TARGET]["title"]+" — Conditional · "+nn[TARGET]["paperLabel"]); links+=1
assert ET.tostring(ag[0])==ET.tostring(eg)
parent=next(p for p in at.iter() if ag[0] in list(p))
offset=list(parent).index(ag[0]); parent.remove(ag[0]); parent.insert(offset,copy.deepcopy(bg[0]))
assert serialize(at)==old_svg

old_layout=read(BASE/"blueprint/layout-audit.json","cb149e8b193d7f44093e842268a74ccdea134c18ce0be068f2adade8f91ed973")
new_layout=read(AFTER/"blueprint/layout-audit.json")
layout=parsed(old_layout)
assert set(layout["files"])=={"milestones.json","layout_areas.json","dependency_graph.svg"}
assert layout["files"]["milestones.json"]==sha(old_raw)
assert layout["files"]["dependency_graph.svg"]==sha(old_svg)
assert layout["files"]["layout_areas.json"]==sha(read(BASE/"blueprint/layout_areas.json"))
expected_layout=old_layout
for before,after in ((sha(old_raw),sha(new_raw)),(sha(old_svg),sha(new_svg))):
    assert expected_layout.count(before.encode())==1
    expected_layout=expected_layout.replace(before.encode(),after.encode(),1)
assert expected_layout==new_layout

counts=Counter(n["status"] for n in ap["nodes"])
legend="\n".join(f'    <span><i class="key {key}"></i>{label} ({counts[key]})</span>'
    for key,label in (("proved","Formalized"),("partial","Partial"),("open","Open"),("conditional","Conditional")) if counts[key])
ready=sum(n["status"]=="open" and all(nn[d]["status"]=="proved" for d in n["needs"]) for n in nn.values())
if ready:
    legend+='\n    <span><i class="key inputs-formalized"></i>Open with formalized inputs ('+str(ready)+')</span>'
template=read(BASE/"blueprint/template.html").decode()
for marker in ("/*BLUEPRINT_DATA*/","<!--BLUEPRINT_DAG-->","<!--BLUEPRINT_LEGEND-->"):
    assert template.count(marker)==1
page=template.replace("/*BLUEPRINT_DATA*/",json.dumps(expected,ensure_ascii=False).replace("<","\\u003c"))
page=page.replace("<!--BLUEPRINT_DAG-->",new_svg.decode()).replace("<!--BLUEPRINT_LEGEND-->",legend)
assert page.encode()==new_page
assert read(AFTER/"blueprint/archived.html")==read(BASE/"blueprint/archived.html",
    "2560fa8842fcf92956fb9cc8d51d1c3025059bad0c0bb6d0100b94afc7ed6a2f")

before_head="**688 actions and 1696 arrows: 606 Formalized, 78 Open and 4 Conditional**"
after_head="**688 actions and 1696 arrows: 606 Formalized, 77 Open and 5 Conditional**"
leftover_head="**697 actions and 1740 arrows: 604 Formalized, 82 Open and 11 Conditional**"
doc_results=[]
for name,expected_sha in (
    ("README.md","61fbc58956cad75d7abb977c4831dd26657d7fbcee406310c978fa30cb2f4ded"),
    ("blueprint/README.md","804e798166d893713ea14d80510397a6514f81d6b3b8ff89ce35d83be2b3ffb2"),
    ("leftover_plan.md","dc8961d2cc3c756be20e1192869a9f400af5c3e97f52fc1a47662a05708c20d2"),
):
    previous=read(BEFORE/"candidate"/name).decode()
    actual=read(AFTER/name,expected_sha).decode()
    span=leftover_head if name=="leftover_plan.md" else before_head
    link=("../" if name=="blueprint/README.md" else "")+EVIDENCE+"README.md"
    note=("The [same-family raw disc convergence deduction]("+link+") is now **Conditional** for the "
          "same selected local S and its complete face carrier, before choosing a collar. It retains the same "
          "P/W/C, physical scale, both sides, node and marked disc. Physical jets and the separately supplied "
          "full signed labelled class remain explicit; the existing local same-zero theorems supply native "
          "recovery and integrability. Neither jets nor integrability supplies class equality. All five "
          "current prerequisites and peer reductions are unchanged; ordinary-stage heads are supporting only.\n\n")
    anchor="# Remaining work on the manuscript proof\n\n" if name=="leftover_plan.md" else "The current active blueprint has "
    assert previous.count(span)==previous.count(anchor)==1
    projection=previous.replace(span,after_head)
    projection=projection.replace(anchor,anchor+note if name=="leftover_plan.md" else note+anchor,1)
    assert actual==projection
    assert actual.replace(note,"",1).replace(after_head,span,1)==previous
    doc_results.append({"path":name,"bytes":len(actual.encode()),"sha256":sha(actual.encode()),
                        "full_projection_and_inverse_exact":True})

for name,digest in seen.items():
    assert sha(Path(name).read_bytes())==digest, "Review input mutated: "+name
receipt={
    "schema":"ea06-disc-raw-independent-actual-render-review/v1",
    "result":"complete-actual-render-and-documents-accepted",
    "reviewer":"gap_scout",
    "candidate":{"controller":"79103f23505b8c2f82232dda4e0fc94363c7fb63","run":48649000450,"attempt":1,
                 "export_index_git_blob":"d05a76cb34548e2e2830919fb163d7c26a905de2","export_index_sha256":sha(index_raw),
                 "candidate_review_sha256":sha(read(AFTER/(RECEIPTS+"candidate-render-review.json")))},
    "actual_baseline":{"commit":"80916e15e17f9cc73a478479c25a09e7954d1329","run":48643171123,"attempt":1,
                       "report_sha256":"d972431645e50fdce9368ed414e8e26d2e6e423bc9b61d5701a354697b1face7"},
    "current_main_compatibility":{"commit":"bb44945f98ec645ce5a508fca7388aa3b237ae75",
        "receipt_git_blob":"3ee527b66e521feea3247593e06192fe41167a65",
        "receipt_sha256":"16b1c1968c6012ccf76d9c5aa75a74b286a4af7e363ec64f72c4b4fb8bb78a12",
        "actual809_render_relabelled":False,"new_peer_source_certification_claim":False},
    "checks":{"all18_export_bytes_SHA256_GitOID_exact":True,"complete_payload_exact_except_one_reviewed_target_and_bound_meta":True,
              "all687_other_rendered_nodes_and_entire_remaining_payload_preserved":True,
              "complete_HTML_reconstructed_from_exact_template_verified_payload_graph_and_legend":True,
              "whole_SVG_inverse_exact_after_only_target_status_attributes":True,
              "target_shapes_changed":shapes,"target_link_titles_changed":links,
              "all_other_geometry_and_SVG_bytes_preserved":True,
              "complete_layout_audit_bytes_preserved_except_two_actual_content_hashes":True,
              "layout_areas_hash_preserved":True,"archive_full_bytes_preserved":True,
              "all_three_count_documents_exact_with_peer_and_historical_prose_preserved":True,
              "actual_timestamp_within_recorded_builder_interval":True,
              "private_input_before_after_receipts_equal":True,"review_inputs_stable":True},
    "counts":{"nodes":688,"edges":1696,"proved":606,"open":77,"conditional":5,
              "sources_before":3342,"sources_after":3352,"materialized_sources":7083,"materialized_total":7089},
    "actual_generated":stamp,"documents":doc_results,
    "rendered_output_identities":[identities[p] for p in ("blueprint/index.html","blueprint/dependency_graph.svg","blueprint/layout-audit.json","blueprint/archived.html")],
    "actual_export_count":18,"reviewed_input_count":len(seen),
    "reader_source_sha256":sha(Path(__file__).read_bytes()),
    "scope":"Independent actual renderer/document/archive acceptance. Mathematical target/catalogue/source-audit/evidence linkage is separately reviewed by claims_review; root retains the final complete Git-tree and current-main preservation check. This reader ran no builder, Lean, network or Git mutation.",
}
out=OUT/"independent-actual-render-review.json"
out.write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps({"receipt":str(out),"bytes":out.stat().st_size,"sha256":sha(out.read_bytes()),
                  "reader_sha256":receipt["reader_source_sha256"],"result":receipt["result"],
                  "reviewed_inputs":len(seen),"generated":stamp},indent=2))
