#!/usr/bin/env python3
"""Independent, read-only audit of this one exact proper-ray proposal."""
import collections, functools, hashlib, json, subprocess
from pathlib import Path
ROOT = Path(__file__).resolve().parents[5]
HERE = Path(__file__).resolve().parent
WRITER = HERE.parent / "route-proposal"
BASE = "82ac107abaf37ef4eb8740863f12d5bd90cf1bfd"
def sha(b): return hashlib.sha256(b).hexdigest()
def load(p): return json.loads(p.read_bytes())
def blob(p): return subprocess.check_output(["git", "show", BASE + ":" + p], cwd=ROOT)
p = load(WRITER / "proposal.json")
l = load(WRITER / "ledger.json")
base = {n["id"]: n for n in json.loads(blob("blueprint/milestones.json"))["nodes"]}
retired = set(p["retiredIds"])
expected_retired = {"collar-coverage--disc-collar-full-convergence", "collar-coverage--disc-injectivity", "collar-coverage--disc-local-fullness", "continuation-maps--breaking-injectivity", "continuation-maps--breaking-local-fullness", "continuation-homotopies--end-breaking-injectivity", "continuation-homotopies--end-breaking-local-fullness"}
expected_new = {"generic-topology--compact-path-arcs", "generic-topology--escape-from-unique-limits", "generic-topology--proper-ray", "collar-coverage--disc-raw-full-convergence"}
assert p["baseline"] == BASE and retired == expected_retired
assert set(p["newRecords"]) == expected_new and not (expected_new & set(base))
assert set(p["changedRecords"]) <= set(base) - retired
assert set(p["immutableOriginals"]["retiredRecords"]) == retired
assert p["immutableOriginals"]["retiredRecords"] == {i: base[i] for i in retired}
assert p["immutableOriginals"]["changedSurvivingRecords"] == {i: base[i] for i in p["changedRecords"]}
assert all(base[i] == n for i, n in p["unchangedProducerRecords"].items())
new = {i: n for i, n in base.items() if i not in retired}
new.update(p["changedRecords"]); new.update(p["newRecords"])
assert all(i == n["id"] for i, n in new.items())
assert all(new[i]["status"] == base[i]["status"] for i in set(base) & set(new))
assert all(base[i]["status"] == "open" for i in retired)
assert all(new[i]["status"] == "open" for i in expected_new)
assert not p["migrationGenerated"] and not p["acceptanceClaimed"]
def edges(d): return {(j, i) for i, n in d.items() for j in n.get("needs", [])}
e0, e1 = edges(base), edges(new)
missing = sorted((a,b) for a,b in e1 if a not in new)
assert not missing

def ancestries(d):
    seen = set()
    @functools.lru_cache(None)
    def walk(i):
        assert i not in seen, ("cycle",i)
        seen.add(i); result = set()
        for j in d[i].get("needs",[]): result.add(j); result.update(walk(j))
        seen.remove(i); return frozenset(result)
    return {i: walk(i) for i in d}
a0, a1 = ancestries(base), ancestries(new)
survivors = set(base) & set(new)
losses = {i: sorted((a0[i] & survivors) - a1[i]) for i in survivors if (a0[i] & survivors) - a1[i]}
assert not losses
root = p["root"]
assert a1[root] | {root} == set(new)
assert a0[root] | {root} == set(base)
assert len(new) == 748
counts = dict(collections.Counter(n["status"] for n in new.values()))
assert counts == {"proved":610,"open":129,"conditional":9}
assert l["nodesAfter"] == len(new) and l["edgesAfter"] == len(e1)
assert l["survivingAncestorLosses"] == losses and l["exactTargetClosure"]
# Independently verify all writer record hashes using its documented byte encoding.
working_encodings=[{"ensure_ascii":False,"indent":2,"trailing_newline":True,"sort_keys":False}]
assert set(p["allFinalRecordSHA256"]) == set(new)
assert all(sha((json.dumps(n,ensure_ascii=False,indent=2)+"\n").encode()) == p["allFinalRecordSHA256"][i] for i,n in new.items())
# Check the actual frozen SVG node centers and panel membership independently.
layout = json.loads(blob("blueprint/frozen_layout.json"))
centers={}
def descendants(x):
    yield x
    for y in x.get("children",[]): yield from descendants(y)
for x in descendants(layout):
    i=x.get("attributes",{}).get("id","")
    if i.startswith("node-"):
        es=[z for z in descendants(x) if z["tag"].endswith("}ellipse")]
        if es: centers[i[5:]]=[float(es[0]["attributes"][c]) for c in ("cx","cy")]
        else:
            polys=[z for z in descendants(x) if z["tag"].endswith("}polygon")]
            assert polys
            pts=[tuple(map(float,v.split(","))) for v in polys[0]["attributes"]["points"].split()]
            centers[i[5:]]=[(min(q[k] for q in pts)+max(q[k] for q in pts))/2 for k in (0,1)]
areas=json.loads(blob("blueprint/layout_areas.json"));panels={}
for a in areas["areas"]:
    for panel in a["panels"]:
        for i in panel["nodeIds"]: panels[i]=[a["id"],panel["id"]]
assert set(centers) == set(base) and set(panels) == set(base)
expected_slots={"collar-coverage--disc-raw-full-convergence":"collar-coverage--disc-injectivity","generic-topology--proper-ray":"collar-coverage--disc-local-fullness","generic-topology--compact-path-arcs":"continuation-maps--breaking-injectivity","generic-topology--escape-from-unique-limits":"continuation-homotopies--end-breaking-injectivity"}
assert set(l["newNodeSlots"])==expected_new
for i,old in expected_slots.items():
    s=l["newNodeSlots"][i]
    assert s["retiredSlot"]==old and s["center"]==centers[old] and s["areaPanel"]==panels[old]
    centers[i]=centers[old];panels[i]=panels[old]
geometry=[]
for a,b in sorted(e1-e0):
    same=panels[a]==panels[b];above=centers[a][1]<centers[b][1]
    geometry.append({"prerequisite":a,"result":b,"from":centers[a],"to":centers[b],"fromPanel":panels[a],"toPanel":panels[b],"samePanel":same,"prerequisiteStrictlyAbove":above})
assert geometry==l["newEdgeGeometry"]
violations=[x for x in geometry if x["samePanel"] and not x["prerequisiteStrictlyAbove"]]
assert violations==l["samePanelDirectionViolations"]==[] and not l["positionsModified"]
# All six coverage/consumer statement+assumption contracts remain literal originals.
consumer_ids=["collar-coverage--disc-coverage","collar-coverage--parameter-full-convergence","continuation-maps--breaking-coverage","continuation-maps--boundary-gluing","continuation-homotopies--end-breaking-coverage","continuation-homotopies--parameter-boundary-topology"]
for i in consumer_ids:
    assert all(new[i].get(k)==base[i].get(k) for k in ("statement","assumptions"))
canonical=["blueprint/milestones.json","blueprint/frozen.json","blueprint/frozen_layout.json","blueprint/layout_areas.json","blueprint/template.html"]
assert all((ROOT/f).read_bytes()==blob(f) for f in canonical)
relation_pairs=sorted((i,j) for i in survivors for j in a0[i] & survivors)
result={"reviewer":"/root/trine_artifact_review","verdict":"PASS_EXACT_GRAPH_AND_CONTRACT_PRESERVATION","baseline":BASE,"baseline_nodes":len(base),"candidate_nodes":len(new),"baseline_counts":dict(collections.Counter(n["status"] for n in base.values())),"candidate_counts":counts,"baseline_edges":len(e0),"candidate_edges":len(e1),"retired":sorted(retired),"new_open":sorted(expected_new),"changed_survivors":sorted(p["changedRecords"]),"surviving_actions_checked":len(survivors),"old_surviving_ancestor_pairs_checked":len(relation_pairs),"old_surviving_ancestor_pairs_sha256":sha(json.dumps(relation_pairs,separators=(',',':')).encode()),"surviving_ancestor_losses":losses,"exact_target_closure":True,"cycles":[],"dangling_inputs":missing,"orphaned_actions":[],"status_promotions":[],"immutable_originals_exact":True,"unchanged_original_producer_records":len(p["unchangedProducerRecords"]),"original_consumer_statements_and_assumptions_exact":consumer_ids,"candidate_record_hashes_verified":len(new),"record_hash_encodings":working_encodings,"new_edges_checked":len(geometry),"same_panel_direction_violations":violations,"frozen_surviving_positions_unchanged":True,"canonical_bytes_unchanged":{f:sha((ROOT/f).read_bytes()) for f in canonical},"input_hashes":{f:sha((WRITER/f).read_bytes()) for f in ['proposal.json','ledger.json','source-provenance.json','report.md','summary.json']},"operations":"Independent source/JSON/Git-blob reads only; write this audit report only. No author script executed, no models/subagents/network/Lean/build/cache/jobs or canonical changes."}
(HERE/"graph-review.json").write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({k:result[k] for k in ["verdict","candidate_nodes","candidate_counts","candidate_edges","old_surviving_ancestor_pairs_checked","new_edges_checked","input_hashes"]},indent=2))
