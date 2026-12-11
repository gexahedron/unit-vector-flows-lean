#!/usr/bin/env python3
"""Actual-input selection checks only; no renderer, Lean, source-body fetch or candidate writes."""
from pathlib import Path
import copy
import gzip
import hashlib
import inspect
import json
import types

ROOT = Path("/home/agent/ea06-gap-review-809-union")
ACTUAL = Path("/home/agent/jain-rawdisc-ea06/candidate-failure-48645453870-attempt-1/extracted")
NEW = ROOT / "materializer-repaired.py"
EXPECTED_NEW = "9a7ee110189fe30d8ecb3fde75dd0e1a3d26e08dec799d6cfc163a550881f4e7"
EXPECTED_OLD = "173c461c8d34c1117541444323101063c6447764cf710ddbb397f9e75c3ec320"
MAIN = "80916e15e17f9cc73a478479c25a09e7954d1329"
PROOF = "cf54ead3f85dcc25709e95a5079e4182fee5bf8a"
REPORT_PATH = "docs/validation/disc-raw-full-convergence-ea06/full-packet-verification-report.json.gz"
def sha(b):
    return hashlib.sha256(b).hexdigest()

new = NEW.read_bytes()
old = (ACTUAL / "controller/helper.py").read_bytes()
assert sha(new) == EXPECTED_NEW and sha(old) == EXPECTED_OLD
request = json.loads((ACTUAL / "sealed-request.json").read_bytes())
materialized_raw = (ACTUAL / "materialized-files.json").read_bytes()
materialized = json.loads(materialized_raw)
actual_rows = {r["path"]: r for r in materialized["files"]}
evidence = {r["path"]: (ACTUAL / "accepted-evidence" / r["path"]).read_bytes()
            for r in request["evidence_files"]}
report_raw = gzip.decompress(evidence[REPORT_PATH])
assert sha(report_raw) == "0d71333e7995fd0118b74430cb5151f179fa6119eaede3955805e8fca959760b"
report = json.loads(report_raw)
pins = report["pinned_git_sources"]
baseline = json.loads((ACTUAL / "inputs/baseline-inputs.json").read_bytes())
main_tree = json.loads((ROOT / "main809-tree.json").read_bytes())
proof_tree = json.loads((ROOT / "proofcf54-tree.json").read_bytes())
actual_sources = {p:r for p,r in actual_rows.items() if p not in evidence}
missing = sorted(set(pins) - set(actual_sources))
missing_sha = sha(("\n".join(missing) + "\n").encode())
assert len(pins) == 2953 and len(actual_sources) == 5449 and len(missing) == 1634
assert missing_sha == "481c742d1f1778b7500550a4e24d595a5c60ea622969681952a866b1dbb43a85"
assert all(p.startswith("JainFirst/") and p.endswith(".lean") for p in missing)
for p in missing:
    assert main_tree[p] == proof_tree[p]
    assert main_tree[p]["git_blob"] == pins[p]["git_blob"]
schema_counts = {}
for pin in pins.values():
    k = ",".join(sorted(pin))
    schema_counts[k] = schema_counts.get(k, 0) + 1
assert schema_counts == {"git_blob,sha256":8,"git_blob,literal_imports,sha256":2945}

class Selected(Exception):
    def __init__(self, rows, ids):
        self.rows = rows
        self.ids = ids

def select(source, mutation=None, bad_report=False, reduced_report_cap=False):
    ns = {"__name__":"ea06_selection_fixture", "__file__":str(NEW)}
    exec(compile(source.decode(), str(NEW), "exec"), ns)
    mt, pt = copy.deepcopy(main_tree), copy.deepcopy(proof_tree)
    if mutation:
        mutation(mt, pt)
    producer = {p:{"type":"blob","mode":actual_rows[p]["mode"],
                   "git_blob":actual_rows[p]["git_blob"]} for p in ns["CONTROLLERS"]}
    def fake_tree(store, revision):
        if revision == MAIN:
            return mt
        if revision == PROOF:
            return pt
        assert revision == request["producer"]["controller_commit"]
        return producer
    def fake_git(store, *args, data=None, network=False):
        if args and args[0] == "rev-parse":
            assert args[1] == MAIN + "^{tree}"
            return (ns["BASELINE_TREE"] + "\n").encode()
        if "fetch" in args and "--stdin" in args:
            frame = inspect.currentframe().f_back
            rows = copy.deepcopy(frame.f_locals["selected"])
            ids = data.decode().splitlines()
            assert ids == sorted({r["git_blob"] for r in rows.values()})
            raise Selected(rows, ids)
        assert args[0] in ("remote","config","fetch"), args
        return b""
    def init(*args, **kwargs):
        assert args[0][:3] == ["git","init","--bare"]
        return types.SimpleNamespace(returncode=0)
    ns["tree"] = fake_tree
    ns["git"] = fake_git
    ns["subprocess"] = types.SimpleNamespace(run=init, PIPE=-1)
    if reduced_report_cap:
        ns["MAX_BLOB"] = 10_000_000
    ev = dict(evidence)
    if bad_report:
        ev[REPORT_PATH] = bytes([ev[REPORT_PATH][0] ^ 1]) + ev[REPORT_PATH][1:]
    try:
        ns["materialize"](ACTUAL, request, ev)
    except Selected as chosen:
        return chosen
    raise AssertionError("Selection unexpectedly returned")

checks = []
old_selection = select(old)
assert set(old_selection.rows) == set(actual_sources)
assert all({k:r[k] for k in ("path","mode","git_blob")} ==
           {k:actual_sources[p][k] for k in ("path","mode","git_blob")}
           for p,r in old_selection.rows.items())
checks.append({"name":"actual_failed_source_reproduces_only5449_sources","passed":True})
selected = select(new)
assert set(selected.rows) == set(actual_sources) | set(pins)
assert len(selected.rows) == 7083 and len(selected.rows) + len(evidence) == 7089
assert sorted(set(selected.rows)-set(actual_sources)) == missing
assert all(selected.rows[r["path"]] == r for r in baseline["rows"])
for p,r in selected.rows.items():
    expected = actual_sources.get(p)
    if expected:
        assert all(r[k] == expected[k] for k in ("path","mode","git_blob"))
    else:
        assert r == {"path":p,"mode":main_tree[p]["mode"],"git_blob":pins[p]["git_blob"]}
checks.append({"name":"complete_actual_union_passes5430baseline2953pins7083sources7089total","passed":True})

first = missing[0]
def missing_path(mt,pt):
    del mt[first]
def wrong_mode(mt,pt):
    mt[first]["mode"] = "100755" if mt[first]["mode"] == "100644" else "100644"
def wrong_oid(mt,pt):
    mt[first]["git_blob"] = "0"*40
for name, mutation in (("missing_current_path",missing_path),
                       ("current_proof_mode_mismatch",wrong_mode),
                       ("current_proof_oid_mismatch",wrong_oid)):
    try:
        select(new, mutation=mutation)
    except RuntimeError as e:
        assert "Missing proof input changed on current main" in str(e), str(e)
        checks.append({"name":name,"passed":True,"rejected":str(e)})
    else:
        raise AssertionError(name+" did not reject")
for name, kwargs, wanted in (
    ("changed_admitted_report_bytes",{"bad_report":True},"Admitted report bytes differ"),
    ("bounded_report_decompression",{"reduced_report_cap":True},"Admitted report exceeds bound"),
):
    try:
        select(new, **kwargs)
    except RuntimeError as e:
        assert wanted in str(e), str(e)
        checks.append({"name":name,"passed":True,"rejected":str(e)})
    else:
        raise AssertionError(name+" did not reject")
receipt = {
    "schema":"ea06-candidate-actual-input-materialization-selection-checks/v1",
    "result":"all-seven-selection-checks-passed",
    "source_sha256":EXPECTED_NEW,
    "actual_failed_source_sha256":EXPECTED_OLD,
    "harness_sha256":sha(Path(__file__).read_bytes()),
    "input_authority":{
        "candidate_run":48645453870,
        "candidate_controller":"a2cef951b3e599f12f465f28549a3fe482107c72",
        "materialized_files_sha256":sha(materialized_raw),
        "baseline_inputs_sha256":sha((ACTUAL/"inputs/baseline-inputs.json").read_bytes()),
        "admission_sha256":sha((ACTUAL/"inputs/admission.json").read_bytes()),
        "request_sha256":sha((ACTUAL/"sealed-request.json").read_bytes()),
        "accepted_report_sha256":sha(report_raw),
        "main_commit":MAIN,"proof_commit":PROOF,
        "main_metadata_json_sha256":sha((ROOT/"main809-tree.json").read_bytes()),
        "proof_metadata_json_sha256":sha((ROOT/"proofcf54-tree.json").read_bytes()),
        "metadata_method":"Explicit immutable commit metadata-only Git fetch; complete ls-tree with lazy fetch disabled. Producer rows come from the authenticated actual materialization receipt.",
    },
    "measurements":{"baseline_rows":5430,"original_source_rows":5449,
                    "missing_lean_rows":1634,"complete_source_rows":7083,
                    "evidence_rows":6,"total_rows":7089,
                    "missing_newline_list_sha256":missing_sha,
                    "actual_pin_schema_counts":schema_counts},
    "checks":checks,
    "scope":"Executed the actual materialize selection code on all actual input sets. Replaced metadata/network plumbing with exact immutable metadata and stopped immediately before the body-fetch call. This is not a full materialization, body-hash pass, renderer, Lean invocation, candidate acceptance or ref mutation.",
    "source_body_fetches":0,"candidate_file_writes":0,"renderer_runs":0,
}
out=ROOT/"actual-selection-checks.json"
out.write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps({"receipt":str(out),"sha256":sha(out.read_bytes()),
                  "bytes":out.stat().st_size,"checks":len(checks),
                  "source_sha256":EXPECTED_NEW},indent=2))
