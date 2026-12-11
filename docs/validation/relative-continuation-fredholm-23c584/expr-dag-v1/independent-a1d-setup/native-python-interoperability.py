from pathlib import Path
import hashlib, importlib.util, json
root = Path("/workspace/scratch/23c584070777/receiver-tests")
receiver = root / "tools/lean/relative_parameter_fredholm_evidence_23c584.py"
assert hashlib.sha256(receiver.read_bytes()).hexdigest() == "4b8bbc488d8a89b45912168b2835909743c11eedb2ff68c5370594cb10cc3427"
spec = importlib.util.spec_from_file_location("dag_receiver_interop", receiver)
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)
raw = Path("/workspace/scratch/23c584070777/core-smoke/smoke-local3.log").read_bytes()
assert len(raw) == 531794 and hashlib.sha256(raw).hexdigest() == "2d14ae904dbb3ff71181a26a6d118d0e3dcffff94f20a779b60dd97e3f38e73f"
fixture_raw = (root / "docs/validation/relative-continuation-fredholm-23c584/expr-dag-v1/independent-js/fixtures.json").read_bytes()
assert hashlib.sha256(fixture_raw).hexdigest() == "4985f06f2947e3a4cdbc35c84783ad8d7068339135f2222eca272f92470aeaad"
expected = {x["label"]: x for x in json.loads(fixture_raw)["fixtures"]}
cases, wires, summaries = [], [], []
for line in raw.decode("utf-8").splitlines():
    for tag, rows in [("EXPR_DAG_CORE_CASE ", cases), ("EXPR_DAG_CORE_WIRE ", wires),
                      ("EXPR_DAG_CORE_SUMMARY ", summaries)]:
        if line.startswith(tag):
            rows.append(R.decode_json(line[len(tag):]))
assert len(cases) == 27 and len(wires) == 86 and len(summaries) == 1
assert len({x["label"] for x in cases}) == 27 and {x["label"] for x in wires} == set(expected)
report, rejected = [], []
for kind, rows in [("native", cases), ("wire", wires)]:
    for row in rows:
        if kind == "wire":
            assert type(row["accepted"]) is bool and row["accepted"] == expected[row["label"]]["accept"]
            if not row["accepted"]:
                assert set(row) == {"accepted", "label", "message"} and isinstance(row["message"], str) and row["message"]
                try:
                    R.decode_expr_dag(expected[row["label"]]["text"], 64 * 1024**2)
                except R.VerificationError:
                    rejected.append(row)
                    continue
                raise AssertionError("Python accepted native-rejected fixture")
        assert set(row) == ({"label", "dag"} if kind == "native" else {"label", "dag", "accepted"})
        graph, details = R.decode_expr_dag(row["dag"], 64 * 1024**2)
        if kind == "wire":
            prior, _ = R.decode_expr_dag(expected[row["label"]]["text"], 64 * 1024**2)
            assert graph == prior, "Native roundtrip changed full graph: " + row["label"]
        report.append({"kind": kind, "label": row["label"], "bytes": len(row["dag"].encode()),
                       "wire_sha256": hashlib.sha256(row["dag"].encode()).hexdigest(), **details})
assert len(report) == 81 and len(rejected) == 32
result = {
    "schema": "expr-dag-native-python-interoperability-v1",
    "receiver_commit": "feaef4cc6f3da5f1323bdc7b725c266cbe9db8b4",
    "receiver_sha256": hashlib.sha256(receiver.read_bytes()).hexdigest(),
    "codec_commit": "6c20996708265c473e87f681769547e7438fa613",
    "raw_audit_sha256": "e447b407f4294528e8f89436c1302202a52c9071193a900c866ee0403916bf53",
    "native_log": {"path": "/workspace/scratch/23c584070777/core-smoke/smoke-local3.log",
                   "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()},
    "fixture_sha256": hashlib.sha256(fixture_raw).hexdigest(), "native_summary": summaries[0],
    "complete_returned_graphs_validated": len(report),
    "accepted_fixture_graphs_equal_original_full_data": 54, "rejected_fixture_concordance": 32,
    "graphs": report, "rejected": rejected, "status": "passed", "proof_acceptance": False,
    "scope": "Native core serializer output / exact Python decoder interoperability only; no project-root or action acceptance.",
    "harness_note": "An initial harness assertion expected a dag field on rejected records; actual rejected records carry message. Only that harness schema was corrected. No codec or receiver change was needed."
}
(root / "native-python-interoperability.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"status": result["status"], "native_cases": 27, "wire_accepted": 54, "wire_rejected": 32,
                  "returned_graphs": 81, "bytes": sum(r["bytes"] for r in report),
                  "report_sha256": hashlib.sha256((root / "native-python-interoperability.json").read_bytes()).hexdigest()}))

