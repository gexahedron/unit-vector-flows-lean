# Accepted weighted component-cut transport

Three public theorems in `GaugeTransport.lean` passed fresh scoped Lean compilation, exhaustive actual-origin auditing and independent mathematical and receipt review.

The result transports both finite partitions and both commutator defects through the actual weighted source and target gauges. It retains the distinct constants: the forward defect receives `exp(abs(delta))`, while the reverse defect receives `exp(abs(delta)) * (1 + abs(delta))`. The native specialization uses the smooth-weight corrected symbol and the original longitudinal normalization.

The full action `continuation-maps--breaking-sliced-inverse` remains **Open**. These theorems supply a weighted transport step for the later component assembly.

## Evidence

- [Original successful two-root build](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48695779046)
- [Exact compiled proof source](https://github.com/gexahedron/unit-vector-flows-lean/commit/acad2a07bb4dad93dae016b4dbb157cc2233238b)
- [Full independent contract and receipt review](reviews/full-contract-and-receipt-review.md)
- [Machine-readable acceptance and source identities](ACCEPTANCE.json)

The fresh audit checks all **16** actual-origin declarations and their stored bodies. They comprise three public theorems, two private equation lemmas and eleven private syntax definitions. Recursive axioms are confined to `propext`, `Classical.choice` and `Quot.sound`. The full actual theorem types and origin table appear in the review.

Two independent read-only executions of the reviewed Python wrapper produce byte-identical results. They authenticate the original small archive, all 15 indexed records, 6,422 inherited mappings and 57 distinct import receipts. The original binary output hashes remain hosted receipts; no independent compiler replay is claimed.

The native import-closure check traverses 496 project modules: two new roots and 494 dependencies with identical Git blobs at main `567539c1d72b10e93004a23382ee1da85a505e61`. All six compiler-driver and package controls also match. The advance to integration base `5d86548bc4655dc2a5f893281a8fafed1fd0b3c9` consists of 203 peer additions and changes no existing file, preserving this closure.

The five files under `original/run/` preserve their exact original bytes. Historical pending-review fields remain untouched; the independent review and ACCEPTANCE.json record the completed decision. The public receipt wrapper needs the original authenticated packet and a Git checkout containing its pinned source objects. Its audit parser is in `../source-promotion/verify_gauge_transport_audit_records.py`; supply that exact path with `--audit-parser`.
