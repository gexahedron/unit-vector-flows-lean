# External round 3: matching native-count diagnostics

This record uses diagnostics from [run 48567373167, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48567373167), job 149227466300, round 3. The immutable initial helper/controller is `d3f10a9b12f9b9e7b6347babf1a33c2dfcab2519`; the round data commit is `6d339db7e63b07a9e833c1d133f98a4ba8ef4b86`; its proof source is `6a8d202edc79aafcee1747f189e2fcb58385b55f`.

## Source match and actual result

The failing `NativeCount` file is exactly Git blob `36d0f0234a73dd8b328a90ee0369ef7e543295d0` in the external source and our immutable reference `ca7a7e930b42391daf79fd7d9987f4921ec5a34c`. Its externally fetched committed text was byte-compared with our committed file. In total, 43 module maps match, and the common configuration/compiler/contribution pins agree. Only `ExactConjugacy` and `RetainedComparison` differ; `transport.json` records both pairs of blobs.

The first eleven external implementation roots passed incremental checks, and `NativeCount` failed. Its first errors are unknown endpoint names in the local notation at line 103, followed by endpoint-notation cascades. It also reports an integrability map-expression mismatch at line 138 and missing topology instances on reference-plane Sobolev spaces at line 249 and later. The complete compiler log, including all error contexts and warnings, is included. This failed elaboration is not an accepted declaration or proof.

The full fresh contribution check and exhaustive Audit did not run. The changing-source batch controller and its differing imported proofs have not received independent acceptance in this record. These diagnostics may guide a narrow repair of the identical file; our own immutable source still requires the approved exact-source compiler, full fresh Audit and independent mathematical review.

## Receipt

Artifact `16415464962` is 256,638 bytes, SHA256 `359dfb8c5b35c4f26192dbe2cecfc4e73bd3ed8509d32604db3b78bddb38cb11`. ZIP digest, size, paths and CRCs were checked. The guard source maps equal the round control, the control/guard hashes agree with the round binding/result records, and the complete failing log hash matches the guard. The original records are preserved here with a compact transport/summary. No external run, source, controller or claim was modified.
