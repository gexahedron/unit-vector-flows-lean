# External round 4: block-scoped native-count diagnostics

This diagnostic record comes from [run 48567373167, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48567373167), job 149227466300, round 4. The immutable initial helper/controller is `d3f10a9b12f9b9e7b6347babf1a33c2dfcab2519`; the round data commit is `b156f9200fe1cc25c27695d714de067a06bcdd13`; the proof source is `c5ba40bce6b3f93b05260a40cb236c13dc41cff9`. The original round binding/control/result and complete NativeCount compiler log are preserved here.

## Source distinction

The external `NativeCount` is blob `f4a6507ef4dfb51bab901f37a9f4d8b5ee312eeb`; our immutable reference `ca7a7e930b42391daf79fd7d9987f4921ec5a34c` still has blob `36d0f0234a73dd8b328a90ee0369ef7e543295d0`. These whole files do **not** match. `ExactConjugacy` and `RetainedComparison` also differ. All three source differences, including Git blobs and SHA256 values, are recorded in `transport.json`; 42 other module maps match.

Only corresponding unchanged endpoint/profile proof blocks, compared separately by the repair author, may use these concrete compiler contexts to motivate narrow fixes. This record does not assert a whole-file source match, validate the external NativeCount repair, or transfer compiler results to our source. The repaired own source must receive its own exact immutable-source checks.

## Actual result

The external first eleven implementation roots passed incremental checks, while its changed NativeCount failed. The complete log includes missing `Fact (1 ≤ 4)` instances, a chord-equality/subtype-equality mismatch, tangent transversality expressions blocked by opaque definitions, missing reference Sobolev topology instances, and selector proof-variable errors. Some later errors may be elaboration cascades; their full contexts are retained rather than treated as independent mathematical failures.

The full fresh contribution check and exhaustive Audit did not run. No acceptance of the changing-source batch controller, its differing proof files, or the mathematical action is asserted here.

## Receipt

Artifact `16416664620` is 258,050 bytes, SHA256 `7ba80584714e4d4713b359cf1381c00911493ac51477f9ee3949513ef2d3be1c`. ZIP size, digest, member paths and CRCs were checked at receipt. The guard source maps equal the included round control; control/guard hashes agree with the binding/result; and the full NativeCount log hash matches the guard. No external source, run, controller or claim was modified.
