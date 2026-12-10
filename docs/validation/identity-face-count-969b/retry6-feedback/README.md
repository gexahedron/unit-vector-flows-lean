# Retry 6: exact-source retained-comparison feedback

This diagnostic record comes from [run 48569903439, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48569903439), job 149234754026. The exact proof source is `e3587bdf66c6e903ea6a0eee55de32e0f2fbb2e0`, helper `bebb1bfd412a27e0ca61fce9e216e038d81a35a8`, and control SHA256 `da05b2a76845d3825c3b396eb6e4c38552604fe3565cf53600ff13000d316bcf`. This helper changes only the reviewed concurrency group to include the branch name; proof/controller/donor inputs are unchanged.

## Result

All 32 bounded dependency warmups passed. Ten owned implementation roots passed incremental checks: `Count`, `ExactConjugacy`, `FrameGauge`, `Index`, `NativeWeight`, `PrescribedNormalizer`, `SameCompactTube`, `Selected`, `Stationary`, and `Weights`. In particular, our exact `ExactConjugacy` blob `8cc86b5b7b3cc371c5493fb596ff6489617b1b4d` now passes the unchanged warning gate.

`RetainedComparison` failed with exactly three unknown-identifier errors: `«v».map` at line 218, and `«v».Nonstationary` at lines 246 and 255. This independently confirms the matching external round-2 diagnostic. Those projections were already repaired in the subsequently saved source `ca7a7e930b42391daf79fd7d9987f4921ec5a34c`; that repaired source requires its own check.

`NativeCount` was blocked at its import boundary. The full fresh contribution check and exhaustive Audit did not run. Incremental passes and cache packing provide no mathematical acceptance.

## Receipt

Diagnostic artifact `16417108785` is 9,877,548 bytes, SHA256 `488453506b212681bc4399603256c606d21b126c81d2357cf15c2f3198a6c1fa`. All 102 members passed ZIP path/CRC checks. The unmodified guard SHA256 is `5de7113945a4630faff60bda1e2b6adcc7b9b9fd560f005821d5fd7c2d7f14c5`. All 45 source SHA256/Git-blob maps, compiler pin, verification files, exact contribution scope, and 41 recorded plan/probe/build-log hashes were checked against the separately frozen control and received bytes.

The archive was received before checkpoint packing completed. The workflow later completed with failure at 14:47:59 UTC on 2026-12-10. Status artifact `16416988058` repeats the identical guard and confirms checkpoint pack exit 0. `transport.json` records its digest and the native checkpoint transport metadata; the native archive was not downloaded locally.

This directory preserves the original guard, all eleven attempted owned-root logs, and compact transport/summary records. Full plans, probes and state remain in the authenticated diagnostic artifact. The reviewed V2 dependency donor remains unchanged for subsequent exact-source checks.
