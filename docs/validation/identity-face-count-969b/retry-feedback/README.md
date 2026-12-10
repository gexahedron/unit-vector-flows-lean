# Retry compiler feedback: proof source 78d6c0da

[Run 48546364632, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48546364632) completed with **failure** on source `78d6c0da9a4f4a11bbcf5ff76661c645565c99e7`, using helper `43dddb0157f139a0fe6289edbdf6a63b94365eea`. The pinned compiler and authenticated V2 dependency checkpoint restored successfully. This directory preserves diagnostic evidence; it does not certify the full contribution.

All 32 bounded dependency roots passed. Three owned roots passed incremental checks: `PrescribedNormalizer`, `Stationary`, and `Weights`. `FrameGauge`, `Index`, `SameCompactTube`, and `NativeWeight` failed. `Count`, `ExactConjugacy`, `Selected`, `RetainedComparison`, and `NativeCount` were blocked by their failed imports. **The full fresh twelve-root check and exhaustive Audit did not run.**

The observed errors were typeclass/norm inference in `FrameGauge`, local notation hygiene in `Index` and `NativeWeight`, and an ambiguous `closedStrip` in `SameCompactTube`. The `NativeWeight` axiom-guard mismatches contained `sorryAx` after its elaboration errors, and the checker rejected them. The original guards remain enforced. The attached logs retain the complete compiler messages.

The evidence artifact is `16408011566`, 9,868,180 bytes, SHA256 `fa4099c246c6777f8b776506e4bdf48f3fdb7ce9f37cba8399af70298a56ef86`. Reception checked its exact bytes, all 78 ZIP entries, the frozen control, all 45 source hash/blob maps, compiler identity, every plan/build log and boundary probe. The final status artifact repeats the identical guard; checkpoint packing succeeded. The native checkpoint is progress only and was not downloaded locally. Exact artifact IDs, hashes, sizes and pack status are recorded in `transport.json`.

`guard.json` is the unmodified hosted guard. `summary.json` records every owned result and hashes every retained diagnostic file. The seven build logs include all four failed roots and the three incremental passes. A subsequent repaired source must receive a new exact control binding and pass all twelve owned roots plus Audit freshly before acceptance.
