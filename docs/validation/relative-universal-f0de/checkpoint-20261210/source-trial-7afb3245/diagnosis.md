# Staged implication after the authenticated 5cd failure

This is a source trial only. No local Lean execution, active-source change, controller/manifest/Audit change or branch movement was performed.

## Original failure binding

- Proof commit: 5cd73f5326817b89e84338192a478bccaa5c6f7b.
- Run/job: 48562845119 / 149209541440.
- Artifact: 16416093207; original ZIP 29,877,142 bytes, provider/physical SHA256 d9e60469dde7d76aa029caa9547c55cd3a9bc274f985b397977c7d1b72d5f7b7.
- Exact consumer: Git blob d6fe1c09df8dbb83c7d60d193769756b1d92f564, SHA256 440d9afcb8ebb6e1886dc182f7fc99bc50a0f9867a77954f4dd45b1cf38c81c3.
- Raw consumer log: 37,130 bytes, SHA256 544420c02178d652252a91e35414384d44afbb166ffd38e18db8d885d9895744.
- Sole error: line203 column69, deterministic timeout at isDefEq at the existing 6,000,000-heartbeat limit, on the final hGeo argument.
- Strict receipt: exit1, stable inputs, 775.019101858139 seconds. 43 other modules passed; Audit was blocked.

The local raw log was rehashed, and the archived expected-source copy was compared byte-for-byte with the immutable base used for this candidate.

## Diagnostic conclusion and its limits

The second diagnostics block records 6,665,333 Prod.snd reductions, 4,685,551 DFunLike.coe reductions and 3,936,868 BoundedContinuousFunction.toContinuousMap reductions. Packet reference projections (720,603) and MovingReferenceReadout.background projections (583,708) are identical to the prior1d counters. The explicit δ/planes/Z assignments have therefore not resolved the failing conversion.

The first diagnostic block includes unresolved type-class candidates, including a metavariable NormedAddCommGroup target beneath a private-notation printer fallback. These are not separate missing-instance errors. They do not identify a new public instance to add or justify changing maxSynthPendingDepth or any other limit. The source establishes that background is a plain record field, so the counters alone do not show that a background producer is being recomputed.

## Exact candidate

The sole edit is:

```diff
-    P.reference.background_mem P.principal_native P.zeroth_native hT hGeo
-  exact hOnto
+    P.reference.background_mem P.principal_native P.zeroth_native hT
+  exact hOnto hGeo
```

All existing explicit δ/planes/Z assignments, earlier positional arguments, selected dsimp, section definition, public hypotheses, instances, theorem-local diagnostics and resource limits are literal. File size and all declaration line positions are unchanged. One inverse replacement recovers the complete failed source.

The pinned compiler's application finalizer synthesizes the application's instance metavariables when the application ends; tactic term elaboration finalizes synthetic metavariables before the next tactic. This provides a principled boundary to test: establish the fully specialized implication first, then check its hGeo antecedent using the local implication. It does not establish that a particular unresolved metavariable caused the timeout or that this change will succeed.

The exact primary-source investigation is retained as Git blobs 5368ec5e2c9a37375ef454cb5c45aa7e2edc034d and 39c6c7b9a6eaaf535ace1a0c5f076cdc262a398b, pinned to Lean4.36 commit611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Independent exact-source review and a fresh complete strict run remain necessary. Seven-origin acceptance is still unavailable.
