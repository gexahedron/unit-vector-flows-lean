# Independent review: fifth geometry compiler repair

**Result: PASS for this exact, diagnostic-bound source repair. No successful compilation, fresh audit or mathematical acceptance is claimed.**

## Immutable sources

Reviewed research commit `1f1680f4909f403fa0ddf17df5137a688c2d3095`, tree `aed6f82e811050be893876b5eb5853a0ed141176`, direct parent `b0a260fc1bf8b24a3038a598d9991fb82786ac79`. The complete comparison has exactly four additions under `docs/research/continuation-readout-retention-6e96/geometry-fifth-compiler-repair-candidate/`; it activates no source or workflow.

| Owner suffix | Candidate SHA256 | Git blob | Bytes / LF lines |
| --- | --- | --- | ---: |
| NativeSelectedContinuationReadoutFrameChange | `6b1190a2fbcffe827f7bea0d12cc676e236afb5e5d57685af8e1e8193f07b302` | `d2ad5cebec2dae613552f5fa01612a4f0402fddf` | 11,006 / 214 |
| NativeSelectedContinuationReadoutCompletedEquiv | `700c8372076d8a1f82cb21993e97a3cd119f05ac9718ec493f6ab6d9a74e73cb` | `f5a1e3ea38bbf69a54885e576ae6d04cd1377a39` | 12,377 / 237 |

Both full immutable source readbacks were independently hashed.

## Actual diagnostic binding

The failed source is `b0a260fc1bf8b24a3038a598d9991fb82786ac79`, hosted run `48605351377`, attempt 1, orchestration `688a775f1d928230b654edbb75e8589b832a5956`. I independently read and rehashed the original 8,447-byte incremental log: SHA256 `98cf2de31c25fb215fec0bc6c545bd69871e776dbef0eb00726ffac15053f96e`.

It reports one unused-section-variable warning for `ChartReadoutGeometry.vertical_eq_tubeFrame`, specifically `[FiniteDimensional ℝ A]`. It also reports the CompletedEquiv mismatches at the smoothness conclusion, the resulting fibre-map smoothness field, the closed-strip inverse input and its open-strip almost-everywhere specialization. These explicitly distinguish the unqualified `closedStrip` from `Floer.closedStrip`.

The earlier Geometry and Compact owners built in this attempt. No fresh audit ran; incremental progress does not establish contribution acceptance.

## Exact changes and contracts

FrameChange inserts exactly one `omit [FiniteDimensional ℝ A] in` immediately before the affected theorem's doc comment. Removing that occurrence reconstructs every original `e28e5f4a` byte. The proof still differentiates the same readout on the original ball and uses the same actual tube frame. The removed instance is exactly the one the compiler reported unused. This strengthens the implicit class telescope; it is not described as textual theorem-type identity.

CompletedEquiv qualifies exactly two original domain spellings: the conclusion of `retainedReadoutFrameChange_memLp` and the hypothesis of `retainedReadoutFibreMap_leftInverse`. Reversing these two replacements reconstructs every original `aad157d5` byte. Both now explicitly use the same closed strip already required by the imported analytic bound, the actual fibre-map record and the frame inverse theorem.

The finite frame expression on both sides of the first mismatch is already the same exposed readout composition. The diagnostic's ancillary `fiberDerivative` opacity note does not justify a new import or body expansion. This repair changes neither. All proof bodies, original charts and states, original weight and radii, actual frame/plane assignments, imports and option budgets are otherwise unchanged. No other implementation owner, manifest, audit or controller is edited.

The source change is justified by the observed diagnostics and preserves the intended mathematics. Its successful elaboration and any downstream warnings or errors remain to be determined by the pinned compiler and fresh audit.
