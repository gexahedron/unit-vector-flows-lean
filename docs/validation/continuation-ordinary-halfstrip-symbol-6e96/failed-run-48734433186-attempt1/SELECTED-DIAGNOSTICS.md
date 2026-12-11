# HALF17 selected original compiler diagnostics

This is a deliberately partial exact selection from original run `48734433186/1`, job `149811282467`, proof `02635286710703b868a299cedbdf3ccde80f768f` and controller `28681f515d0e1aa384d62eaf7cbfd7ac47b2d7f5`. It excludes runner traces, complete local proof contexts and other full original records. Line positions below are one-based original full-job lines after removing only the timestamp prefix.

Original full job: 202,516 bytes / SHA256 `d57a57142dc86ae580f8c302a1d340b9a666f4b75b9a4174320804ab1531e9ea`. Original indexed incremental record: 22,270 bytes / SHA256 `d62b884728d2a9eccf44f646ce2d7dc02337044633459e7d146ee5d8481669b0`, uniquely recovered from full-job lines 883–1315. Complete originals stay internal.

## Original full-job lines 885–885

```text
✖ [22961/22967] Building JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound (44s)
```

## Original full-job lines 887–910

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:86:4: Type mismatch: After simplification, term
  spatialAmbientHeightField_eq D axes y
 has type
  @Eq (D → Vec3) ((spatialAmbientHeightField D axes) (ι y))
    ((mfderiv% ι y) (σ.hamiltonianVectorField (sphereProductHeight axes) y))
but is expected to have type
  @Eq (D → Vec3) ((spatialAmbientHeightField D axes) (ι y))
    ((mfderiv% ι y) (σ.hamiltonianVectorField (sphereProductHeight axes) y))
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:98:2: 'change' tactic failed, pattern
  L a +
      (roundSpatialAmbientStructure D P.complexStructure (z.2, ι y)) (L b - (spatialAmbientHeightField D axes) (ι y)) =
    L (B.symm (B (a + J (b - H₀))))
is not definitionally equal to target
  (mfderiv% ι (S.tube (z + (0, 0), 0))) (((mfderiv% fun q => S.tube (q, 0)) (z + (0, 0))) (1, 0)) +
      (roundSpatialAmbientStructure D P.complexStructure (z.2, ι (S.tube (z + (0, 0), 0))))
        ((mfderiv% ι (S.tube (z + (0, 0), 0))) (((mfderiv% fun q => S.tube (q, 0)) (z + (0, 0))) (0, 1)) -
          (spatialAmbientHeightField D axes) (ι (S.tube (z + (0, 0), 0)))) =
    (mfderiv% ι (S.tube (z + (0, 0), 0)))
      ((S.tube_frame (z + (0, 0)) 0 h0).symm
        ((S.tube_frame z 0 h0)
          (((mfderiv% fun w => S.tube (w, 0)) z) (1, 0) +
            (P.complexStructure.tangentEndomorphism (z.2, S.tube (z, 0)))
              (((mfderiv% fun w => S.tube (w, 0)) z) (0, 1) -
                σ.hamiltonianVectorField (fun y => P.hamiltonian (z.2, y)) (S.tube (z, 0))))))
```

## Original full-job lines 911–915

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:174:13: don't know how to synthesize implicit argument `c`
  @LE.le.trans ℝ Real.instPreorder ‖(fderiv ℝ (ordinaryCommonMetricReader G φ axes u) (χ z, x)) (0, v)‖
    (‖fderiv ℝ (ordinaryCommonMetricReader G φ axes u) (χ z, x)‖ * ‖(0, v)‖) (max ?m.1048 BD * ‖(0, v)‖)
    (ContinuousLinearMap.le_opNorm (fderiv ℝ (ordinaryCommonMetricReader G φ axes u) (χ z, x)) (0, v))
    (mul_le_mul_of_nonneg_right (LE.le.trans (hBD (χ z, x) hpK) (le_max_right ?m.1048 BD)) (norm_nonneg (0, v)))
```

## Original full-job lines 965–965

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:175:5: don't know how to synthesize implicit argument `c`
```

## Original full-job lines 1018–1018

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:175:33: don't know how to synthesize implicit argument `c`
```

## Original full-job lines 1070–1070

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:175:65: don't know how to synthesize placeholder for argument `a`
```

## Original full-job lines 1120–1121

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:174:7: failed to infer `have` declaration type
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:123:92: unsolved goals
```

## Original full-job lines 1172–1187

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:284:79: Application type mismatch: The argument
  hq
has type
  q ∈ closedStrip
but is expected to have type
  q ∈ Floer.closedStrip
in the application
  SpatialStripTube.stripMap_eq_tube W.tube (SpatialStripTube.zero_mem_region W.tube) hq
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:287:74: Application type mismatch: The argument
  hq
has type
  q.2 ∈ Icc 0 1
but is expected to have type
  q ∈ closedStrip
in the application
  hCentre q hq
```

## Original full-job lines 1238–1252

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:292:8: Application type mismatch: The argument
  differentiableAt_const
has type
  ∀ (c : ?m.848), DifferentiableAt ?m.842 (fun x => c) ?m.852
but is expected to have type
  DifferentiableAt ℝ (fun x => 0) z
in the application
  fderiv_tube_section_apply hτ₀ differentiableAt_const
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:300:22: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  (fun q => τ₁ (q, ξ q)) z
in the target expression
  (fderiv ℝ (fun q => τ₀ (q, 0)) z) (1, 0) +
      (Jt (z.2, τ₁ (z, ξ z))) ((fderiv ℝ (fun q => τ₀ (q, 0)) z) (0, 1) - X (z.2, τ₁ (z, ξ z))) =
    (fderiv ℝ (fun q => τ₀ (q, 0)) z) (1, 0) +
      (Jt (z.2, τ₀ (z, 0))) ((fderiv ℝ (fun q => τ₀ (q, 0)) z) (0, 1) - X (z.2, τ₀ (z, 0)))
```

## Original full-job lines 1305–1306

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:287:54: This simp argument is unused:
  add_zero
```

## Original full-job lines 1312–1315

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:363:4: No goals to be solved
Some required targets logged failures:
- JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound
error: build failed
```

The only reported failed target is `NativeContinuationPreglueOrdinaryReaderCorrectionBound`. These contexts are not a complete diagnostic record and do not establish a repair or fresh acceptance. The original twelve-root gate, warning checks, full actual audit and subsequent mathematical review remain mandatory. No acceptance checker was invoked on this failed run.
