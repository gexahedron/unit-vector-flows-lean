# HALF16 selected original compiler diagnostics

These are selected exact diagnostic contexts from original job 149793061924 (run 48728882267/1), with only its timestamp prefix removed. They are not the complete original job or incremental log. Original full job: 185,852 bytes, SHA256 ed26228ce9404b4c230243de0d6560e5fedb13c6e6c241cd5da062fde28a325e. Indexed incremental log: 12,508 bytes, SHA256 2e58483c6ac584ea3b749d45d230c1f2bb4e6fa65b4d9c2b627f05885aacc56d. Long local proof contexts and runner command/environment traces are omitted. Source is ed4b3575930123f8590c4573aebdd4719777b522.

## Original job lines 896–898

```text
✔ [22957/22967] Built JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet (28s)
✔ [22959/22967] Built JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance (35s)
✖ [22961/22967] Building JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound (25s)
```

## Original job lines 900–901

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:98:5: failed to synthesize instance of type class
  HSub (TangentSpace 𝓘(ℝ, D → Vec3) (ι y)) (D → Vec3) ?m.541
```

## Original job lines 904–905

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:97:9: failed to synthesize instance of type class
  HAdd (TangentSpace 𝓘(ℝ, D → Vec3) (ι y)) (D → Vec3) ?m.573
```

## Original job lines 908–912

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:95:13: This simp argument is unused:
  add_zero

Hint: Omit it from the simp argument list.
  [apply] simp only [SpatialStripTube.ambientShift, SpatialStripTube.pairZerothResidualInFrame, dite_eq_left h0]
```

## Original job lines 915–927

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:138:10: Invalid projection: Projection operates on types of the form `C ...` where C is a constant. The expression
  hq
has type `Ω.1 q` which does not have the necessary form.
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:165:6: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  fderiv ℝ (ordinaryCommonMetricReader G φ axes u ∘ Prod.mk (χ z)) x
in the target expression
  ‖(fderiv ℝ
          (fun v =>
            ordinaryCommonMetricReader G φ axes u
              (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame z, v))
          x)
        v‖ ≤
    max 0 BD * ‖v‖
```

## Original job lines 985–986

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:267:12: Unknown identifier `W.tube.ambientShift`
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:266:52: unsolved goals
```

## Original job lines 1008–1024

```text
hz : z ∈ openStrip
hzS : z.1 ∈ S
hξ : ContDiffAt ℝ ∞ ξ z
hx : ξ z ∈ ball 0 C.tube.radius
hGerm : (fun q => C.tube.tube (q + (shift, 0), ξ q)) =ᶠ[𝓝 z] stripMap centre
⊢ tubeAmbientResidualH (roundSpatialAmbientStructure D P.complexStructure)
      (fun q => (spatialAmbientHeightField D axes) q.2) (C.tube.ambientShift ι shift) z (pointJet ξ z) =
    have this := (mfderiv% ⇑incl (stripMap centre z)) (continuationNativeResidual K centre z);
    this
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:353:8: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  fderiv ?m.1102 (fun v => cobordismFixedBoundary_smoothLeftInverse (vertical (C.tube.ambientShift ι shift) z v)) (ξ z)
in the target expression
  (fderiv ℝ (fun x => cobordismFixedBoundary_smoothLeftInverse (vertical (C.tube.ambientShift ι shift) z x))
          (pointJet ξ z).1).flip
      (tubeAmbientResidualH (roundSpatialAmbientStructure D P.complexStructure)
        (fun q => (spatialAmbientHeightField D axes) q.2) (C.tube.ambientShift ι shift) z (pointJet ξ z)) =
    D₁.flip rphys
```

## Original job lines 1114–1116

```text
Some required targets logged failures:
- JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound
error: build failed
```

The two successful incremental owners do not constitute the required twelve-root fresh acceptance. No readable acceptance checker was invoked on this failed source.
