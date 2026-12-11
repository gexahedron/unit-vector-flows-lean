# Geometry repair1: selected original compiler diagnostics

Actual run48770954959/1, job149934648059, failed in `JainFirst/Pairwise/NativePrescribedTransportFrameGauge.lean` at proof6a981a07. The failed owner's complete public bytes match its original indexed copied source. All eight copied source hashes match the exact controller.

The original indexed incremental record is5,244 bytes / SHA256 `0153e7f7b463b11bfc95a9846bf4de20124d5348ebe967079d8da0ba9764568e`; it contains seven source errors and no source warnings. The complete original record remains internal. These four exact ranges include every source error and the original relevant goal/type context.

## Closed-strip visibility and exact straight-frame matrix goal

Original lines927–950; 1086 bytes / SHA256 `4316bdb3d32c9ea083f778c9a7db9350efa198f7063aa6c17f47eb014069b890`.

```text
error: JainFirst/Pairwise/NativePrescribedTransportFrameGauge.lean:35:35: Unknown constant `JainFirst.Native.Slice.Block.uniqueDiffOn_closedStrip`
error: JainFirst/Pairwise/NativePrescribedTransportFrameGauge.lean:89:29: unsolved goals
D : Type
inst✝² : Fintype D
form : SmoothTwoForm (sphereProductModel D) (D → ↑UnitSphere)
P : StripData form
L₀ L₁ : Set (D → ↑UnitSphere)
γ : C(ChordInterval, D → ↑UnitSphere)
V : Type
inst✝¹ : NormedAddCommGroup V
inst✝ : NormedSpace ℝ V
C : ChordFlowCoordinates P L₀ L₁ γ V
F : ChordRotationFlow C
m : C(ChordInterval × ChordInterval, D → ↑UnitSphere)
Tu : (d : D) → SphereStripTransport (stripSphereCoordinate (C.straightC m) d)
d : D
h :
  ContDiffOn ℝ ∞
    (fun x => (F.rot d ∘ Prod.snd) x * (Tu d).matrix (stripParameter x.1, chordParameter x.2) * (F.rot d ↑mid)ᵀ)
    Floer.closedStrip
z : ℝ × ℝ
hz : z ∈ Floer.closedStrip
⊢ F.rot d z.2 * (Tu d).matrix (stripParameter z.1, chordParameter z.2) * (F.rot d ↑mid)ᵀ =
    F.rot d z.2 * stripMap (Tu d).matrix z * (F.rot d ↑mid)ᵀ
```

## Repeated closed-strip references and first operator-norm mismatch

Original lines951–968; 882 bytes / SHA256 `7f5c53f67d1786c33a263e2827089eedc98896d71ad446530ad2c08d3a8a3fc6`.

```text
error: JainFirst/Pairwise/NativePrescribedTransportFrameGauge.lean:139:25: Unknown identifier `uniqueDiffOn_closedStrip`
error: JainFirst/Pairwise/NativePrescribedTransportFrameGauge.lean:164:25: Unknown identifier `uniqueDiffOn_closedStrip`
error: JainFirst/Pairwise/NativePrescribedTransportFrameGauge.lean:173:15: Application type mismatch: The argument
  norm_nonneg ?m.1025
has type
  0 ≤ @norm ?m.1023 SeminormedAddGroup.toNorm ?m.1025
but is expected to have type
  0 ≤
    @norm ((D → M₃) →L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] D → Vec3) ContinuousLinearMap.hasOpNorm
      (RotationField.readMap (m (mid, mid)))
in the application
  mul_nonneg (norm_nonneg ?m.1025)

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instAdd ↦ 112
  Real.instOne ↦ 12
  Real.instZero ↦ 176
  Real.instLE ↦ 4
```

## Second operator-norm mismatch, including the original exposure note

Original lines969–986; 679 bytes / SHA256 `5a701eb86e542a9f8b3df5deba777b2536dbc14e7c83656d6bf02afb6d373867`.

```text
error: JainFirst/Pairwise/NativePrescribedTransportFrameGauge.lean:214:30: Application type mismatch: The argument
  norm_nonneg ?m.659
has type
  0 ≤ @norm ?m.657 SeminormedAddGroup.toNorm ?m.659
but is expected to have type
  0 ≤
    @norm
      (CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3) →L[ℝ]
        (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] D → Vec3)
      ContinuousLinearMap.hasOpNorm L
in the application
  mul_nonneg (norm_nonneg ?m.659)

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instAdd ↦ 294
  Real.instOne ↦ 12
  Real.instZero ↦ 228
  Real.instLE ↦ 4
```

## Missing stripFibreJetField reference

Original lines987–987; 114 bytes / SHA256 `9f9a72294c83196686e9de2d25e4afa9ab45bb32d263bbe3cafbca93b55ab7a2`.

```text
error: JainFirst/Pairwise/NativePrescribedTransportFrameGauge.lean:251:8: Unknown identifier `stripFibreJetField`
```

CobordismFixedBoundaryAmbientFrameGauge built incrementally in6.0 seconds. This does not constitute full fresh acceptance. No failed receipt checker was invoked and no proof repair is included in this evidence checkpoint.
