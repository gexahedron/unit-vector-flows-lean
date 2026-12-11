module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment
public import JainFirst.Unconditional.ContinuationPhysicalPhase.Readout

/-!
# Whole-radius comparison of the actual compact continuation tubes

The exterior O3 comparison identifies the physical displacement. The exact
nonlinear readout law then identifies the actual tubes on their original
common ball. The statement concerns every fibre value in that ball.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

attribute [local instance] assemblyJetProper

local notation "Point" => (ℝ × ℝ)

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

section Negative

variable {input : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeCompactFrames lowerBrane upperBrane δ C w u)

/-- One constant anchor isometry identifies the original negative
tubes on their entire original common ball. -/
theorem negative_end_tube_comparison
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1)
    (v : D → EuclideanSpace ℝ (Fin 2))
    (hv : v ∈ ball 0 (T.frames R hR).tube.radius) :
    (T.frames S hS).tube.tube
        (negativeEndPoint S z, negativeEndComparison T R S hR hS z₀ v) =
      (T.frames R hR).tube.tube (negativeEndPoint R z, v) := by
  let e := negativeEndComparison T R S hR hS z₀
  have hvA : v ∈ ball 0 T.coefficients.radius := by
    simpa only [(T.frames R hR).tube_radius] using hv
  have hev : e v ∈ ball 0 T.coefficients.radius := by
    simpa only [mem_ball, dist_zero_right, e.norm_map] using hvA
  apply (cobordismFixedBoundary_sphereProductInclusion D).isSmoothEmbedding.isEmbedding.injective
  rw [← (T.frames S hS).readout_tube (negativeEndPoint S z)
      (negativeEndPoint_closed S hz) (e v) hev,
    ← (T.frames R hR).readout_tube (negativeEndPoint R z)
      (negativeEndPoint_closed R hz) v hvA]
  apply hNatural
  · rw [T.features_eq S hS, T.features_eq R hR]
    rfl
  · rw [T.features_eq S hS, T.features_eq R hR]
    change cobordismFixedBoundary_sphereProductInclusion D
        (negativeBreakingPreglue C w u S (negativeEndSquare S z)) =
      cobordismFixedBoundary_sphereProductInclusion D
        (negativeBreakingPreglue C w u R (negativeEndSquare R z))
    rw [negative_preglue_at_endPoint T S hS z hz hSz,
      negative_preglue_at_endPoint T R hR z hz hRz]
  · rw [T.features_eq S hS, T.features_eq R hR]
    exact negative_end_ambient_comparison T R S hR hS z₀ z hz₀ hz hR₀ hS₀ hRz hSz v

end Negative

section Positive

variable {output : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveCompactFrames lowerBrane upperBrane δ C w u)

/-- One constant anchor isometry identifies the original positive
tubes on their entire original common ball. -/
theorem positive_end_tube_comparison
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S)
    (v : D → EuclideanSpace ℝ (Fin 2))
    (hv : v ∈ ball 0 (T.frames R hR).tube.radius) :
    (T.frames S hS).tube.tube
        (positiveEndPoint S z, positiveEndComparison T R S hR hS z₀ v) =
      (T.frames R hR).tube.tube (positiveEndPoint R z, v) := by
  let e := positiveEndComparison T R S hR hS z₀
  have hvA : v ∈ ball 0 T.coefficients.radius := by
    simpa only [(T.frames R hR).tube_radius] using hv
  have hev : e v ∈ ball 0 T.coefficients.radius := by
    simpa only [mem_ball, dist_zero_right, e.norm_map] using hvA
  apply (cobordismFixedBoundary_sphereProductInclusion D).isSmoothEmbedding.isEmbedding.injective
  rw [← (T.frames S hS).readout_tube (positiveEndPoint S z)
      (positiveEndPoint_closed S hz) (e v) hev,
    ← (T.frames R hR).readout_tube (positiveEndPoint R z)
      (positiveEndPoint_closed R hz) v hvA]
  apply hNatural
  · rw [T.features_eq S hS, T.features_eq R hR]
    rfl
  · rw [T.features_eq S hS, T.features_eq R hR]
    change cobordismFixedBoundary_sphereProductInclusion D
        (positiveBreakingPreglue C w u S (positiveEndSquare S z)) =
      cobordismFixedBoundary_sphereProductInclusion D
        (positiveBreakingPreglue C w u R (positiveEndSquare R z))
    rw [positive_preglue_at_endPoint T S hS z hz hSz,
      positive_preglue_at_endPoint T R hR z hz hRz]
  · rw [T.features_eq S hS, T.features_eq R hR]
    exact positive_end_ambient_comparison T R S hR hS z₀ z hz₀ hz hR₀ hS₀ hRz hSz v

end Positive

end JainFirst.Unconditional.ContinuationPhysicalPhase
