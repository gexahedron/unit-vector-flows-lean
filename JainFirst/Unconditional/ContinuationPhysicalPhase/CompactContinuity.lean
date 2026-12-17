module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactTube
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.Ray
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Norm-continuity of the actual compact-end phase alignment

The original common readout and its retained continuous features recover
the very same anchor isometry. Only the neck threshold is raised.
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
set_option synthInstance.maxHeartbeats 160000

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

/-- Norm-continuity of the same original negative anchor alignment,
derived from the jointly retained readout and feature continuity. -/
theorem continuous_negativeEndComparison
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hFeatures : Continuous (fun R : Ici T.start ↦ (T.frames R R.property).features))
    (N : ℝ) (hN : T.start ≤ N) (S : ℝ) (hS : T.start ≤ S)
    (z₀ : Point) (hz₀ : z₀ ∈ Floer.closedStrip)
    (hN₀ : z₀.1 - N ≤ -(N / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1) :
    Continuous (fun R : Ici N ↦
      (negativeEndComparison T R S (hN.trans R.property) hS z₀).toContinuousLinearEquiv.toContinuousLinearMap) := by
  let f := fun R : Ici N ↦ (T.frames R (hN.trans R.property)).features
    (negativeEndSquare R z₀)
  let f₀ := (T.frames S hS).features (negativeEndSquare S z₀)
  let e := fun R : Ici N ↦ negativeEndComparison T R S (hN.trans R.property) hS z₀
  have hFam : Continuous (fun R : Ici N ↦ (T.frames R (hN.trans R.property)).features) :=
    hFeatures.comp (continuous_neckRayInclusion hN)
  have hPoint : Continuous (fun R : Ici N ↦ negativeEndSquare R z₀) :=
    (Floer.continuous_stripParameter.comp (continuous_const.sub continuous_subtype_val)).prodMk continuous_const
  have hf : Continuous f := continuous_eval.comp (hFam.prodMk hPoint)
  have hi : Injective (fiberDerivative T.coefficients.readout (f₀, 0)) :=
    T.coefficients.readout_injective f₀ ((T.frames S hS).features_mem _)
  apply continuous_alignment_of_readout_eq T.coefficients.readout
    T.coefficients.readout_smooth f hf f₀ hi e T.coefficients.radius_pos
  intro R v hv
  have hR₀ : z₀.1 - R.val ≤ -(R.val / 2) - 1 := by
    have hRN : N ≤ R.val := R.property
    linarith only [hN₀, hRN]
  have hev : e R v ∈ ball 0 T.coefficients.radius := by
    simpa only [mem_ball, dist_zero_right, (e R).norm_map] using hv
  have hvR : v ∈ ball 0 (T.frames R (hN.trans R.property)).tube.radius := by
    simpa only [(T.frames R (hN.trans R.property)).tube_radius] using hv
  change T.coefficients.readout
      (stripMap (T.frames S hS).features (negativeEndPoint S z₀), e R v) =
    T.coefficients.readout
      (stripMap (T.frames R (hN.trans R.property)).features (negativeEndPoint R z₀), v)
  rw [(T.frames S hS).readout_tube (negativeEndPoint S z₀)
      (negativeEndPoint_closed S hz₀) (e R v) hev,
    (T.frames R (hN.trans R.property)).readout_tube (negativeEndPoint R z₀)
      (negativeEndPoint_closed R hz₀) v hv]
  exact congrArg (cobordismFixedBoundary_sphereProductInclusion D)
    (negative_end_tube_comparison T hNatural R S (hN.trans R.property) hS
      z₀ z₀ hz₀ hz₀ hR₀ hS₀ hR₀ hS₀ v hvR)

end Negative

section Positive

variable {output : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveCompactFrames lowerBrane upperBrane δ C w u)

/-- Norm-continuity of the same original positive anchor alignment,
with its own sign and the original physical source fibres. -/
theorem continuous_positiveEndComparison
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hFeatures : Continuous (fun R : Ici T.start ↦ (T.frames R R.property).features))
    (N : ℝ) (hN : T.start ≤ N) (S : ℝ) (hS : T.start ≤ S)
    (z₀ : Point) (hz₀ : z₀ ∈ Floer.closedStrip)
    (hN₀ : N / 2 + 1 ≤ z₀.1 + N)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S) :
    Continuous (fun R : Ici N ↦
      (positiveEndComparison T R S (hN.trans R.property) hS z₀).toContinuousLinearEquiv.toContinuousLinearMap) := by
  let f := fun R : Ici N ↦ (T.frames R (hN.trans R.property)).features
    (positiveEndSquare R z₀)
  let f₀ := (T.frames S hS).features (positiveEndSquare S z₀)
  let e := fun R : Ici N ↦ positiveEndComparison T R S (hN.trans R.property) hS z₀
  have hFam : Continuous (fun R : Ici N ↦ (T.frames R (hN.trans R.property)).features) :=
    hFeatures.comp (continuous_neckRayInclusion hN)
  have hPoint : Continuous (fun R : Ici N ↦ positiveEndSquare R z₀) :=
    (Floer.continuous_stripParameter.comp (continuous_const.add continuous_subtype_val)).prodMk continuous_const
  have hf : Continuous f := continuous_eval.comp (hFam.prodMk hPoint)
  have hi : Injective (fiberDerivative T.coefficients.readout (f₀, 0)) :=
    T.coefficients.readout_injective f₀ ((T.frames S hS).features_mem _)
  apply continuous_alignment_of_readout_eq T.coefficients.readout
    T.coefficients.readout_smooth f hf f₀ hi e T.coefficients.radius_pos
  intro R v hv
  have hR₀ : R.val / 2 + 1 ≤ z₀.1 + R.val := by
    have hRN : N ≤ R.val := R.property
    linarith only [hN₀, hRN]
  have hev : e R v ∈ ball 0 T.coefficients.radius := by
    simpa only [mem_ball, dist_zero_right, (e R).norm_map] using hv
  have hvR : v ∈ ball 0 (T.frames R (hN.trans R.property)).tube.radius := by
    simpa only [(T.frames R (hN.trans R.property)).tube_radius] using hv
  change T.coefficients.readout
      (stripMap (T.frames S hS).features (positiveEndPoint S z₀), e R v) =
    T.coefficients.readout
      (stripMap (T.frames R (hN.trans R.property)).features (positiveEndPoint R z₀), v)
  rw [(T.frames S hS).readout_tube (positiveEndPoint S z₀)
      (positiveEndPoint_closed S hz₀) (e R v) hev,
    (T.frames R (hN.trans R.property)).readout_tube (positiveEndPoint R z₀)
      (positiveEndPoint_closed R hz₀) v hv]
  exact congrArg (cobordismFixedBoundary_sphereProductInclusion D)
    (positive_end_tube_comparison T hNatural R S (hN.trans R.property) hS
      z₀ z₀ hz₀ hz₀ hR₀ hS₀ hR₀ hS₀ v hvR)

end Positive

end JainFirst.Unconditional.ContinuationPhysicalPhase

