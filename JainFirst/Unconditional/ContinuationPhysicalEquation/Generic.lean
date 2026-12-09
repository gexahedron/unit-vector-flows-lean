module

public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic
import all JainFirst.Native.BlockF2TraceBound

/-!
# Pointwise physical equations of restored continuation zeros

The completed restored equation is an equality in `StripLp 4`. Its existing
smooth-core readback therefore gives the original continuation residual only
almost everywhere. This file proves the remaining pointwise implication.

The framed residual is expressed using the smooth representative of the same
weighted state and the retained principal and zeroth coefficients. That
expression is continuous on the open strip, so its almost-everywhere vanishing
implies vanishing at every point. The original tube frame is invertible.

For a regional state whose literal physical map is smooth on the closed strip,
the fixed tube readout recovers a smooth coordinate in the same completion.
No native-strip or finite-energy assumption is used, and the generally nonzero
centre offset of the restored section is retained throughout.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationPhysicalEquation

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingZeroReadback
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M} {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}

/-- A zero in the smooth core of the retained restored section satisfies the
original continuation equation at every point of the open strip. The original
weight, frame, datum and nonzero centre offset are unchanged. -/
theorem physicalEquation_of_core
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.core)
    (hzero : W.sectionMap x = 0) :
    ∀ z ∈ Floer.openStrip, continuationNativeResidual K (W.tube.map x) z = 0 := by
  obtain ⟨ξ, hξ, hjet⟩ := W.tube.core_realized hx
  let ψ (z : Point) :=
    fderivWithin ℝ ξ Floer.closedStrip z (1, 0) +
      A.principal (W.background z, ξ z)
        (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) +
      A.zeroth (W.background z, ξ z)
  have hball (z : Point) (hz : z ∈ Floer.openStrip) : ξ z ∈ ball (0 : X) A.radius := by
    rw [← W.tube_radius]
    exact W.tube.value_smooth ξ x hξ hjet ⟨z, Ioo_subset_Icc_self hz⟩ ▸
      W.tube.value_ball (W.tube.core_subset_region hx) ⟨z, Ioo_subset_Icc_self hz⟩
  have hframe (z : Point) (hz : z ∈ Floer.openStrip) :
      W.tube.frame x z (continuationNativeResidual K (W.tube.map x) z) = ψ z := by
    have h := W.tube.frame_continuationResidual_eq_coefficients K hx ξ hξ hjet hz
    rwa [← W.principal_native z hz (ξ z) (hball z hz),
      ← W.zeroth_native z hz (ξ z) (hball z hz)] at h
  have hres := (sectionMap_eq_zero_iff_of_core W hx).mp hzero
  have hAE : ψ =ᵐ[ν] (fun _ ↦ 0) := by
    filter_upwards [hres, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz hzS
    rw [← hframe z hzS, hz, _root_.map_zero]
  have hfeatures : ContinuousOn (fun z ↦ (W.background z, ξ z)) Floer.openStrip :=
    W.background.continuous.continuousOn.prodMk
      (hξ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))
  have hdomain : MapsTo (fun z ↦ (W.background z, ξ z)) Floer.openStrip
      (A.domain ×ˢ ball (0 : X) A.radius) :=
    fun z hz ↦ ⟨A.backgroundSet_subset (W.background_mem z), hball z hz⟩
  have hξ₁ : ContDiffOn ℝ 1 ξ Floer.closedStrip := hξ.of_le (by simp)
  have hderiv : ContinuousOn (fderivWithin ℝ ξ Floer.closedStrip) Floer.openStrip :=
    (hξ₁.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hψ : ContinuousOn ψ Floer.openStrip :=
    ((hderiv.clm_apply continuousOn_const).add
      ((A.principal_smooth.continuousOn.comp hfeatures hdomain).clm_apply
        (hderiv.clm_apply continuousOn_const))).add
      (A.zeroth_smooth.continuousOn.comp hfeatures hdomain)
  have hpoint := Measure.eqOn_open_of_ae_eq hAE
    (isOpen_Ioo.preimage continuous_snd) hψ continuousOn_const
  intro z hz
  apply (W.tube.frame x z).injective
  rw [hframe z hz, hpoint hz, _root_.map_zero]

/-- Every regional zero whose literal map is smooth on the closed strip
satisfies the pointwise original continuation equation. Smoothness is the
separate recovery input; native-strip membership and finite energy are not
premises, and neither the tube nor the weighted state is reselected. -/
theorem physicalEquation_of_smooth (hδ : 0 ≤ δ)
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.region)
    (hzero : W.sectionMap x = 0)
    (hs : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (W.tube.map x)) Floer.closedStrip) :
    ∀ z ∈ Floer.openStrip, continuationNativeResidual K (W.tube.map x) z = 0 :=
  physicalEquation_of_core W (mem_core_of_smooth hδ W hx hs) hzero

end JainFirst.Unconditional.ContinuationPhysicalEquation
