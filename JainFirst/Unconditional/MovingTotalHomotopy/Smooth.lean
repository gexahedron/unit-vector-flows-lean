module

public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic
public import JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalGeometry
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation

/-! A smooth zero of the restored framed section satisfies the pointwise physical equation. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Unconditional.ContinuationBreakingZeroReadback JainFirst.Pairwise
  JainFirst.Floer.V4

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
local notation "S₀" => Floer.closedStrip
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)

theorem equation_of_smooth_zero [I.Boundaryless] (hω : form.IsNondegenerate)
    (hδ : 0 ≤ δ) {x : StripW1p δ W.planes 4} (hx : x ∈ W.tube.region)
    (hz : W.sectionMap x = 0)
    (hs : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap (W.tube.map x)) S₀) :
    ∀ z ∈ Floer.openStrip, continuationNativeResidual K (W.tube.map x) z = 0 := by
  let S := W.tube
  have hc := mem_core_of_smooth hδ W hx hs
  have ha := (sectionMap_eq_zero_iff_of_core W hc).mp hz
  let ξ : Point → X := S.fullBoundedValue x
  have hξ : ContDiffOn ℝ ∞ ξ S₀ :=
    S.continuation_value_smooth_of_physicalSmooth incl W.features W.features_smooth A.readout
      A.readout_smooth (fun z hz y hy ↦ W.readout_tube z hz y (W.tube_radius ▸ hy)) hx hs
  have hraw := S.fullBoundedValue_rawJet_of_contDiffOn hδ x hξ
  let ψ (z : Point) : X := fderivWithin ℝ ξ S₀ z ds +
    S.continuationPrincipalInFrame K z (ξ z) (fderivWithin ℝ ξ S₀ z dt) +
    S.continuationZerothResidualInFrame K z (ξ z)
  have he (z : Point) (hz : z ∈ Floer.openStrip) :
      S.frame x z (continuationNativeResidual K (S.map x) z) = ψ z :=
    S.frame_continuationResidual_eq_coefficients K hc ξ hξ hraw hz
  have hAE : ψ =ᵐ[ν] fun _ ↦ 0 := by
    have hh : ∀ᵐ z ∂ν, z ∈ Floer.openStrip :=
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
    filter_upwards [hh,ha] with z hZ hA
    exact (he z hZ).symm.trans ((congrArg (S.frame x z) hA).trans (_root_.map_zero _))
  obtain ⟨hJ,hZ⟩ := S.contDiffOn_continuationCoefficients incl K hω
  have hd : ContinuousOn (fderivWithin ℝ ξ S₀) Floer.openStrip :=
    (hξ.continuousOn_fderivWithin uniqueDiffOn_closedStrip_sections (by simp)).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hξFeature : ContinuousOn (fun z ↦ (z,ξ z)) Floer.openStrip :=
    continuousOn_id.prodMk (hξ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))
  have hdom : MapsTo (fun z ↦ (z,ξ z)) Floer.openStrip S.continuationInteriorRegion :=
    fun z hz ↦ ⟨hz,S.value_ball hx (closedStripValuePoint z)⟩
  have hψ : ContinuousOn ψ Floer.openStrip :=
    ((hd.clm_apply continuousOn_const).add
      ((hJ.continuousOn.comp hξFeature hdom).clm_apply (hd.clm_apply continuousOn_const))).add
      (hZ.continuousOn.comp hξFeature hdom)
  have hψZero := Measure.eqOn_open_of_ae_eq hAE
    (isOpen_Ioo.preimage continuous_snd) hψ continuousOn_const
  intro z hZ
  exact (S.frame x z).map_eq_zero_iff.mp ((he z hZ).trans (hψZero hZ))

end JainFirst.Unconditional.MovingTotalHomotopy
