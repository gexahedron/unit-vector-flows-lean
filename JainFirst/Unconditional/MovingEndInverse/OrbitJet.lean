module

public import JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol
public import JainFirst.Unconditional.MovingEndInverse.PointModel
public import JainFirst.Unconditional.MovingEndInverse.OrbitPhysical
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2ClosedCore

/-! Identify the entire autonomous first jet in the fixed continuation coordinates. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 120000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance endOrbitJetFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance endOrbitJetFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance endOrbitJetFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance endOrbitJetJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance endOrbitJetJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

namespace CobordismFixedBoundarySpatialSectionData

variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

open NativeSelectedContinuationReadoutDraft JainFirst.Unconditional.RelativeIdentityRegularity

theorem orbit_jet (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) Floer.closedStrip)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) :
    ∀ᵐ z ∂μ, ∀ j : E × E × E, C.centreSymbol z j =
      C.S.shiftedPairFirstJet (memberPointModel (ContinuationData.ofStripData A) z)
        (C.S.fullBoundedValue 0) z j := by
  filter_upwards [C.centreSymbol_ae,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hC hz j
  let D := ContinuationData.ofStripData A
  let ξ := fun _ : Point ↦ (0 : E)
  have he : (C.S.fullBoundedValue 0 : Point → E) = ξ :=
    funext fun w ↦ DFunLike.congr_fun (map_zero C.S.fullBoundedValue) w
  have hn : Floer.closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz) (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hd : fderivWithin ℝ ξ Floer.closedStrip z = 0 := by
    rw [fderivWithin_of_mem_nhds hn]
    exact (hasFDerivAt_const (0 : E) z).fderiv
  have hq : (C.background z,ξ z) ∈ C.U ×ˢ ball 0 C.S.radius :=
    ⟨C.background_mem (subset_closure (mem_range_self z)),mem_ball_self C.S.radius_pos⟩
  have hn' := (C.U_open.prod isOpen_ball).mem_nhds hq
  have hg := ((C.principal_smooth _ hq).contDiffAt hn').differentiableAt (by simp)
  have hl := ((C.zerothResidual_smooth _ hq).contDiffAt hn').differentiableAt (by simp)
  have hpair : DifferentiableAt ℝ (fun x : E ↦ (C.background z,x)) (ξ z) :=
    (differentiableAt_const _).prodMk differentiableAt_id
  rw [hC j,he]
  refine Eq.trans ?_ (C.S.spatialCoefficientFirstJet_eq_shiftedPairFirstJet
    (pointFrozenStripData D z) ξ z C.principal C.zerothResidual (C.background z)
    hg (hl.comp (ξ z) hpair) ?_ ?_ j)
  · rw [hd,zero_apply,Analysis.spatialCoefficientFirstJet,map_zero,add_zero]
  · filter_upwards [ball_mem_nhds (0 : E) C.S.radius_pos,
      ball_mem_nhds (0 : E) T.radius_pos] with x hx hx'
    exact (C.orbit_coefficients hu hZero hz x hx hx').1.trans
      ((identity_principal C.S A z x).symm.trans (pointFrozenStripData_principal C.S D z x).symm)
  · filter_upwards [ball_mem_nhds (0 : E) C.S.radius_pos,
      ball_mem_nhds (0 : E) T.radius_pos] with x hx hx'
    exact (C.orbit_coefficients hu hZero hz x hx hx').2.trans
      ((identity_zeroth C.S A z x).symm.trans (pointFrozenStripData_zeroth C.S D z x).symm)

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
