module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseCoordinates
public import JainFirst.Pairwise.CobordismFixedBoundaryTranslation
public import JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A compactly supported physical observation in the exact fixed-boundary tube. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 185000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance mixedStageCobordismRelativePhaseKernelExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {u : C(Square, M)} (F : CobordismFixedBoundaryAmbientFrame i u)
  (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip)

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local instance mixedStageCobordismRelativePhaseKernelCLMFinite : FiniteDimensional ℝ (E →L[ℝ] W) :=
  ContinuousLinearMap.finiteDimensional

include hu in
/-- A fixed interior test of the actual inverse displacement can be
extended to one globally smooth compact-in-source ambient observation. -/
theorem exists_mixedStageCobordismRelativePhaseKernel
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β) (hSupp : tsupport β ⊆ openStrip) (ℓ : E →L[ℝ] ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hU : IsOpen U)
    (hFeat : range (cobordismFixedBoundaryFeature i u F.matrix) ⊆ U)
    (Q : Features × W → E) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ)) :
    ∃ K : Point × W → ℝ, ContDiff ℝ ∞ K ∧
      (∀ z y, z ∉ tsupport β → K (z,y) = 0) ∧
      ∀ z y, ‖y - i (stripMap u z)‖ < ρ / 2 →
        K (z,y) = β z * ℓ (Q (cobordismFixedBoundary_physicalFeatures i u F.matrix z, y - i (stripMap u z))) := by
  let feature := cobordismFixedBoundaryFeature i u F.matrix
  let χ := cobordismFixedBoundary_physicalFeatures i u F.matrix
  let K₀ := range feature ×ˢ closedBall (0 : W) (ρ / 2)
  let : ProperSpace W := FiniteDimensional.proper ℝ W
  let : ProperSpace (Features × W) := FiniteDimensional.proper ℝ (Features × W)
  have hK₀ : IsCompact K₀ := (isCompact_range feature.continuous).prod (isCompact_closedBall (0 : W) (ρ / 2))
  have hKU : K₀ ⊆ U ×ˢ ball (0 : W) ρ := prod_mono hFeat (closedBall_subset_ball (half_lt_self hρ))
  obtain ⟨Q',hQ',_,_,_,hEq⟩ := hQ.exists_contDiff_eventuallyEq_on_isCompact hK₀ (hU.prod isOpen_ball) hKU
  let c : Point → W := i ∘ stripMap u
  let R (p : Point × W) := (χ p.1,p.2 - c p.1)
  let K (p : Point × W) := β p.1 • ℓ (Q' (R p))
  have hc : ContDiffOn ℝ ∞ c closedStrip := (i.contMDiff.comp_contMDiffOn hu).contDiffOn
  let B := openStrip ×ˢ (univ : Set W)
  have hB : IsOpen B := (isOpen_Ioo.preimage continuous_snd).prod isOpen_univ
  have hMaps : MapsTo (Prod.fst : Point × W → Point) B closedStrip :=
    fun _ hz ↦ Ioo_subset_Icc_self hz.1
  have hR : ContDiffOn ℝ ∞ R B :=
    ((contDiffOn_cobordismFixedBoundary_physicalFeatures i u F hu).comp contDiff_fst.contDiffOn hMaps).prodMk
      (contDiff_snd.contDiffOn.sub (hc.comp contDiff_fst.contDiffOn hMaps))
  have hConc : ContDiffOn ℝ ∞ (fun z : Point × W ↦ ℓ (Q' (R z))) B :=
    ℓ.contDiff.comp_contDiffOn (hQ'.comp_contDiffOn hR)
  have hβB : tsupport (β ∘ (Prod.fst : Point × W → Point)) ⊆ B := by
    intro p hp
    exact ⟨hSupp (tsupport_comp_subset_preimage β continuous_fst hp), mem_univ _⟩
  have hK : ContDiff ℝ ∞ K := hConc.contDiff_smul_of_tsupport_subset hB
    (hβ.comp contDiff_fst).contDiffOn hβB
  refine ⟨K,hK,fun z y hz ↦ ?_,fun z y hy ↦ ?_⟩
  · change β z • ℓ (Q' (R (z,y))) = 0
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  · have hPoint : R (z,y) ∈ K₀ := ⟨mem_range_self (stripParameter z.1,chordParameter z.2),
      mem_closedBall_zero_iff.mpr hy.le⟩
    change β z * ℓ (Q' (R (z,y))) = β z * ℓ (Q (R (z,y)))
    rw [(hEq _ hPoint).self_of_nhds]

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

include hu in
/-- The continuous value of the genuine raw weighted translation jet is
exactly the physical longitudinal tangent in the original frame throughout
the open strip. This uses the maintained weighted value reader. -/
theorem mixedStageCobordismRelative_phaseOrbit_readout
    (S : SpatialStripTube I (M := M) δ planes) (orbit : StripW1p δ planes 4)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1,chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u) z ds))) :
    EqOn (S.fullBoundedValue orbit : Point → E) (cobordismFixedBoundary_longitudinalField u F.frame) openStrip := by
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  let ξ := cobordismFixedBoundary_longitudinalField u F.frame
  have hξ := contDiffOn_cobordismFixedBoundary_longitudinalField i u F hu
  have hRead : (S.fullBoundedValue orbit : Point → E) =ᵐ[ν] ξ := by
    filter_upwards [S.fullBoundedValue_ae orbit,hRaw,ae_restrict_mem hopen.measurableSet] with z hval hjet hz
    rw [hval,hjet]
    change Real.exp (-δ * |z.1|) • (Real.exp (δ * |z.1|) •
      (F.frame (stripParameter z.1,chordParameter z.2)).symm (mfderiv 𝓘(ℝ, Point) I (stripMap u) z ds)) = ξ z
    rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
    exact (cobordismFixedBoundary_longitudinalField_eq_open u F.frame hz).symm
  exact Measure.eqOn_open_of_ae_eq hRead hopen (S.fullBoundedValue orbit).continuous.continuousOn
    (hξ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))

end JainFirst.Pairwise
