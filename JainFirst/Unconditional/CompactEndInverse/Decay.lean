module
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetNativeEndJets
public import JainFirst.Native.StripAnalysis.StripLongitudinalTailBounds
public import JainFirst.Pairwise.CobordismFixedBoundaryTranslationDecay
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsFeatureBound
import all JainFirst.Floer.StripDomain
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

public import JainFirst.Pairwise.CobordismFixedBoundaryTranslation
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Analysis.SpatialChartTranslationKernel
public import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import all JainFirst.Floer.StripCore
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Analysis.SpatialChartHamiltonianDifferential

/-! The retained matrix derivative and the full jets of the two chords give weighted translation decay. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open JainFirst.Unconditional.RelativeIdentityRegularity

open Floer
open Floer.V4 (spatialAmbientStructure contDiffOn_spatialAmbientStructure
  spatialAmbientStructure_apply_inclusion)
open JainFirst.Analysis
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}


open JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
  JainFirst.Native.Slice.Block

local notation "Base" => CobordismFixedBoundaryFeatures E W

theorem compact_velocity_decay
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (u : Strip A input output)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u.toContinuation δ)
    {K : ℝ} (hK : 0 ≤ K) (hFeature : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap (cobordismFixedBoundaryFeature i u.map F.matrix)) Floer.closedStrip z‖ ≤ K) :
    ∃ r > δ, ∃ B > (0:ℝ), ∀ z ∈ Floer.closedStrip,
      ‖(cobordismFixedBoundary_longitudinalField u.map F.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) Floer.closedStrip z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) Floer.closedStrip z dt)‖ ≤
        B * Real.exp (-(r * |z.1|)) := by
  let χ := stripMap (cobordismFixedBoundaryFeature i u.map F.matrix)
  have hc : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  let p : Base →L[ℝ] (E →L[ℝ] W) :=
    (ContinuousLinearMap.snd ℝ W (E →L[ℝ] W)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have hp (z) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (p ∘ χ) Floer.closedStrip z‖ ≤ ‖p‖ * K := by
    have hd := p.hasFDerivAt.comp_hasFDerivWithinAt z
      ((hc.differentiableOn (by simp) z hz).hasFDerivWithinAt)
    rw [hd.fderivWithin (uniqueDiffOn_closedStrip z hz)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hFeature z hz) (norm_nonneg _))
  obtain ⟨r,hr,hj⟩ := ambientTailJets_of_continuationFullEndJets u.toContinuation hEnd i i.contMDiff
  let f := i ∘ stripMap u.map
  let g (out : Bool) (t : ℝ) := i ((if out then output else input).val (chordParameter t))
  have hf : ContDiffOn ℝ ∞ f Floer.closedStrip := (i.contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have hg (out : Bool) : ContDiffOn ℝ ∞ (g out) (Icc (0:ℝ) 1) :=
    (i.contMDiff.comp_contMDiffOn (if out then output else input).property.2.2.1).contDiffOn
  obtain ⟨_,_,B,_,hB⟩ := exists_strip_longitudinal_bounds_of_chordJets f hf g hg (hδ.trans hr.le)
    (by
      intro out k
      obtain ⟨C,N,hC,hN,h⟩ := hj out k
      refine ⟨C,N,hC,hN,fun z hz hs ↦ ?_⟩
      rw [← neg_mul]
      cases out <;> exact h z hz hs)
  obtain ⟨b,hb,h⟩ := exists_cobordismFixedBoundary_longitudinal_decay_of_ambientJets
    i u.map F u.smooth (rate := r) (C := B) (R := 0) (mul_nonneg (norm_nonneg p) hK)
    (by
      intro z hz _
      exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (hB z hz).2,
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hB z hz).2⟩) (fun z hz _ ↦ hp z hz)
  exact ⟨r,hr,b,hb,fun z hz ↦ h z hz (abs_nonneg _)⟩

end JainFirst.Pairwise
