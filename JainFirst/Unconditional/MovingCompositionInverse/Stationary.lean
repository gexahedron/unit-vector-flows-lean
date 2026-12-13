module

public import JainFirst.Unconditional.MovingCompositionInverse.Axes
public import JainFirst.Floer.V4.PairExistence.StationaryBlockAdaptedChart

/-! Recover both Lagrangian planes and every signed shift test from the retained middle spectrum. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

open JainFirst.Unconditional.CompactCompositionInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


namespace NeckChart

variable {g : HamiltonianChord P L₀ L₁} (N : NeckChart P g)

open JainFirst.Native.Slice.Block

theorem stationary (hω : form.IsSymplectic)
    (lower upper : BraneData I M) [lower.model.Boundaryless] [upper.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (hs : lower.support = L₀) (ht : upper.support = L₁)
    {gap : ℝ} (hδ : 0 ≤ δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization P lower upper (fun _ x ↦ x) g gap) :
    ∃ B : Symbol,
      (∀ᵐ z ∂ν, ∀ q : Jet, B z q = q.2.1 + N.field (z.2,0) q.2.2) ∧
      (∀ᵐ z ∂ν, ∀ w : E, (stripSmoothWeightSpliceSymbol B δ) z (0,w,0) = w) ∧
      (stripJetOperator 0 N.planes 4 (stripSmoothWeightSpliceSymbol B δ)).IsInvertible := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let x := g.val chordStart
  let e := N.basis
  have hl₀ : x ∈ lower.support := by rw [hs]; exact g.property.1
  have hu₁ : x ∈ upper.support := by
    have hc : g.val chordFinish = x := by
      have hh := hSpec.1 1 ⟨zero_le_one,le_rfl⟩
      rw [show chordParameter (1 : ℝ) = chordFinish from
        projIcc_of_mem zero_le_one chordFinish.property] at hh
      exact hh
    rw [ht,← hc]
    exact g.property.2.1
  have hQ₀ (v : E) : v ∈ N.low ↔ lower.TangentAt x (e v) := by
    have h := adaptedChart_frame_mem_tangentAt lower hl.isSmoothEmbedding N.chart N.low
      (by rw [hs]; exact N.lower) N.centre hl₀ (e v)
    rwa [show partialChartFrame N.chart _ N.centre (e v) = v from
      (partialChartFrame N.chart _ N.centre).apply_symm_apply v] at h
  have hQ₁ (v : E) : v ∈ N.high ↔ upper.TangentAt x (e v) := by
    have h := adaptedChart_frame_mem_tangentAt upper hu.isSmoothEmbedding N.chart N.high
      (by rw [ht]; exact N.upper) N.centre hu₁ (e v)
    rwa [show partialChartFrame N.chart _ N.centre (e v) = v from
      (partialChartFrame N.chart _ N.centre).apply_symm_apply v] at h
  let σ := (hω.isNondegenerate.symplecticFormAt x).transport e.symm.toLinearEquiv
  let K := zeroHEndNormalizedACS P x e
  have h₀ : σ.IsLagrangian N.low :=
    (zeroHNormalizedPlane_of_actualTrace hω.isNondegenerate x lower hl hl₀ e e
      (ContinuousLinearEquiv.refl ℝ E) N.low hQ₀ (fun _ ↦ rfl)).1
  have h₁ : σ.IsLagrangian N.high :=
    (zeroHNormalizedPlane_of_actualTrace hω.isNondegenerate x upper hu hu₁ e e
      (ContinuousLinearEquiv.refl ℝ E) N.high hQ₁ (fun _ ↦ rfl)).1
  let A (t : ℝ) := N.field (t,0)
  have hA := N.stationary_smooth
  have hJ (t : ℝ) (_ : t ∈ Width) := N.stationary_eq t
  have hK : ContDiffOn ℝ ∞ (fun t ↦ (K t).toLinearMap.toContinuousLinearMap) Width :=
    hA.congr fun t ht ↦ ContinuousLinearMap.ext fun v ↦ (hJ t ht v).symm
  obtain ⟨B,hB⟩ := stationary_coefficient A hA.continuousOn
  have hd : ∀ᵐ z ∂ν, ∀ w : E, B z (0,w,0) = w := by
    filter_upwards [hB] with z hz w
    rw [hz,map_zero,add_zero]
  refine ⟨B,hB,?_,stationary_weighted_model _ B δ hd
    (RelativeIdentityRegularity.invertible_growing_of_directional_interval _ B hδ hd ?_)⟩
  · filter_upwards [stripSmoothWeightSpliceSymbol_ae B δ,hd] with z hz hs w
    rw [hz,hs,smul_zero,sub_zero]
  · intro a ha
    have hT := zeroHEndNormalizedACS_shiftTransverse P lower upper g hSpec e N.low N.high
      (fun v ↦ (hQ₀ v).1) (fun v ↦ (hQ₁ v).1) (ha.trans_lt hg)
    refine signedEnd_isInvertible_of_shiftTransverse_on_closedWidth σ K
      (fun t _ ↦ zeroHEndNormalizedACS_compatible P hω x e t)
      (zeroHEndNormalizedACS_continuous P x e) hK h₀ h₁ hT B ?_
    filter_upwards [hB,Floer.openStrip_ae] with z hz ho q
    rw [hz,hJ z.2 (Ioo_subset_Icc_self ho)]

end NeckChart

end JainFirst.Unconditional.MovingCompositionInverse
