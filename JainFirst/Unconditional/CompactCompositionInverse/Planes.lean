module

public import JainFirst.Unconditional.CompactCompositionInverse.Axes
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.StripCore

/-! Verify both stationary trace planes in the selected chord chart at its actual centre. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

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
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


namespace MiddleChart

variable {g : HamiltonianChord P L₀ L₁} (N : MiddleChart P g)

variable (hω : form.IsSymplectic)

include hω in
theorem flow_origin (t : ℝ) (ht : t ∈ Width) :
    chordFlowChartTube P N.chart (t,0) = g.val (chordParameter t) := by
  change chordFlow P 0 t (N.chart.symm 0) = _
  rw [N.origin_inv]
  have h := chord_eq_flow P hω.isNondegenerate g (chordParameter t)
  have ht' : (chordParameter t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  simpa only [ht'] using h

theorem frame_origin (t : ℝ) (v : E) :
    chordFlowChartTubeFrame P hω.isNondegenerate N.chart t 0 N.at_zero
      (chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) t (N.basis v)) = v := by
  let f (y : M) (hy : y ∈ N.chart.source) : E ≃L[ℝ] E :=
    (chordFlowTangentTransport P hω.isNondegenerate y t).symm.trans
      (partialChartFrame N.chart y hy)
  have he : f (N.chart.symm 0) (N.chart.toPartialEquiv.map_target N.at_zero) =
      f (g.val chordStart) N.centre := by
    congr 1
    exact N.origin_inv
  change f (N.chart.symm 0) (N.chart.toPartialEquiv.map_target N.at_zero) _ = _
  rw [he]
  change partialChartFrame N.chart _ N.centre
    ((chordFlowTangentTransport P hω.isNondegenerate _ t).symm
      (chordFlowTangentTransport P hω.isNondegenerate _ t (N.basis v))) = v
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (partialChartFrame N.chart _ N.centre).apply_symm_apply v

def planes (side : Bool) (_ : ℝ) : Submodule ℝ E := if side = true then N.high else N.low

theorem stationary (lower upper : BraneData I M) [lower.model.Boundaryless] [upper.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (hs : lower.support = L₀) (ht : upper.support = L₁)
    {gap : ℝ} (hδ : 0 ≤ δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization P lower upper (chordFlow P 0) g gap) :
    ∃ B : Symbol,
      (∀ᵐ z ∂ν, ∀ q : Jet, B z q = q.2.1 + N.field hω.isNondegenerate (z.2,0) q.2.2) ∧
      (∀ᵐ z ∂ν, ∀ w : E, (stripSmoothWeightSpliceSymbol B δ) z (0,w,0) = w) ∧
      (stripJetOperator 0 N.planes 4 (stripSmoothWeightSpliceSymbol B δ)).IsInvertible := by
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one chordFinish.property
  refine stationary_at_chord hω g lower upper hl hu
    (by rw [hs,hStart]; exact g.property.1)
    (by rw [ht,hFinish]; exact g.property.2.1)
    hδ hg hSpec N.basis N.low N.high ?_ ?_ _
    (N.stationary_smooth _) (fun t _ ↦ N.stationary_eq _ t)
  · intro v
    let u : E := chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) 0 (N.basis v)
    have h := chordFlowChartTubeFrame_lower_mem_tangentAt P hω lower N.chart N.low
      hl.isSmoothEmbedding (by rw [hs]; exact N.lower) N.at_zero (Submodule.zero_mem _) u
    rw [show chordFlowChartTubeFrame P hω.isNondegenerate N.chart 0 0 N.at_zero u = v
      from N.frame_origin hω 0 v] at h
    exact h.trans (congrArg (fun y : M ↦ lower.TangentAt y u)
      (N.flow_origin hω 0 ⟨le_rfl,zero_le_one⟩)).to_iff
  · intro v
    let u : E := chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) 1 (N.basis v)
    have h := chordFlowChartTubeFrame_upper_mem_tangentAt P hω upper N.chart N.high
      hu (by rw [ht]; exact N.upper) N.at_zero (Submodule.zero_mem _) u
    rw [show chordFlowChartTubeFrame P hω.isNondegenerate N.chart 1 0 N.at_zero u = v
      from N.frame_origin hω 1 v] at h
    exact h.trans (congrArg (fun y : M ↦ upper.TangentAt y u)
      (N.flow_origin hω 1 ⟨zero_le_one,le_rfl⟩)).to_iff

end MiddleChart

end JainFirst.Unconditional.CompactCompositionInverse
