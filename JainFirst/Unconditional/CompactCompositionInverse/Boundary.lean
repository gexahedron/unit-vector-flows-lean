module

public import JainFirst.Unconditional.CompactCompositionInverse.Undo
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.StripCore

/-! The change to chord coordinates identifies the trace planes at the actual displaced boundary points. -/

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

variable {Q : Bool → ℝ → Submodule ℝ E} (hω : form.IsNondegenerate)
    (S : SpatialStripTube I (M := M) δ Q)

open JainFirst.Native.Slice.Block

theorem centre_value (z : Point) : stripMap (S.map 0) z = S.tube (z,0) :=
  (S.map_zero _).trans (S.compactTube_pullback _ _)

theorem centre_frame {z : Point} (hz : z ∈ Floer.closedStrip) :
    (S.frame 0 z : E ≃L[ℝ] E) = S.tube_frame z 0 (mem_ball_self S.radius_pos) := by
  classical
  rw [S.frame_eq_tubeFrame S.zero_mem_region hz]
  have hv : S.value 0 ⟨z,hz⟩ = 0 := by rw [map_zero]; rfl
  let F (v : E) : E ≃L[ℝ] E := if h : v ∈ ball 0 S.radius then S.tube_frame z v h
    else ContinuousLinearEquiv.refl ℝ E
  have hf (v : E) (hv : v ∈ ball 0 S.radius) : F v = S.tube_frame z v hv := by
    simp only [F,dite_eq_left hv]
  rw [← hf _ (S.value_ball S.zero_mem_region _),hv,hf _ (mem_ball_self S.radius_pos)]

theorem centre_transition {z : Point} (hz : z ∈ Floer.closedStrip)
    (hy : chordFlow P z.2 0 (S.tube (z,0)) ∈ N.chart.source) :
    let y := chordFlow P z.2 0 (S.tube (z,0))
    let q := N.chart y
    chordFlowChartTube P N.chart (z.2,q) = stripMap (S.map 0) z ∧
      ∀ v : E, N.toModel hω S z (S.frame 0 z v) =
        chordFlowChartTubeFrame P hω N.chart z.2 q (N.chart.map_source hy) v := by
  intro y q
  have he : N.chart.symm q = y := N.chart.toPartialEquiv.left_inv hy
  constructor
  · change chordFlow P 0 z.2 (N.chart.symm q) = _
    rw [he,centre_value]
    unfold y
    rw [chordFlow_trans P hω,chordFlow_self]
  intro v
  let F (x : M) (hx : x ∈ N.chart.source) : E ≃L[ℝ] E :=
    (chordFlowTangentTransport P hω x z.2).symm.trans (partialChartFrame N.chart x hx)
  have he' : F (N.chart.symm q) (N.chart.map_target (N.chart.map_source hy)) = F y hy := by
    congr 1
  change N.toModel hω S z ((S.frame 0 z : E ≃L[ℝ] E) v) =
    F (N.chart.symm q) (N.chart.map_target (N.chart.map_source hy)) v
  rw [he',centre_frame S hz]
  unfold toModel
  rw [N.frame hω S hz (mem_ball_self S.radius_pos) hy]
  let e : E ≃L[ℝ] E := S.tube_frame z 0 (mem_ball_self S.radius_pos)
  exact congrArg (F y hy) (e.symm_apply_apply v)

theorem lower_planes (hσ : form.IsSymplectic)
    (B : BraneData I M) [B.model.Boundaryless]
    (hB : hσ.isNondegenerate.IsLagrangianEmbedding B.model B.embedding)
    (hs : B.support = L₀) (s : ℝ)
    (hm : stripMap (S.map 0) (s,0) ∈ L₀)
    (htr : ∀ v : E, S.frame 0 (s,0) v ∈ Q false s ↔
      B.TangentAt (stripMap (S.map 0) (s,0)) v)
    (hy : chordFlow P 0 0 (S.tube ((s,0),0)) ∈ N.chart.source) :
    MapsTo (N.fromModel hσ.isNondegenerate S (s,0)) (N.planes false s) (Q false s) ∧
      MapsTo (N.toModel hσ.isNondegenerate S (s,0)) (Q false s) (N.planes false s) := by
  let y := chordFlow P 0 0 (S.tube ((s,0),0))
  have hz : (s,(0 : ℝ)) ∈ Floer.closedStrip := ⟨le_rfl,zero_le_one⟩
  have h := N.centre_transition hσ.isNondegenerate S hz hy
  have hL : N.chart y ∈ N.low := by
    apply (N.lower.apply_mem_iff hy).2
    rw [chordFlow_self]
    rwa [centre_value] at hm
  let G := N.toModel hσ.isNondegenerate S (s,0)
  have he (v : E) : G v ∈ N.planes false s ↔ v ∈ Q false s := by
    obtain ⟨w,rfl⟩ := (S.frame 0 (s,0)).surjective v
    have hc := chordFlowChartTubeFrame_lower_mem_tangentAt P hσ B N.chart N.low
      hB.isSmoothEmbedding (by rw [hs]; exact N.lower) (N.chart.map_source hy) hL w
    unfold G
    rw [h.2,htr]
    exact hc.trans (congrArg (fun x : M ↦ B.TangentAt x (show E from w)) h.1).to_iff
  refine ⟨fun v hv ↦ (he _).1 ?_,fun v hv ↦ (he v).2 hv⟩
  exact ((N.invertible hσ.isNondegenerate S hz hy).self_apply_inverse v).symm ▸ hv


theorem upper_planes (hσ : form.IsSymplectic)
    (B : BraneData I M) [B.model.Boundaryless]
    (hB : hσ.isNondegenerate.IsLagrangianEmbedding B.model B.embedding)
    (hs : B.support = L₁) (s : ℝ)
    (hm : stripMap (S.map 0) (s,1) ∈ L₁)
    (htr : ∀ v : E, S.frame 0 (s,1) v ∈ Q true s ↔
      B.TangentAt (stripMap (S.map 0) (s,1)) v)
    (hy : chordFlow P 1 0 (S.tube ((s,1),0)) ∈ N.chart.source) :
    MapsTo (N.fromModel hσ.isNondegenerate S (s,1)) (N.planes true s) (Q true s) ∧
      MapsTo (N.toModel hσ.isNondegenerate S (s,1)) (Q true s) (N.planes true s) := by
  let y := chordFlow P 1 0 (S.tube ((s,1),0))
  have hz : (s,(1 : ℝ)) ∈ Floer.closedStrip := ⟨zero_le_one,le_rfl⟩
  have h := N.centre_transition hσ.isNondegenerate S hz hy
  have hL : N.chart y ∈ N.high := by
    apply (N.upper.apply_mem_iff hy).2
    change chordFlow P 0 1 (chordFlow P 1 0 (S.tube ((s,1),0))) ∈ L₁
    rw [chordFlow_trans P hσ.isNondegenerate,chordFlow_self]
    rwa [centre_value] at hm
  let G := N.toModel hσ.isNondegenerate S (s,1)
  have he (v : E) : G v ∈ N.planes true s ↔ v ∈ Q true s := by
    obtain ⟨w,rfl⟩ := (S.frame 0 (s,1)).surjective v
    have hc := chordFlowChartTubeFrame_upper_mem_tangentAt P hσ B N.chart N.high
      hB (by rw [hs]; exact N.upper) (N.chart.map_source hy) hL w
    unfold G
    rw [h.2,htr]
    exact hc.trans (congrArg (fun x : M ↦ B.TangentAt x (show E from w)) h.1).to_iff
  refine ⟨fun v hv ↦ (he _).1 ?_,fun v hv ↦ (he v).2 hv⟩
  exact ((N.invertible hσ.isNondegenerate S hz hy).self_apply_inverse v).symm ▸ hv

end MiddleChart

end JainFirst.Unconditional.CompactCompositionInverse
