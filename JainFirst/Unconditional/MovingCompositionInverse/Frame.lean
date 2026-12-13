module

public import JainFirst.Unconditional.MovingCompositionInverse.Axes
public import JainFirst.Floer.V4.PairExistence.StationaryBlockAdaptedChart
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.StripCore

/-! The coordinate change of the actual moving tube, including its values and inverse at both traces. -/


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

variable {Q : Bool → ℝ → Submodule ℝ E} (S : SpatialStripTube I (M := M) δ Q)

open JainFirst.Native.Slice.Block

def coordinates (q : Point × E) : E := S.coordinateTube N.chart q

def toModel (z : Point) : Endo := chartFibreFDeriv (N.coordinates S) z 0

def fromModel (z : Point) : Endo := (N.toModel S z).inverse

private theorem closed_derivative (T : SpatialStripTube I (M := M) δ Q)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {z : Point} (hz : z ∈ Floer.closedStrip) {x : E} (hx : x ∈ ball 0 T.radius)
    (hy : T.tube (z, x) ∈ ψ.source) :
    chartFibreFDeriv (T.coordinateTube ψ) z x =
      (T.coordinateTubeFibreEquiv ψ z x hx hy).toContinuousLinearMap := by
  let f := fun q : E ↦ T.tube (z, q)
  have hc : ContMDiffOn 𝓘(ℝ,E) I ∞ f (ball 0 T.radius) :=
    T.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun q hq ↦ ⟨hz,hq⟩)
  have hf : MDifferentiableAt 𝓘(ℝ, E) I f x :=
    (hc.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hψ := ψ.mdifferentiableAt (by simp) hy
  have hd : (T.tube_frame z x hx).symm.toContinuousLinearMap = mfderiv 𝓘(ℝ, E) I f x :=
    ContinuousLinearMap.ext (T.tube_frame_symm z x hx)
  have hread : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ ∘ f) x = fderiv ℝ (ψ ∘ f) x := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have h := hread.symm.trans (mfderiv_comp x hψ hf)
  erw [← partialChartFrame_toContinuousLinearMap ψ (T.tube (z, x)) hy, ← hd] at h
  exact h

theorem frame {z : Point} (hz : z ∈ Floer.closedStrip) (hy : S.tube (z,0) ∈ N.chart.source) :
    N.toModel S z = ((S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm.trans
      (partialChartFrame N.chart _ hy)).toContinuousLinearMap :=
  closed_derivative S N.chart hz (mem_ball_self S.radius_pos) hy

theorem invertible {z : Point} (hz : z ∈ Floer.closedStrip) (hy : S.tube (z,0) ∈ N.chart.source) :
    (N.toModel S z).IsInvertible := by
  rw [N.frame S hz hy]
  exact ⟨_,rfl⟩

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

theorem trace {z : Point} (hz : z ∈ Floer.closedStrip)
    (B : BraneData I M) [B.model.Boundaryless]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (L : Submodule ℝ E) (hL : N.chart.toOpenPartialHomeomorph.IsImage B.support L)
    (R : Submodule ℝ E) (hm : stripMap (S.map 0) z ∈ B.support)
    (htr : ∀ v : E, S.frame 0 z v ∈ R ↔ B.TangentAt (stripMap (S.map 0) z) v)
    (hy : S.tube (z,0) ∈ N.chart.source) :
    MapsTo (N.fromModel S z) L R ∧ MapsTo (N.toModel S z) R L := by
  have he (v : E) : N.toModel S z v ∈ L ↔ v ∈ R := by
    obtain ⟨w,rfl⟩ := (S.frame 0 z).surjective v
    rw [htr,centre_value S]
    rw [centre_value S] at hm
    rw [N.frame S hz hy]
    let F : E ≃L[ℝ] E := S.tube_frame z 0 (mem_ball_self S.radius_pos)
    change partialChartFrame N.chart _ hy (F.symm ((S.frame 0 z : E ≃L[ℝ] E) w)) ∈ L ↔ _
    rw [centre_frame S hz]
    change partialChartFrame N.chart _ hy (F.symm (F w)) ∈ L ↔ _
    rw [F.symm_apply_apply]
    exact adaptedChart_frame_mem_tangentAt B hB N.chart L hL hy hm w
  refine ⟨fun v hv ↦ (he _).1 ?_,fun v hv ↦ (he v).2 hv⟩
  exact ((N.invertible S hz hy).self_apply_inverse v).symm ▸ hv

end NeckChart

end JainFirst.Unconditional.MovingCompositionInverse
