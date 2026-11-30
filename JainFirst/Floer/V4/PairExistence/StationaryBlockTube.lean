module

public import JainFirst.Floer.V4.PairExistence.StationaryBlockAdaptedChart
public import JainFirst.Floer.V4.PairExistence.StationaryStripFrameBounds
public import JainFirst.Native.BlockF2Boundary
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Native.BlockF2Branes
import all JainFirst.Native.BlockFTangents
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Full-state chart geometry at a stationary block corner

The geometry uses the prescribed corner frame, the actual two native branes,
and the literal growing W¹,⁴ source. The zero coordinate gives the actual
stationary map on its whole compactification.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {t : ℝ} (p : Corner t) (δ : ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "E" => CornerCoordinates
local notation "I" => vertexModel
local notation "Mb" => (Fin 3 → UnitSphere)
local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦
  ite (side = true) (upperCornerPlane p) (lowerCornerPlane p))

/-- The geometric part of the stationary V2 full-state chart, with exactly
the corner planes and center used in the block operator inverse. -/
theorem exists_block_stationaryStripTube (ht0 : t ≠ 0) (ht : t ^ 2 < 3) (hδ : 0 ≤ δ) :
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, E) Mb E ∞) (hp : p.val ∈ ψ.source)
      (T : StripValueTube I (M := Mb) δ planes),
      ∃ hball : closedBall (0 : E) T.radius ⊆ ψ.target,
      ψ p.val = 0 ∧ partialChartFrame ψ p.val hp = cornerFrame p ∧
      (∀ q : ℝ × E, T.tube q = ψ.symm q.2) ∧
      (∀ τ : ℝ, ∀ (q : E) (hq : q ∈ ball (0 : E) T.radius),
        (T.tube_frame τ q hq : E ≃L[ℝ] E) =
          partialChartFrame ψ (ψ.symm q)
            (ψ.toPartialEquiv.map_target
              (hball (ball_subset_closedBall hq)))) ∧
      (∀ b ∈ T.region, ∀ s v,
        (T.frame b (s, 0) v ∈ lowerCornerPlane p ↔
          (lowerBrane t).TangentAt (stripMap (T.map b) (s, 0)) v) ∧
        (T.frame b (s, 1) v ∈ upperCornerPlane p ↔
          upperBrane.TangentAt (stripMap (T.map b) (s, 1)) v)) ∧
      (∀ u : Floer.Strip stripData (cornerChord p) (cornerChord p),
        ¬u.Nonstationary → T.map 0 = u.map) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ b ∈ T.region, ∀ w ∈ closedStrip, ∀ v,
        ‖T.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ≤ C * ‖T.frame b w v‖ := by
  obtain ⟨ψ, hp, hzero, hframe, hlow, hupp⟩ := exists_normalized_blockCornerChart ht0 ht p
  obtain ⟨r, hr, hball⟩ := exists_chartTubeRadius ψ hp hzero
  obtain ⟨R, hR, hB⟩ := exists_growingStrip_vanishingRepresentative δ hδ planes
  let hOpen : ball (0 : E) r ⊆ ψ.target := ball_subset_closedBall.trans hball
  let T := stripValueTubeOfChordFlowChart stripData blockNondegenerate ψ hr hOpen R hR
  have hH (a : ℝ) (x : Mb) : stripData.hamiltonian (a, x) = 0 := by
    simp [stripData_hamiltonian]
  have hT (q : ℝ × E) : T.tube q = ψ.symm q.2 :=
    chordFlowChartTube_eq_of_zero stripData blockNondegenerate ψ hH q.1 q.2
  have hF (τ : ℝ) (q : E) (hq : q ∈ ball (0 : E) r) :
      (T.tube_frame τ q hq : E ≃L[ℝ] E) =
        partialChartFrame ψ (ψ.symm q) (ψ.toPartialEquiv.map_target (hOpen hq)) :=
    chordFlowChartTubeFrame_eq_of_zero stripData blockNondegenerate ψ hH τ q (hOpen hq)
  refine ⟨ψ, hp, T, hball, hzero, hframe, hT, hF, ?_, ?_, ?_⟩
  · intro b hb s v
    let _ : (lowerBrane t).model.Boundaryless := by
      change LowerModel.Boundaryless
      infer_instance
    let _ : upperBrane.model.Boundaryless := by
      change UpperModel.Boundaryless
      infer_instance
    have hside (B : BraneData I Mb) [B.model.Boundaryless]
        (hBmap : IsSmoothEmbedding B.model I ∞ B.embedding)
        (side : Bool) (Q : Submodule ℝ E) (he : Q = planes side s)
        (hImage : ψ.toOpenPartialHomeomorph.IsImage B.support Q)
        (w : ℝ × ℝ) (hw : w ∈ closedStrip) (heq : w = (s, if side then 1 else 0)) :
        (T.frame b w v ∈ Q ↔ B.TangentAt (stripMap (T.map b) w) v) := by
      let q := T.value b ⟨w, hw⟩
      have hq := T.value_ball hb ⟨w, hw⟩
      have hqQ : q ∈ Q := by
        rw [he]
        have hpoint : (⟨w, hw⟩ : ClosedStripDomain) =
            ⟨(s, if side then 1 else 0), by cases side <;> simp [closedStrip]⟩ :=
          Subtype.ext heq
        change R b ⟨w, hw⟩ ∈ planes side s
        rw [hpoint]
        exact hB b side s
      have hsupport : ψ.symm q ∈ B.support :=
        (hImage.symm_apply_mem_iff (hOpen hq)).2 hqQ
      have hpoint : stripMap (T.map b) w = ψ.symm q :=
        (T.stripMap_eq_tube hb hw).trans (hT (w.2, q))
      have hFr : (T.frame b w : E ≃L[ℝ] E) =
          partialChartFrame ψ (ψ.symm q) (ψ.toPartialEquiv.map_target (hOpen hq)) :=
        (T.frame_eq_tubeFrame hb hw).trans (hF w.2 q hq)
      have hmat := adaptedChart_frame_mem_tangentAt B hBmap ψ Q hImage
        (ψ.toPartialEquiv.map_target (hOpen hq)) hsupport (show E from v)
      exact (congrArg (fun e : E ≃L[ℝ] E ↦ e v ∈ Q) hFr).to_iff.trans
        (hmat.trans (congrArg (fun x : Mb ↦ B.TangentAt x (show E from v)) hpoint.symm).to_iff)
    constructor
    · exact hside (lowerBrane t) (lowerParam_lagrangian t).isSmoothEmbedding
        false (lowerCornerPlane p) rfl
        (by rw [lowerBrane_support]; exact hlow) (s, 0) (by simp [closedStrip]) rfl
    · exact hside upperBrane upperParam_lagrangian.isSmoothEmbedding
        true (upperCornerPlane p) rfl
        (by rw [upperBrane_support]; exact hupp) (s, 1) (by simp [closedStrip]) rfl
  · intro u hu
    rw [stationary_strip_map u hu]
    apply ContinuousMap.ext
    intro z
    rw [T.map_zero_eq_tube, hT, ContinuousMap.const_apply]
    have hp0 : ψ.symm 0 = p.val := by
      rw [← hzero]
      exact ψ.toPartialEquiv.left_inv hp
    exact hp0.trans (by rfl)
  · obtain ⟨C, hC, hnorm⟩ := exists_chordFlowChartTube_frameNormBounds
      stripData blockNondegenerate ψ hball
    refine ⟨C, hC, fun b hb w hw v ↦ ?_⟩
    let q := T.value b ⟨w, hw⟩
    have hq := T.value_ball hb ⟨w, hw⟩
    have hFr := T.frame_eq_tubeFrame hb hw
    have hnorm' := hnorm w.2 hw q (ball_subset_closedBall hq) (show E from v)
    change ‖T.frame b w v‖ ≤ C * ‖(show E from v)‖ ∧
      ‖(show E from v)‖ ≤ C * ‖T.frame b w v‖
    exact ((congrArg (fun e : E ≃L[ℝ] E ↦ ‖e v‖ ≤ C * ‖(show E from v)‖ ∧
      ‖(show E from v)‖ ≤ C * ‖e v‖) hFr).to_iff).2 hnorm'

end JainFirst.Native.Slice.Block
