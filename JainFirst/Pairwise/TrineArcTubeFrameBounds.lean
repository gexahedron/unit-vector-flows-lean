module

public import JainFirst.Pairwise.TrineArcTube
import all JainFirst.Pairwise.TrineArcTube
import JainFirst.Pairwise.TrineArcFrameBounds

/-! Uniform native norm estimates for the actual translated strip tube frame. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "E" => TrineArcFibre
local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "K" => trineArcCoordinates

variable (other negative : Bool) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 ≤ δ)

local notation "W" => StripW1p δ trineArcPlanes 4
local notation "T" => trineArcSpatialStripTube other negative ε hε δ hδ

/-- The translated tube frame and its inverse are uniformly bounded on the entire
native chart region and at every point of the closed strip. -/
theorem exists_trineArcSpatialStripTube_frameBounds :
    ∃ C : ℝ, 0 < C ∧ ∀ b : W, b ∈ (T).region → ∀ w ∈ closedStrip,
      ∀ v : TangentSpace I₃ (stripMap ((T).map b) w),
      ‖(T).frame b w v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap ((T).map b) w) v‖ ∧
      ‖tangentSpaceCastModel I₃ (stripMap ((T).map b) w) v‖ ≤ C * ‖(T).frame b w v‖ := by
  let B := trineArcAngleInterval negative ×ˢ closedBall (0 : E) (trineArcRadius other negative)
  have hB : IsCompact B :=
    (isCompact_trineArcAngleInterval negative).prod (isCompact_closedBall _ _)
  let f (p : ℝ × E) : Space := trineArcAxis p.1 + K p.2
  have hf : Continuous f := by
    have hAxis : Continuous trineArcAxis := by
      unfold trineArcAxis
      fun_prop
    exact (hAxis.comp continuous_fst).add ((K).continuous.comp continuous_snd)
  let read (p : B) : ambientDomain :=
    trineArcChartReadback other negative (f p)
      (trineArcAxis_add_mem_chart other negative p.property.1 p.property.2)
  have hread : Continuous read := (hf.comp continuous_subtype_val).subtype_mk _
  let S : Set ambientDomain := range read
  have hS : IsCompact S := by
    have : CompactSpace B := isCompact_iff_compactSpace.mp hB
    exact isCompact_range hread
  obtain ⟨C, hC, hBounds⟩ := exists_circleMap_frameNormBounds other hS
  let L := ‖(K).toContinuousLinearMap‖
  let L' := ‖(K).symm.toContinuousLinearMap‖
  let M := max 1 (max (L' * C) (C * L))
  have hM₁ : L' * C ≤ M := (le_max_left _ _).trans (le_max_right 1 _)
  have hM₂ : C * L ≤ M := (le_max_right _ _).trans (le_max_right 1 _)
  refine ⟨M, one_pos.trans_le (le_max_left 1 _), ?_⟩
  intro b hb w hw v
  let q := (stripParameter w.1, chordParameter w.2)
  let a := (T).value b ⟨w, hw⟩
  let x := trineArcTranslation negative ε hε q a
  have ha : a ∈ closedBall (0 : E) (trineArcRadius other negative) :=
    ball_subset_closedBall ((T).value_ball hb ⟨w, hw⟩)
  have hx : x ∈ (trineArcChart other negative).source :=
    trineArcTranslation_mem_chart other negative ε hε q ha
  let z := trineArcChartReadback other negative x hx
  have hz : z ∈ S := by
    let p : B := ⟨((flatArc negative ε hε q).1, a),
      flatArc_angle_mem_trineArcAngleInterval negative ε hε q, ha⟩
    refine ⟨p, Subtype.ext ?_⟩
    change trineArcAxis (flatArc negative ε hε q).1 + K a =
      trineArcTranslation negative ε hε q a
    rw [trineArcTranslation, trineArcReference_axis]
  let u := (T).frame b w v
  have hFrame : (show E from ((T).frame b w).symm u) =
      (show E from mfderiv IS I₃ (circleMap other) z (K u)) := by
    have h := congrArg (fun e : E ≃L[ℝ] E ↦ e.symm u) ((T).frame_eq_tubeFrame hb hw)
    change ((T).frame b w).symm u =
      ((trineArcFibreDerivative other negative x hx).symm).symm u at h
    rw [ContinuousLinearEquiv.symm_symm] at h
    have hD := DFunLike.congr_fun
      (trineArcChartDerivative_eq_mfderiv other negative x hx) (K u)
    have hChart := DFunLike.congr_fun (trineArcChart_mfderiv_coe other negative z) (K u)
    exact h.trans (hD.trans hChart)
  have hNative :
      ‖tangentSpaceCastModel I₃ (circleMap other z)
        (mfderiv IS I₃ (circleMap other) z (K u))‖ =
      ‖tangentSpaceCastModel I₃ (stripMap ((T).map b) w) v‖ := by
    have hv : (show E from ((T).frame b w).symm u) = (show E from v) :=
      ((T).frame b w).symm_apply_apply v
    exact congrArg norm (hFrame.symm.trans hv)
  have hAt := hBounds z hz (K u)
  rw [hNative] at hAt
  have hK : ‖K u‖ ≤ L * ‖u‖ := (K).toContinuousLinearMap.le_opNorm u
  have hK' : ‖u‖ ≤ L' * ‖K u‖ := by
    have h := (K).symm.toContinuousLinearMap.le_opNorm (K u)
    change ‖(K).symm (K u)‖ ≤ L' * ‖K u‖ at h
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  constructor
  · calc
      ‖(T).frame b w v‖ = ‖u‖ := rfl
      _ ≤ L' * ‖K u‖ := hK'
      _ ≤ L' * (C * ‖tangentSpaceCastModel I₃ (stripMap ((T).map b) w) v‖) :=
        mul_le_mul_of_nonneg_left hAt.2 (norm_nonneg _)
      _ = (L' * C) * ‖tangentSpaceCastModel I₃ (stripMap ((T).map b) w) v‖ :=
        (mul_assoc _ _ _).symm
      _ ≤ M * ‖tangentSpaceCastModel I₃ (stripMap ((T).map b) w) v‖ :=
        mul_le_mul_of_nonneg_right hM₁ (norm_nonneg _)
  · calc
      ‖tangentSpaceCastModel I₃ (stripMap ((T).map b) w) v‖ ≤ C * ‖K u‖ := hAt.1
      _ ≤ C * (L * ‖u‖) := mul_le_mul_of_nonneg_left hK hC.le
      _ = (C * L) * ‖u‖ := (mul_assoc _ _ _).symm
      _ ≤ M * ‖(T).frame b w v‖ := mul_le_mul_of_nonneg_right hM₂ (norm_nonneg _)

end JainFirst.Pairwise.TrineAmbient
