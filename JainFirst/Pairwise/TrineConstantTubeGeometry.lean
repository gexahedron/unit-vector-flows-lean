module

public import JainFirst.Pairwise.TrineArcLabels
public import JainFirst.Pairwise.TrineConstantTube
import all JainFirst.Pairwise.TrineConstantTube
import JainFirst.Pairwise.TrineArcFrameBounds

/-! The actual native tangent planes and uniform frame bounds of constant-chord tubes. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "E" => TrineArcFibre
local notation "IS" => 𝓘(ℝ, Space)
local notation "K" => trineArcCoordinates
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable (other input : Bool) (δ : ℝ) (hδ : 0 ≤ δ)

local notation "W" => StripW1p δ trineArcPlanes 4
local notation "T" => trineConstantSpatialStripTube other input δ hδ

/-- On either boundary of the actual completed strip, the tube frame reads the
embedded brane tangent as its fixed coordinate plane. -/
theorem trineConstantSpatialStripTube_frame_mem_tangentAt (side : Bool)
    (b : StripW1p δ trineArcPlanes 4) (hb : b ∈ (T).region) (s : ℝ)
    (v : TangentSpace I₃ (stripMap ((T).map b) (s, if side then 1 else 0))) :
    (T).frame b (s, if side then 1 else 0) v ∈ trineArcPlanes side s ↔
      (trineArcBrane side).TangentAt (stripMap ((T).map b) (s, if side then 1 else 0)) v := by
  let w : ℝ × ℝ := (s, if side then 1 else 0)
  have hw : w ∈ closedStrip := by cases side <;> simp [w, closedStrip]
  let a := (T).value b ⟨w, hw⟩
  have ha : a ∈ trineArcPlanes side s :=
    trineConstantSpatialStripTube_value_mem_planes other input δ hδ b side s
  have hBall : a ∈ ball (0 : TrineArcFibre) (T).radius := (T).value_ball hb ⟨w, hw⟩
  have hf : ContMDiffOn 𝓘(ℝ, TrineArcFibre) I₃ ∞ (fun z ↦ (T).tube (w, z))
      (ball 0 (T).radius) := by
    have hline : ContDiff ℝ ∞ (fun z : TrineArcFibre ↦ (w, z)) :=
      contDiff_const.prodMk contDiff_id
    exact (T).tube_smooth.comp hline.contMDiff.contMDiffOn (fun _ hz ↦ ⟨hw, hz⟩)
  have hImage : ∀ z ∈ (trineArcPlanes side s : Set TrineArcFibre) ∩ ball 0 (T).radius,
      (T).tube (w, z) ∈ stripLabels globalTrine globalEquators side := by
    intro z hz
    exact (trineConstantSpatialStripTube_tube_mem_stripLabels_iff other input δ hδ
      side s hz.2).mpr hz.1
  have hDeriv : ((T).tube_frame w a hBall).symm.toContinuousLinearMap =
      mfderiv 𝓘(ℝ, TrineArcFibre) I₃ (fun z ↦ (T).tube (w, z)) a := by
    apply ContinuousLinearMap.ext
    intro z
    exact (T).tube_frame_symm w a hBall z
  have hFibre : (T).tube_frame w a hBall (show TrineArcFibre from v) ∈ trineArcPlanes side s ↔
      (trineArcBrane side).TangentAt ((T).tube (w, a)) (show TrineArcFibre from v) := by
    simpa only [ContinuousLinearEquiv.symm_symm] using
      trineArcSpatialFiber_tangentAt side (fun z ↦ (T).tube (w, z)) (trineArcPlanes side s)
        (T).radius hf hImage (trineArcPlanes_finrank side s) ha hBall
        ((T).tube_frame w a hBall).symm hDeriv (show TrineArcFibre from v)
  have hFrame : ((T).frame b w : TrineArcFibre ≃L[ℝ] TrineArcFibre) = (T).tube_frame w a hBall :=
    (T).frame_eq_tubeFrame hb hw
  have hVal : stripMap ((T).map b) w = (T).tube (w, a) := (T).stripMap_eq_tube hb hw
  exact (congrArg (fun F : TrineArcFibre ≃L[ℝ] TrineArcFibre ↦
    F (show TrineArcFibre from v) ∈ trineArcPlanes side s) hFrame).to_iff.trans
    (hFibre.trans (congrArg (fun x : TrineProduct ↦
      (trineArcBrane side).TangentAt x (show TrineArcFibre from v)) hVal.symm).to_iff)


/-- The translated tube frame and its inverse are uniformly bounded on the entire
native chart region and at every point of the closed strip. -/
theorem exists_trineConstantSpatialStripTube_frameBounds :
    ∃ C : ℝ, 0 < C ∧ ∀ b : W, b ∈ (T).region → ∀ w ∈ closedStrip,
      ∀ v : TangentSpace I₃ (stripMap ((T).map b) w),
      ‖(T).frame b w v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap ((T).map b) w) v‖ ∧
      ‖tangentSpaceCastModel I₃ (stripMap ((T).map b) w) v‖ ≤ C * ‖(T).frame b w v‖ := by
  let B := trineArcAngleInterval false ×ˢ closedBall (0 : E) (trineArcRadius other false)
  have hB : IsCompact B :=
    (isCompact_trineArcAngleInterval false).prod (isCompact_closedBall _ _)
  let f (p : ℝ × E) : Space := trineArcAxis p.1 + K p.2
  have hf : Continuous f := by
    have hAxis : Continuous trineArcAxis := by
      unfold trineArcAxis
      fun_prop
    exact (hAxis.comp continuous_fst).add ((K).continuous.comp continuous_snd)
  let read (p : B) : ambientDomain :=
    trineArcChartReadback other false (f p)
      (trineArcAxis_add_mem_chart other false p.property.1 p.property.2)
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
  let a := (T).value b ⟨w, hw⟩
  let x := trineConstantTranslation input a
  have ha : a ∈ closedBall (0 : E) (trineArcRadius other false) :=
    ball_subset_closedBall ((T).value_ball hb ⟨w, hw⟩)
  have hx : x ∈ (trineArcChart other false).source :=
    trineConstantTranslation_mem_chart other input ha
  let z := trineArcChartReadback other false x hx
  have hz : z ∈ S := by
    let p : B := ⟨(trineConstantAngle input, a), trineConstantAngle_mem input, ha⟩
    refine ⟨p, Subtype.ext ?_⟩
    change trineArcAxis (trineConstantAngle input) + K a =
      trineConstantTranslation input a
    rfl
  let u := (T).frame b w v
  have hFrame : (show E from ((T).frame b w).symm u) =
      (show E from mfderiv IS I₃ (circleMap other) z (K u)) := by
    have h := congrArg (fun e : E ≃L[ℝ] E ↦ e.symm u) ((T).frame_eq_tubeFrame hb hw)
    change ((T).frame b w).symm u =
      ((trineArcFibreDerivative other false x hx).symm).symm u at h
    rw [ContinuousLinearEquiv.symm_symm] at h
    have hD := DFunLike.congr_fun
      (trineArcChartDerivative_eq_mfderiv other false x hx) (K u)
    have hChart := DFunLike.congr_fun (trineArcChart_mfderiv_coe other false z) (K u)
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
