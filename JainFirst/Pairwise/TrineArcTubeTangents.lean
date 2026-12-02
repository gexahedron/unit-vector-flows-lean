module

public import JainFirst.Pairwise.TrineArcLabels
public import JainFirst.Pairwise.TrineArcTube

/-! The derivative frame of the actual trine strip tube on both boundary labels. -/

public noncomputable section

open Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable (other negative : Bool) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 ≤ δ)

local notation "T" => trineArcSpatialStripTube other negative ε hε δ hδ

/-- On either boundary of the actual completed strip, the tube frame reads the
embedded brane tangent as its fixed coordinate plane. -/
theorem trineArcSpatialStripTube_frame_mem_tangentAt (side : Bool)
    (b : StripW1p δ trineArcPlanes 4) (hb : b ∈ (T).region) (s : ℝ)
    (v : TangentSpace I₃ (stripMap ((T).map b) (s, if side then 1 else 0))) :
    (T).frame b (s, if side then 1 else 0) v ∈ trineArcPlanes side s ↔
      (trineArcBrane side).TangentAt (stripMap ((T).map b) (s, if side then 1 else 0)) v := by
  let w : ℝ × ℝ := (s, if side then 1 else 0)
  have hw : w ∈ closedStrip := by cases side <;> simp [w, closedStrip]
  let a := (T).value b ⟨w, hw⟩
  have ha : a ∈ trineArcPlanes side s :=
    trineArcSpatialStripTube_value_mem_planes other negative ε hε δ hδ b side s
  have hBall : a ∈ ball (0 : TrineArcFibre) (T).radius := (T).value_ball hb ⟨w, hw⟩
  have hf : ContMDiffOn 𝓘(ℝ, TrineArcFibre) I₃ ∞ (fun z ↦ (T).tube (w, z))
      (ball 0 (T).radius) := by
    have hline : ContDiff ℝ ∞ (fun z : TrineArcFibre ↦ (w, z)) :=
      contDiff_const.prodMk contDiff_id
    exact (T).tube_smooth.comp hline.contMDiff.contMDiffOn (fun _ hz ↦ ⟨hw, hz⟩)
  have hImage : ∀ z ∈ (trineArcPlanes side s : Set TrineArcFibre) ∩ ball 0 (T).radius,
      (T).tube (w, z) ∈ stripLabels globalTrine globalEquators side := by
    intro z hz
    exact (trineArcSpatialStripTube_tube_mem_stripLabels_iff other negative ε hε δ hδ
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

end JainFirst.Pairwise.TrineAmbient
