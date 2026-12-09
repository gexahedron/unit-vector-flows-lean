module

public import JainFirst.Pairwise.TrineArcTube
public import JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Pairwise.TrineArcTube

/-! Native completed spatial charts at all four prescribed constant trine chords. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

/-- The two endpoint angles, in the single positive real angular branch. -/
def trineConstantAngle (input : Bool) : ℝ := endAngle false input

theorem trineConstantAngle_mem (input : Bool) :
    trineConstantAngle input ∈ trineArcAngleInterval false := by
  cases input <;> simp [trineConstantAngle, trineArcAngleInterval, endAngle, arcEnd,
    Real.pi_pos.le]

@[simp] theorem sin_trineConstantAngle (input : Bool) :
    Real.sin (trineConstantAngle input) = 0 := endAngle_sin false input

@[simp] theorem cos_trineConstantAngle (input : Bool) :
    Real.cos (trineConstantAngle input) = if input then -1 else 1 := by
  cases input <;> simp [trineConstantAngle, endAngle, arcEnd]

/-- Translation of the actual sphere chart about the selected critical chord. -/
def trineConstantTranslation (input : Bool) (v : TrineArcFibre) : Space :=
  trineArcAxis (trineConstantAngle input) + trineArcCoordinates v

theorem trineConstantTranslation_mem_chart (other input : Bool) {v : TrineArcFibre}
    (hv : v ∈ closedBall (0 : TrineArcFibre) (trineArcRadius other false)) :
    trineConstantTranslation input v ∈ (trineArcChart other false).source :=
  trineArcAxis_add_mem_chart other false (trineConstantAngle_mem input) hv

theorem trineConstantFibreDerivative_eq_mfderiv (other input : Bool) (v : TrineArcFibre)
    (hx : trineConstantTranslation input v ∈ (trineArcChart other false).source) :
    (trineArcFibreDerivative other false _ hx).toContinuousLinearMap =
      mfderiv 𝓘(ℝ, TrineArcFibre) I₃
        (fun a ↦ trineArcChart other false (trineConstantTranslation input a)) v := by
  let F : TrineArcFibre → Space := trineConstantTranslation input
  have hF : HasFDerivAt F trineArcCoordinates.toContinuousLinearMap v :=
    (trineArcCoordinates.toContinuousLinearMap.hasFDerivAt).const_add _
  have hφ := (trineArcChart other false).mdifferentiableAt (by simp) hx
  have hcomp := mfderiv_comp v hφ hF.differentiableAt.mdifferentiableAt
  change _ = mfderiv 𝓘(ℝ, TrineArcFibre) I₃
    ((trineArcChart other false : Space → TrineProduct) ∘ F) v
  rw [hcomp, mfderiv_eq_fderiv, hF.fderiv]
  apply ContinuousLinearMap.ext
  intro a
  exact DFunLike.congr_fun
    (trineArcChartDerivative_eq_mfderiv other false (F v) hx) (trineArcCoordinates a)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (other input : Bool) (δ : ℝ) (hδ : 0 ≤ δ)

/-- The literal native spatial tube at a constant critical chord. -/
def trineConstantSpatialStripTube : SpatialStripTube I₃ (M := TrineProduct) δ trineArcPlanes := by
  let R := exists_growingStrip_vanishingRepresentative δ hδ trineArcPlanes
  let f : TrineArcFibre → TrineProduct := fun v ↦
    trineArcChart other false (trineConstantTranslation input v)
  have hf : ContMDiffOn 𝓘(ℝ, TrineArcFibre) I₃ ∞ f
      (ball 0 (trineArcRadius other false)) := by
    have ht : ContDiff ℝ ∞ (trineConstantTranslation input) :=
      contDiff_const.add trineArcCoordinates.contDiff
    exact (trineArcChart other false).contMDiffOn.comp ht.contMDiff.contMDiffOn
      (fun v hv ↦ trineConstantTranslation_mem_chart other input (ball_subset_closedBall hv))
  refine
    { value := R.choose
      value_smooth := R.choose_spec.1
      radius := trineArcRadius other false
      radius_pos := trineArcRadius_pos other false
      tube := fun p ↦ f p.2
      compactTube := fun p ↦ f p.2
      compactTube_continuous := hf.continuousOn.comp continuous_snd.continuousOn
        (fun p hp ↦ hp.2)
      compactTube_pullback := fun _ _ ↦ rfl
      tube_smooth := hf.comp contDiff_snd.contMDiff.contMDiffOn (fun p hp ↦ hp.2)
      tube_injective := fun w v hv u hu he ↦ ?_
      tube_frame := fun w v hv ↦ (trineArcFibreDerivative other false _
        (trineConstantTranslation_mem_chart other input (ball_subset_closedBall hv))).symm
      tube_frame_symm := fun w v hv a ↦ ?_ }
  · have h := (trineArcChart other false).toPartialEquiv.injOn
      (trineConstantTranslation_mem_chart other input (ball_subset_closedBall hv))
      (trineConstantTranslation_mem_chart other input (ball_subset_closedBall hu)) he
    exact trineArcCoordinates.injective (add_left_cancel h)
  · exact DFunLike.congr_fun
      (trineConstantFibreDerivative_eq_mfderiv other input v
        (trineConstantTranslation_mem_chart other input (ball_subset_closedBall hv))) a

local notation "T" => trineConstantSpatialStripTube other input δ hδ

@[simp] theorem trineConstantSpatialStripTube_radius :
    (T).radius = trineArcRadius other false := rfl

@[simp] theorem trineConstantSpatialStripTube_tube_apply (w : Point) (v : TrineArcFibre) :
    (T).tube (w, v) = trineArcChart other false (trineConstantTranslation input v) := rfl

@[simp] theorem trineConstantSpatialStripTube_compactTube_apply (q : Square) (v : TrineArcFibre) :
    (T).compactTube (q, v) = trineArcChart other false (trineConstantTranslation input v) := rfl

/-- The zero section is the actual stationary strip of the prescribed native datum. -/
theorem trineConstantSpatialStripTube_map_zero (ε : ℝ) :
    (T).map 0 = (chordStationaryStrip (globalData ε) (globalArcChord other ε input)).map := by
  apply ContinuousMap.ext
  intro q
  rw [SpatialStripTube.map_zero, trineConstantSpatialStripTube_compactTube_apply]
  change trineArcChart other false
    (trineArcAxis (trineConstantAngle input) + trineArcCoordinates 0) = _
  rw [map_zero, add_zero]
  exact trineArcChart_apply_coe other false (axisPoint (trineConstantAngle input))

theorem trineConstantSpatialStripTube_value_mem_planes
    (b : StripW1p δ trineArcPlanes 4) (side : Bool) (s : ℝ) :
    (T).value b ⟨(s, if side then 1 else 0), by cases side <;> simp [closedStrip]⟩ ∈
      trineArcPlanes side s :=
  (exists_growingStrip_vanishingRepresentative δ hδ trineArcPlanes).choose_spec.2 b side s

/-- The sphere-valued map of a smooth represented point is literally the fixed chart. -/
theorem trineConstantSpatialStripTube_core_formula
    {b : StripW1p δ trineArcPlanes 4} (hb : b ∈ (T).core) (ξ : Point → TrineArcFibre)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → TrineArcFibre × TrineArcFibre × TrineArcFibre) =ᵐ[
      volume.restrict openStrip] stripJet δ ξ)
    {w : Point} (hw : w ∈ closedStrip) :
    stripMap ((T).map b) w = trineArcChart other false (trineConstantTranslation input (ξ w)) := by
  rw [(T).stripMap_eq_tube ((T).core_subset_region hb) hw,
    (T).value_smooth ξ b hξ hjet ⟨w, hw⟩, trineConstantSpatialStripTube_tube_apply]

theorem trineConstantSpatialStripTube_tube_mem_stripLabels_iff
    (side : Bool) (s : ℝ) {v : TrineArcFibre} (hv : v ∈ ball (0 : TrineArcFibre) (T).radius) :
    (T).tube ((s, if side then 1 else 0), v) ∈ stripLabels globalTrine globalEquators side ↔
      v ∈ trineArcPlanes side s := by
  let x := trineConstantTranslation input v
  have hx : x ∈ (trineArcChart other false).source :=
    trineConstantTranslation_mem_chart other input (ball_subset_closedBall hv)
  let z := trineArcChartReadback other false x hx
  have hpair : z ∈ pairDomain := (trineArcChart_readback_spec other false x hx).1
  have hz : (z : Space) = trineArcAxis (trineConstantAngle input) + trineArcCoordinates v := rfl
  have hMap : (T).tube ((s, if side then 1 else 0), v) = circleMap other z :=
    trineArcChart_apply_coe other false z
  rw [hMap]
  cases side
  · change circleMap other z ∈ globalTrine ↔ _
    rw [circleMap_trine_iff other z hpair, trineArcPlanes_false_iff, hz]
    simp [trineArcAxis]
  · change circleMap other z ∈ globalEquators ↔ _
    rw [circleMap_equators_iff other z, trineArcPlanes_true_iff, hz]
    simp [trineArcAxis]

end JainFirst.Pairwise.TrineAmbient
