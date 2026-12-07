module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessExteriorReadback
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessExteriorTraces

/-! One positive physical inverse radius for both whole exterior bands
of every sufficiently long ordinary neck. The fibre state and both
boundary planes belong to the exact original restored tube. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Point" => (ℝ × ℝ)
local notation "time" j => (ite (j = true) (1 : ℝ) 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))

/-- The left readback radius is independent of every neck length.
The state uses the original retained source and both true edge traces. -/
theorem exists_retained_left_exterior_readback
    (W : RetainedFrames G φ hw u v) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ (R : NeckRay W) (w : Strip (P.data s) input output) (Ω : Set Point),
      (∀ z ∈ Ω, z.1 ≤ -1) →
      (∀ z ∈ Floer.closedStrip ∩ Ω,
        dist (stripMap w.map z) (stripMap u.map (z+(R.val,0))) < η) →
      ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ (Floer.closedStrip ∩ Ω) ∧
        (∀ z ∈ Floer.closedStrip ∩ Ω, ‖ξ z‖ < min r W.radius ∧
          (W.restored R.val R.property).coefficientSection.tube.tube (z,ξ z) = stripMap w.map z) ∧
        (∀ j a, (a,time j) ∈ Ω → ξ (a,time j) ∈ literalPlanes W R j a) := by
  let r₀ := min r W.radius
  have hr₀ : 0 < r₀ := lt_min hr W.radius_pos
  obtain ⟨η,hη,hRead⟩ := exists_ordinary_component_physical_readback φ W.axes
    (MixedStageCompatibleCoreMap.ofStrip G u) W.left (leftComponentCoordinate W) hr₀
  refine ⟨η,hη,fun R w Ω hΩ hClose ↦ ?_⟩
  obtain ⟨x,hx,hMap,hTrace⟩ := hRead w R.val Ω hClose
  let Θ := cornerTwist (W.frames.transport R.val R.property)
  let ξ (z : Point) := Θ (x z)
  refine ⟨ξ,Θ.contDiff.comp_contDiffOn hx,?_,?_⟩
  · intro z hz
    have hb : ‖x z‖ < r₀ := mem_ball_zero_iff.mp (hMap z hz).1
    have hwz : z+(R.val,0) ∈ Floer.closedStrip := by
      change z.2+0 ∈ Icc (0:ℝ) 1
      simpa only [add_zero] using (show z.2 ∈ Icc (0:ℝ) 1 from hz.1)
    have hleft : (z+(R.val,0)).1-R.val ≤ -1 := by
      simpa only [Prod.fst_add,add_sub_cancel_right] using hΩ z hz.2
    have he := restoredTube_left W R (z+(R.val,0)) hwz hleft (x z)
    rw [add_sub_cancel_right,leftTube_component] at he
    refine ⟨?_,he.trans ?_⟩
    · simpa only [ξ,Θ.norm_map] using hb
    · simpa only [Prod.fst_add,Prod.snd_add,add_zero,MixedStageCompatibleCoreMap.ofStrip] using (hMap z hz).2
  · intro j a ha
    have hz : (a,time j) ∈ Floer.closedStrip ∩ Ω :=
      ⟨by cases j <;> simp [Floer.closedStrip],ha⟩
    have hb : ‖x (a,time j)‖ < W.radius :=
      (mem_ball_zero_iff.mp (hMap (a,time j) hz).1).trans_le (min_le_right _ _)
    have hleft : a+R.val-R.val ≤ -1 := by simpa only [add_sub_cancel_right] using hΩ _ ha
    have h := restored_left_trace_of_component W R j (a+R.val) hleft (x (a,time j)) hb (hTrace j a ha)
    simpa only [ξ,add_sub_cancel_right] using h

/-- The right exterior retains the original component bridge and frame,
with one common inverse radius before all neck lengths. -/
theorem exists_retained_right_exterior_readback
    (W : RetainedFrames G φ hw u v) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ (R : NeckRay W) (w : Strip (P.data s) input output) (Ω : Set Point),
      (∀ z ∈ Ω, 1 ≤ z.1) →
      (∀ z ∈ Floer.closedStrip ∩ Ω,
        dist (stripMap w.map z) (stripMap v.map (z+(-R.val,0))) < η) →
      ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ (Floer.closedStrip ∩ Ω) ∧
        (∀ z ∈ Floer.closedStrip ∩ Ω, ‖ξ z‖ < min r W.radius ∧
          (W.restored R.val R.property).coefficientSection.tube.tube (z,ξ z) = stripMap w.map z) ∧
        (∀ j a, (a,time j) ∈ Ω → ξ (a,time j) ∈ literalPlanes W R j a) := by
  let r₀ := min r W.radius
  have hr₀ : 0 < r₀ := lt_min hr W.radius_pos
  obtain ⟨η,hη,hRead⟩ := exists_ordinary_component_physical_readback φ W.axes
    (MixedStageCompatibleCoreMap.ofStrip G v) W.right (rightComponentCoordinate W) hr₀
  refine ⟨η,hη,fun R w Ω hΩ hClose ↦ ?_⟩
  obtain ⟨x,hx,hMap,hTrace⟩ := hRead w (-R.val) Ω hClose
  let Θ := cornerTwist (W.frames.transport R.val R.property)
  let ξ (z : Point) := Θ (x z)
  refine ⟨ξ,Θ.contDiff.comp_contDiffOn hx,?_,?_⟩
  · intro z hz
    have hb : ‖x z‖ < r₀ := mem_ball_zero_iff.mp (hMap z hz).1
    have hwz : z+(-R.val,0) ∈ Floer.closedStrip := by
      change z.2+0 ∈ Icc (0:ℝ) 1
      simpa only [add_zero] using (show z.2 ∈ Icc (0:ℝ) 1 from hz.1)
    have hright : 1 ≤ (z+(-R.val,0)).1+R.val := by
      simpa only [Prod.fst_add,neg_add_cancel_right] using hΩ z hz.2
    have he := restoredTube_right W R (z+(-R.val,0)) hwz hright (x z)
    rw [add_sub_cancel_right,rightTube_component] at he
    refine ⟨?_,he.trans ?_⟩
    · simpa only [ξ,Θ.norm_map] using hb
    · simpa only [Prod.fst_add,Prod.snd_add,add_zero,MixedStageCompatibleCoreMap.ofStrip] using (hMap z hz).2
  · intro j a ha
    have hz : (a,time j) ∈ Floer.closedStrip ∩ Ω :=
      ⟨by cases j <;> simp [Floer.closedStrip],ha⟩
    have hb : ‖x (a,time j)‖ < W.radius :=
      (mem_ball_zero_iff.mp (hMap (a,time j) hz).1).trans_le (min_le_right _ _)
    have hright : 1 ≤ a-R.val+R.val := by simpa only [sub_add_cancel] using hΩ _ ha
    have h := restored_right_trace_of_component W R j (a-R.val) hright (x (a,time j)) hb
      (by simpa only [sub_eq_add_neg] using hTrace j a ha)
    simpa only [ξ,sub_add_cancel] using h

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_retained_left_exterior_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_retained_left_exterior_readback

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_retained_right_exterior_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_retained_right_exterior_readback
