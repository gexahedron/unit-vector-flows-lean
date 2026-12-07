module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessExteriorJets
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

omit [Fintype V] [DecidableEq E] in
private theorem feature_derivative_bound_of_trueJet
    {axes : Dart E → Vec3} {stage : Finset E}
    (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (m.straightened axes)) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip,
      ‖mixedStageCompatibleCoreSpatialJetAt G axes m T z‖ ≤ B) :
    ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes m T) Floer.closedStrip z‖ ≤ 2 * |B| := by
  intro z hz
  let j := mixedStageCompatibleCoreSpatialJetAt G axes m T z
  have h₀ : ‖fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes m T) Floer.closedStrip z (1,0)‖ ≤ |B| :=
    (norm_fst_le j.2).trans ((norm_snd_le j).trans ((hB z hz).trans (le_abs_self B)))
  have h₁ : ‖fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes m T) Floer.closedStrip z (0,1)‖ ≤ |B| :=
    (norm_snd_le j.2).trans ((norm_snd_le j).trans ((hB z hz).trans (le_abs_self B)))
  exact (JainFirst.Native.StripAnalysis.norm_plane_linearMap_le_directions _).trans
    ((add_le_add h₀ h₁).trans_eq (two_mul _).symm)

/-- The actual retained left exterior inverse, including the first jet
at the unchanged growing weight. No weighted-norm smallness is assumed. -/
theorem exists_retained_left_exterior_weighted_readback
    (W : RetainedFrames G φ hw u v) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ (R : NeckRay W) (w : Strip (P.data s) input output) (Ω : Set Point),
      IsOpen Ω → (∀ z ∈ Ω, z.1 ≤ -1) →
      (∀ z ∈ Floer.closedStrip ∩ Ω,
        dist (stripMap w.map z) (stripMap u.map (z+(R.val,0))) < η) →
      ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ (Floer.closedStrip ∩ Ω) ∧
        (∀ z ∈ Floer.closedStrip ∩ Ω, ‖ξ z‖ < min r W.radius ∧
          (W.restored R.val R.property).coefficientSection.tube.tube (z,ξ z) = stripMap w.map z) ∧
        (∀ j a, (a,time j) ∈ Ω → ξ (a,time j) ∈ literalPlanes W R j a) ∧
        ∃ K > (0:ℝ), ∀ (β : ℝ) z, z ∈ Floer.closedStrip ∩ Ω →
          let e : Point → (Dart E → Vec3) := fun y ↦
            sphereProductInclusion (Dart E) (stripMap w.map y) -
              sphereProductInclusion (Dart E) (stripMap u.map (y+(R.val,0)))
          ‖stripJet β ξ z‖ ≤ K * ‖stripJet β e z‖ := by
  let r₀ := min r W.radius
  have hr₀ : 0 < r₀ := lt_min hr W.radius_pos
  obtain ⟨B,hB⟩ := exists_fixedJet_bound G φ P hw s middle output u W.axes
    W.hamiltonian_eq W.left W.left_certified
  obtain ⟨η,hη,hRead⟩ := exists_ordinary_component_physical_readback_jets φ W.axes
    (MixedStageCompatibleCoreMap.ofStrip G u) W.left (by positivity : 0 ≤ 2*|B|)
    (feature_derivative_bound_of_trueJet _ _ hB) hr₀
  refine ⟨η,hη,fun R w Ω hΩ hBand hClose ↦ ?_⟩
  let Θ := cornerTwist (W.frames.transport R.val R.property)
  let align := Θ.symm.trans (leftComponentCoordinate W)
  obtain ⟨ξ,hξ,hMap,hTrace,K,hK,hJet⟩ := hRead align w (R.val) Ω hΩ hClose
  refine ⟨ξ,hξ,?_,?_,K,hK,hJet⟩
  · intro z hz
    have hb : ‖ξ z‖ < r₀ := mem_ball_zero_iff.mp (hMap z hz).1
    have hzS : z+(R.val,0) ∈ Floer.closedStrip := by
      change z.2+0 ∈ Icc (0:ℝ) 1
      simpa only [add_zero] using (show z.2 ∈ Icc (0:ℝ) 1 from hz.1)
    have hBand' : (z+(R.val,0)).1-R.val ≤ -1 := by
      simpa only [Prod.fst_add,add_sub_cancel_right] using hBand z hz.2
    have he := restoredTube_left W R (z+(R.val,0)) hzS hBand' (Θ.symm (ξ z))
    rw [add_sub_cancel_right,leftTube_component] at he
    refine ⟨hb,?_⟩
    have hm : mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
        (MixedStageCompatibleCoreMap.ofStrip G u) W.left
        ((stripParameter (z+(R.val,0)).1,chordParameter (z+(R.val,0)).2),
          (leftComponentCoordinate W) (Θ.symm (ξ z))) = stripMap w.map z := by
      simpa only [align,LinearIsometryEquiv.trans_apply,Prod.fst_add,Prod.snd_add,add_zero]
        using (hMap z hz).2
    change (W.restored R.val R.property).coefficientSection.tube.tube
      (z,Θ (Θ.symm (ξ z))) = _ at he
    rw [Θ.apply_symm_apply] at he
    exact he.trans hm
  · intro j a ha
    have hz : (a,time j) ∈ Floer.closedStrip ∩ Ω :=
      ⟨by cases j <;> simp [Floer.closedStrip],ha⟩
    have hb : ‖Θ.symm (ξ (a,time j))‖ < W.radius := by
      rw [Θ.symm.norm_map]
      exact (mem_ball_zero_iff.mp (hMap (a,time j) hz).1).trans_le (min_le_right _ _)
    have hBand' : a+R.val-R.val ≤ -1 := by
      simpa only [add_sub_cancel_right] using hBand _ ha
    have h := restored_left_trace_of_component W R j (a+R.val) hBand' (Θ.symm (ξ (a,time j))) hb
      (by simpa only [align,LinearIsometryEquiv.trans_apply] using hTrace j a ha)
    change Θ (Θ.symm (ξ (a,time j))) ∈ literalPlanes W R j (a+R.val-R.val) at h
    simpa only [Θ.apply_symm_apply,add_sub_cancel_right] using h

/-- The actual retained right exterior inverse, including the first jet
at the unchanged growing weight. No weighted-norm smallness is assumed. -/
theorem exists_retained_right_exterior_weighted_readback
    (W : RetainedFrames G φ hw u v) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ (R : NeckRay W) (w : Strip (P.data s) input output) (Ω : Set Point),
      IsOpen Ω → (∀ z ∈ Ω, 1 ≤ z.1) →
      (∀ z ∈ Floer.closedStrip ∩ Ω,
        dist (stripMap w.map z) (stripMap v.map (z+(-R.val,0))) < η) →
      ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ (Floer.closedStrip ∩ Ω) ∧
        (∀ z ∈ Floer.closedStrip ∩ Ω, ‖ξ z‖ < min r W.radius ∧
          (W.restored R.val R.property).coefficientSection.tube.tube (z,ξ z) = stripMap w.map z) ∧
        (∀ j a, (a,time j) ∈ Ω → ξ (a,time j) ∈ literalPlanes W R j a) ∧
        ∃ K > (0:ℝ), ∀ (β : ℝ) z, z ∈ Floer.closedStrip ∩ Ω →
          let e : Point → (Dart E → Vec3) := fun y ↦
            sphereProductInclusion (Dart E) (stripMap w.map y) -
              sphereProductInclusion (Dart E) (stripMap v.map (y+(-R.val,0)))
          ‖stripJet β ξ z‖ ≤ K * ‖stripJet β e z‖ := by
  let r₀ := min r W.radius
  have hr₀ : 0 < r₀ := lt_min hr W.radius_pos
  obtain ⟨B,hB⟩ := exists_fixedJet_bound G φ P hw s input middle v W.axes
    W.hamiltonian_eq W.right W.right_certified
  obtain ⟨η,hη,hRead⟩ := exists_ordinary_component_physical_readback_jets φ W.axes
    (MixedStageCompatibleCoreMap.ofStrip G v) W.right (by positivity : 0 ≤ 2*|B|)
    (feature_derivative_bound_of_trueJet _ _ hB) hr₀
  refine ⟨η,hη,fun R w Ω hΩ hBand hClose ↦ ?_⟩
  let Θ := cornerTwist (W.frames.transport R.val R.property)
  let align := Θ.symm.trans (rightComponentCoordinate W)
  obtain ⟨ξ,hξ,hMap,hTrace,K,hK,hJet⟩ := hRead align w (-R.val) Ω hΩ hClose
  refine ⟨ξ,hξ,?_,?_,K,hK,hJet⟩
  · intro z hz
    have hb : ‖ξ z‖ < r₀ := mem_ball_zero_iff.mp (hMap z hz).1
    have hzS : z+(-R.val,0) ∈ Floer.closedStrip := by
      change z.2+0 ∈ Icc (0:ℝ) 1
      simpa only [add_zero] using (show z.2 ∈ Icc (0:ℝ) 1 from hz.1)
    have hBand' : 1 ≤ (z+(-R.val,0)).1+R.val := by
      simpa only [Prod.fst_add,neg_add_cancel_right] using hBand z hz.2
    have he := restoredTube_right W R (z+(-R.val,0)) hzS hBand' (Θ.symm (ξ z))
    rw [add_sub_cancel_right,rightTube_component] at he
    refine ⟨hb,?_⟩
    have hm : mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
        (MixedStageCompatibleCoreMap.ofStrip G v) W.right
        ((stripParameter (z+(-R.val,0)).1,chordParameter (z+(-R.val,0)).2),
          (rightComponentCoordinate W) (Θ.symm (ξ z))) = stripMap w.map z := by
      simpa only [align,LinearIsometryEquiv.trans_apply,Prod.fst_add,Prod.snd_add,add_zero]
        using (hMap z hz).2
    change (W.restored R.val R.property).coefficientSection.tube.tube
      (z,Θ (Θ.symm (ξ z))) = _ at he
    rw [Θ.apply_symm_apply] at he
    exact he.trans hm
  · intro j a ha
    have hz : (a,time j) ∈ Floer.closedStrip ∩ Ω :=
      ⟨by cases j <;> simp [Floer.closedStrip],ha⟩
    have hb : ‖Θ.symm (ξ (a,time j))‖ < W.radius := by
      rw [Θ.symm.norm_map]
      exact (mem_ball_zero_iff.mp (hMap (a,time j) hz).1).trans_le (min_le_right _ _)
    have hBand' : 1 ≤ a-R.val+R.val := by simpa only [sub_add_cancel] using hBand _ ha
    have h := restored_right_trace_of_component W R j (a-R.val) hBand' (Θ.symm (ξ (a,time j))) hb
      (by simpa only [align,LinearIsometryEquiv.trans_apply,sub_eq_add_neg] using hTrace j a ha)
    change Θ (Θ.symm (ξ (a,time j))) ∈ literalPlanes W R j (a-R.val+R.val) at h
    simpa only [Θ.apply_symm_apply,sub_add_cancel] using h

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_retained_left_exterior_weighted_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_retained_left_exterior_weighted_readback

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_retained_right_exterior_weighted_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_retained_right_exterior_weighted_readback
