module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection

/-! The vertical derivative of the original retained lower tube at its zero
maps the exact old trace plane onto the tangent to the physical lower brane.
No arbitrary comparison chart or moving-fibre identification is used. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M}
  {centre : C(ChordInterval × ChordInterval, M)} {δ : ℝ}
  (Q : RetainedNativeDiscSection A x lower upper centre δ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The frozen fibre itself: do not replace the completed Q with a new tube. -/
def lowerCompactFibre (r : ℝ) (a : E) : M :=
  Q.tube.compactTube ((stripParameter r,chordStart),a)

private theorem lowerCompactFibre_eq_tube (r : ℝ) :
    Q.lowerCompactFibre r = fun a : E ↦ Q.tube.tube ((r,0),a) := by
  funext a
  change Q.tube.compactTube ((stripParameter r,chordStart),a) = _
  rw [← show chordParameter (0 : ℝ) = chordStart from projIcc_left zero_le_one]
  exact Q.tube.compactTube_pullback (r,0) a

private theorem lowerCompactFibre_zero_eq (r : ℝ) :
    Q.lowerCompactFibre r 0 = stripMap (Q.chart.map 0) (r,0) := by
  change Q.tube.compactTube ((stripParameter r,chordStart),0) =
    Q.chart.map 0 (stripParameter r,chordParameter 0)
  rw [← Q.tube.map_zero, Q.map_eq,
    show chordParameter (0 : ℝ) = chordStart from projIcc_left zero_le_one]

/-- Every original vertical vector is read in its original frame, not
just at a spectrally selected subspace or at a different disc centre. -/
theorem lowerCompactFibre_mfderiv_zero (r : ℝ) (a : E) :
    mfderiv 𝓘(ℝ,E) I (Q.lowerCompactFibre r) 0 a =
      (Q.chart.frame 0 (r,0)).symm a := by
  let w : ℝ × ℝ := (r,0)
  have hw : w ∈ Floer.closedStrip := by simp [w,Floer.closedStrip]
  let e : E := Q.tube.value 0 ⟨w,hw⟩
  have he : e = 0 := by
    change Q.tube.value 0 ⟨w,hw⟩ = 0
    rw [map_zero]
    rfl
  have hball : e ∈ ball (0 : E) Q.tube.radius := Q.tube.value_ball Q.tube.zero_mem_region _
  have hframe : (Q.tube.frame 0 w : E ≃L[ℝ] E) = Q.tube.tube_frame w e hball :=
    Q.tube.frame_eq_tubeFrame Q.tube.zero_mem_region hw
  have hchart : (Q.tube.frame 0 w : E ≃L[ℝ] E) = Q.chart.frame 0 w := by
    ext z
    exact Q.frame_eq 0 w z
  have hD : (Q.chart.frame 0 w).symm a =
      mfderiv 𝓘(ℝ,E) I (fun z : E ↦ Q.tube.tube (w,z)) e a :=
    (congrArg (fun L : E ≃L[ℝ] E ↦ L.symm a) (hchart.symm.trans hframe)).trans
      (Q.tube.tube_frame_symm w e hball a)
  rw [he] at hD
  rw [Q.lowerCompactFibre_eq_tube r]
  exact hD.symm

/-- This is an iff on the original lower plane. In particular the
normalizing derivative can use its genuine image, not a dimension bound
on an unspecified tangent space. -/
theorem lowerCompactFibre_mfderiv_mem_tangent_iff (r : ℝ) (a : E) :
    lower.TangentAt (Q.lowerCompactFibre r 0)
      (mfderiv 𝓘(ℝ,E) I (Q.lowerCompactFibre r) 0 a) ↔
        a ∈ Q.chart.planes false r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hLower,_⟩ := Q.realized
  have hv := hLower 0 Q.zero_core r ((Q.chart.frame 0 (r,0)).symm a)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hv
  have he := Q.lowerCompactFibre_zero_eq r
  have hd := Q.lowerCompactFibre_mfderiv_zero r a
  change lower.TangentAt (Q.lowerCompactFibre r 0)
    (show E from mfderiv 𝓘(ℝ,E) I (Q.lowerCompactFibre r) 0 a) ↔ _
  rw [hd]
  exact (congrArg (fun y : M ↦ lower.TangentAt y
    (show E from (Q.chart.frame 0 (r,0)).symm a)) he).to_iff.trans hv.symm

end JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection.lowerCompactFibre_mfderiv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection.lowerCompactFibre_mfderiv_zero

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection.lowerCompactFibre_mfderiv_mem_tangent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSection.lowerCompactFibre_mfderiv_mem_tangent_iff
