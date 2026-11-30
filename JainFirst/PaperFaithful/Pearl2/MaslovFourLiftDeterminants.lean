module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourTwoContactLifts
import all JainFirst.PaperFaithful.Pearl2.MaslovFourHomogeneous
import all JainFirst.PaperFaithful.Pearl2.MaslovFourTwoContactLifts

/-! Exact labelled contact determinants and nonzero lifts across both roots. -/

public noncomputable section

open Complex Function Matrix Metric Set TauCeti
open scoped Topology

namespace JainFirst.MixedContactData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem analyticAt_liftWedge (a : MixedContactData) (i j : Fin 3) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    AnalyticAt ℂ (fun w ↦ trineWedge (a.lift i w) (a.lift j w)) z :=
  ((a.analyticAt_lift i hz 0).mul (a.analyticAt_lift j hz 1)).sub
    ((a.analyticAt_lift i hz 1).mul (a.analyticAt_lift j hz 0))

private theorem continuousOn_liftWedge (a : MixedContactData) (i j : Fin 3) :
    ContinuousOn (fun z ↦ trineWedge (a.lift i z) (a.lift j z)) (closedBall 0 1) :=
  fun _ hz ↦ (a.analyticAt_liftWedge i j hz).continuousAt.continuousWithinAt

private theorem eq_on_closed_of_off_roots (a : MixedContactData) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → z ≠ (a.root : ℂ) → f z = g z) :
    EqOn f g (closedBall 0 1) := by
  let C : Set ℂ := {0, (a.root : ℂ)}
  have he : EqOn f g (ball 0 1 \ C) := by
    intro z hz
    have hc : z ≠ 0 ∧ z ≠ (a.root : ℂ) := by simpa [C] using hz.2
    exact h z (ball_subset_closedBall hz.1) hc.1 hc.2
  apply he.of_subset_closure hf hg (sdiff_subset.trans ball_subset_closedBall)
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  apply closure_minimal _ isClosed_closure
  intro z hz
  have hd : Dense Cᶜ := by
    rw [show Cᶜ = (univ : Set ℂ) \ C from by ext w; simp]
    exact dense_univ.sdiff_finite (by simp [C])
  exact isOpen_ball.inter_closure ⟨hz, hd z⟩

/-- Independently of both cancellations, the two omitted factors never meet. -/
theorem wedge_first_second (a : MixedContactData) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    trineWedge (a.lift a.first z) (a.lift a.second z) =
      trineWedge (a.vectors a.first) (a.vectors a.second) := by
  apply a.eq_on_closed_of_off_roots (a.continuousOn_liftWedge _ _) continuousOn_const _ hz
  intro w hw h0 hroot
  have hβ : a.phase w ≠ 0 := fun he ↦ hroot ((a.phase_zero_iff hw).1 he)
  apply mul_left_cancel₀ (mul_ne_zero h0 hβ)
  calc
    _ = trineWedge (w • a.lift a.first w) (a.phase w • a.lift a.second w) := by
      rw [trineWedge_smul_left, trineWedge_smul_right]
      ring
    _ = (w * a.phase w) * trineWedge (a.vectors a.first) (a.vectors a.second) := by
      rw [a.first_lift_mul, a.second_lift_mul hw, trineWedge_mulVec, a.det_matrix, mul_comm (a.phase w) w]

/-- Between the first and third factors only the second labelled source root remains. -/
theorem wedge_first_third (a : MixedContactData) {k : Fin 3}
    (hki : k ≠ a.first) (hkj : k ≠ a.second) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    trineWedge (a.lift a.first z) (a.lift k z) =
      a.phase z * trineWedge (a.vectors a.first) (a.vectors k) := by
  have hc : ContinuousOn (fun w ↦ a.phase w * trineWedge (a.vectors a.first) (a.vectors k)) (closedBall 0 1) :=
    fun w hw ↦ ((a.analyticAt_phase hw).mul analyticAt_const).continuousAt.continuousWithinAt
  apply a.eq_on_closed_of_off_roots (a.continuousOn_liftWedge _ _) hc _ hz
  intro w _ h0 _
  apply mul_left_cancel₀ h0
  calc
    _ = trineWedge (w • a.lift a.first w) (a.lift k w) := (trineWedge_smul_left _ _ _).symm
    _ = w * (a.phase w * trineWedge (a.vectors a.first) (a.vectors k)) := by
      rw [a.first_lift_mul, a.third_lift_eq hki hkj, trineWedge_mulVec, a.det_matrix]
      ring

/-- Between the second and third factors only the first labelled source root remains. -/
theorem wedge_second_third (a : MixedContactData) {k : Fin 3}
    (hki : k ≠ a.first) (hkj : k ≠ a.second) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    trineWedge (a.lift a.second z) (a.lift k z) =
      z * trineWedge (a.vectors a.second) (a.vectors k) := by
  apply a.eq_on_closed_of_off_roots (a.continuousOn_liftWedge _ _)
    (continuousOn_id.mul continuousOn_const) _ hz
  intro w hw _ hroot
  have hβ : a.phase w ≠ 0 := fun he ↦ hroot ((a.phase_zero_iff hw).1 he)
  apply mul_left_cancel₀ hβ
  calc
    _ = trineWedge (a.phase w • a.lift a.second w) (a.lift k w) := (trineWedge_smul_left _ _ _).symm
    _ = a.phase w * (w * trineWedge (a.vectors a.second) (a.vectors k)) := by
      rw [a.second_lift_mul hw, a.third_lift_eq hki hkj, trineWedge_mulVec, a.det_matrix, mul_assoc]

theorem lift_ne_zero (a : MixedContactData) (k : Fin 3) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    a.lift k z ≠ 0 := by
  intro h
  by_cases hki : k = a.first
  · subst k
    have h' := a.wedge_first_second hz
    rw [h] at h'
    exact a.wedge_ne_zero _ _ a.distinct (by simpa [trineWedge] using h'.symm)
  by_cases hkj : k = a.second
  · subst k
    have h' := a.wedge_first_second hz
    rw [h] at h'
    exact a.wedge_ne_zero _ _ a.distinct (by simpa [trineWedge] using h'.symm)
  by_cases h0 : z = 0
  · have h' := a.wedge_first_third hki hkj hz
    rw [h] at h'
    have hβ : a.phase z ≠ 0 := fun he ↦ a.root_ne_zero (((a.phase_zero_iff hz).1 he).symm.trans h0)
    exact mul_ne_zero hβ (a.wedge_ne_zero _ _ (fun he ↦ hki he.symm)) (by simpa [trineWedge] using h'.symm)
  · have h' := a.wedge_second_third hki hkj hz
    rw [h] at h'
    exact mul_ne_zero h0 (a.wedge_ne_zero _ _ (fun he ↦ hkj he.symm)) (by simpa [trineWedge] using h'.symm)

end JainFirst.MixedContactData
