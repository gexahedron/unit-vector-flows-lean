module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourTwoContactDisc
public import JainFirst.PaperFaithful.Pearl2.MaslovFourContactOrder
public import JainFirst.PaperFaithful.Pearl2.MaslovFourMatchingDivisorRigidity
import all JainFirst.J0ActionFields
import all JainFirst.TrineHolomorphicDisc
import all JainFirst.PaperFaithful.Pearl2.MaslovFourHomogeneous
import all JainFirst.PaperFaithful.Pearl2.MaslovFourTwoContactLifts

/-! The actual two-contact model has exactly its displayed simple labelled divisor. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped Manifold Topology

namespace JainFirst.MixedContactData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem exists_third (a : MixedContactData) : ∃ k : Fin 3, k ≠ a.first ∧ k ≠ a.second := by
  have h (i j : Fin 3) : i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  exact h a.first a.second a.distinct

private def third (a : MixedContactData) : Fin 3 := (exists_third a).choose

private theorem third_ne_first (a : MixedContactData) : a.third ≠ a.first := (exists_third a).choose_spec.1

private theorem third_ne_second (a : MixedContactData) : a.third ≠ a.second := (exists_third a).choose_spec.2

private theorem complementary_order (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (1 + i = j ∧ 2 + i = k) ∨ (1 + i = k ∧ 2 + i = j) := by
  revert hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private theorem diagonalFactors_eq (u : TrineHolomorphicDisc) (i : Fin 3) (z : ℂ) :
    u.diagonalFactors i z = (u.sphereFactor (1 + i) z, u.sphereFactor (2 + i) z) := by
  fin_cases i <;> rfl

private theorem mem_diagonalPoints_iff_wedge_zero (a : MixedContactData)
    (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z ∈ (a.trineDisc h).diagonalPoints i ↔ trineWedge (a.lift j z) (a.lift k z) = 0 := by
  have hzd := ball_subset_closedBall hz
  have he := sphereOfHomogeneous_eq_iff (a.lift_ne_zero j hzd) (a.lift_ne_zero k hzd)
  unfold TrineHolomorphicDisc.diagonalPoints
  rw [mem_ofPred_eq, and_iff_right hz, diagonalFactors_eq, Prod.fst, Prod.snd,
    a.trineDisc_factor, a.trineDisc_factor]
  rcases complementary_order i j k hij hik hjk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rwa [h₁, h₂]
  · rwa [h₁, h₂, eq_comm]

theorem trineDisc_firstContact (a : MixedContactData)
    (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0) :
    (a.trineDisc h).diagonalPoints a.first = {0} := by
  ext z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [a.mem_diagonalPoints_iff_wedge_zero h a.distinct a.third_ne_first.symm a.third_ne_second.symm hz,
      a.wedge_second_third a.third_ne_first a.third_ne_second (ball_subset_closedBall hz),
      mul_eq_zero, or_iff_left (a.wedge_ne_zero _ _ a.third_ne_second.symm), mem_singleton_iff]
  · refine ⟨fun he ↦ (hz he.1).elim, fun he ↦ ?_⟩
    rw [mem_singleton_iff] at he
    rw [he] at hz
    exact (hz (by simp)).elim

theorem trineDisc_secondContact (a : MixedContactData)
    (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0) :
    (a.trineDisc h).diagonalPoints a.second = {(a.root : ℂ)} := by
  ext z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [a.mem_diagonalPoints_iff_wedge_zero h a.distinct.symm a.third_ne_second.symm a.third_ne_first.symm hz,
      a.wedge_first_third a.third_ne_first a.third_ne_second (ball_subset_closedBall hz),
      mul_eq_zero, or_iff_left (a.wedge_ne_zero _ _ a.third_ne_first.symm), mem_singleton_iff,
      a.phase_zero_iff (ball_subset_closedBall hz)]
  · refine ⟨fun he ↦ (hz he.1).elim, fun he ↦ ?_⟩
    rw [mem_singleton_iff] at he
    exact (hz (he ▸ mem_ball_zero_iff.2 a.root.norm_lt_one)).elim

theorem trineDisc_otherContacts (a : MixedContactData)
    (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0)
    (k : Fin 3) (hki : k ≠ a.first) (hkj : k ≠ a.second) :
    (a.trineDisc h).diagonalPoints k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro z hz
  have he := (a.mem_diagonalPoints_iff_wedge_zero h hki hkj a.distinct hz.1).1 hz
  rw [a.wedge_first_second (ball_subset_closedBall hz.1)] at he
  exact a.wedge_ne_zero _ _ a.distinct he

private theorem trineWedge_swap (u v : Fin 2 → ℂ) : trineWedge u v = -trineWedge v u := by
  unfold trineWedge
  ring

private theorem orderAt_diagonalDifference_eq (a : MixedContactData)
    (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {z : ℂ}
    (hz : z ∈ (a.trineDisc h).diagonalPoints i) :
    analyticOrderAt ((a.trineDisc h).diagonalDifference i z) z =
      analyticOrderAt (fun w ↦ trineWedge (a.lift j w) (a.lift k w)) z := by
  let j₁ := 1 + i
  let k₁ := 2 + i
  let u := a.trineDisc h
  have hzD := ball_subset_closedBall hz.1
  have he : sphereOfHomogeneous (a.lift j₁ z) = sphereOfHomogeneous (a.lift k₁ z) := by
    have he' := hz.2
    rwa [diagonalFactors_eq, Prod.fst, Prod.snd, a.trineDisc_factor, a.trineDisc_factor] at he'
  have hdiff : u.diagonalDifference i z = (fun w ↦
      chartAt ℂ (sphereOfHomogeneous (a.lift j₁ z)) (sphereOfHomogeneous (a.lift k₁ w)) -
        chartAt ℂ (sphereOfHomogeneous (a.lift j₁ z)) (sphereOfHomogeneous (a.lift j₁ w))) := by
    funext w
    unfold TrineHolomorphicDisc.diagonalDifference
    simp only [diagonalFactors_eq, u, a.trineDisc_factor, j₁, k₁]
  change analyticOrderAt (u.diagonalDifference i z) z = _
  rw [hdiff, analyticOrderAt_chartDifference_eq_wedge
    (a.analyticAt_lift j₁ hzD) (a.analyticAt_lift k₁ hzD)
    (a.lift_ne_zero j₁ hzD) (a.lift_ne_zero k₁ hzD) rfl he.symm]
  rcases complementary_order i j k hij hik hjk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · dsimp only [j₁, k₁]
    rw [h₁, h₂]
  · dsimp only [j₁, k₁]
    rw [h₁, h₂, show (fun w ↦ trineWedge (a.lift k w) (a.lift j w)) =
      -(fun w ↦ trineWedge (a.lift j w) (a.lift k w)) from
        funext fun _ ↦ trineWedge_swap _ _, analyticOrderAt_neg]

private theorem relevant_first_wedge_order (a : MixedContactData) :
    analyticOrderAt (fun w ↦ trineWedge (a.lift a.second w) (a.lift a.third w)) 0 = 1 := by
  have h : (fun w ↦ trineWedge (a.lift a.second w) (a.lift a.third w)) =ᶠ[𝓝 0]
      (fun w ↦ w * trineWedge (a.vectors a.second) (a.vectors a.third)) := by
    filter_upwards [isOpen_ball.mem_nhds (by simp : (0 : ℂ) ∈ ball 0 1)] with w hw
    exact a.wedge_second_third a.third_ne_first a.third_ne_second (ball_subset_closedBall hw)
  rw [analyticOrderAt_congr h]
  change analyticOrderAt (fun w : ℂ ↦ id w * trineWedge (a.vectors a.second) (a.vectors a.third)) 0 = 1
  rw [analyticOrderAt_fun_mul_const analyticAt_id,
    ite_eq_right (a.wedge_ne_zero _ _ a.third_ne_second.symm), analyticOrderAt_id]

private theorem phase_order_root (a : MixedContactData) : analyticOrderAt a.phase a.root = 1 := by
  have hB : (a.root : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 a.root.norm_lt_one
  have hzD := ball_subset_closedBall hB
  have hden : a.denominator a.root ≠ 0 := by
    have h1 : ‖blaschkeFactor (a.root : ℂ) 1‖ = 1 :=
      norm_blaschkeFactor_eq_one a.root.norm_lt_one.le (by simp)
    exact mul_ne_zero (norm_ne_zero_iff.1 (h1 ▸ one_ne_zero))
      (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one a.root.norm_lt_one.le a.root.norm_lt_one)
  have he : (fun w ↦ a.phase w * a.denominator w) =ᶠ[𝓝 (a.root : ℂ)] (fun w ↦ w - (a.root : ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds hB] with w hw
    exact a.centerPhase_mul_denominator (ball_subset_closedBall hw)
  have hr := analyticOrderAt_congr he
  rw [analyticOrderAt_fun_mul (a.analyticAt_phase hzD) (a.analyticAt_denominator a.root),
    (a.analyticAt_denominator a.root).analyticOrderAt_eq_zero.2 hden, add_zero] at hr
  exact hr.trans (by simpa only [id_eq] using (analyticOrderAt_id_sub_const_self (c := (a.root : ℂ))))

private theorem relevant_second_wedge_order (a : MixedContactData) :
    analyticOrderAt (fun w ↦ trineWedge (a.lift a.first w) (a.lift a.third w)) a.root = 1 := by
  have hB : (a.root : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 a.root.norm_lt_one
  have h : (fun w ↦ trineWedge (a.lift a.first w) (a.lift a.third w)) =ᶠ[𝓝 (a.root : ℂ)]
      (fun w ↦ a.phase w * trineWedge (a.vectors a.first) (a.vectors a.third)) := by
    filter_upwards [isOpen_ball.mem_nhds hB] with w hw
    exact a.wedge_first_third a.third_ne_first a.third_ne_second (ball_subset_closedBall hw)
  rw [analyticOrderAt_congr h, analyticOrderAt_fun_mul_const (a.analyticAt_phase (ball_subset_closedBall hB)),
    ite_eq_right (a.wedge_ne_zero _ _ a.third_ne_first.symm), a.phase_order_root]

theorem trineDisc_firstContact_simple (a : MixedContactData)
    (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0) :
    (a.trineDisc h).diagonalMultiplicity a.first 0 = 1 := by
  have hz : 0 ∈ (a.trineDisc h).diagonalPoints a.first := (a.trineDisc_firstContact h).symm ▸ mem_singleton 0
  unfold TrineHolomorphicDisc.diagonalMultiplicity analyticOrderNatAt
  rw [a.orderAt_diagonalDifference_eq h a.distinct a.third_ne_first.symm a.third_ne_second.symm hz,
    a.relevant_first_wedge_order]
  rfl

theorem trineDisc_secondContact_simple (a : MixedContactData)
    (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0) :
    (a.trineDisc h).diagonalMultiplicity a.second a.root = 1 := by
  have hz : (a.root : ℂ) ∈ (a.trineDisc h).diagonalPoints a.second :=
    (a.trineDisc_secondContact h).symm ▸ mem_singleton (a.root : ℂ)
  unfold TrineHolomorphicDisc.diagonalMultiplicity analyticOrderNatAt
  rw [a.orderAt_diagonalDifference_eq h a.distinct.symm a.third_ne_second.symm a.third_ne_first.symm hz,
    a.relevant_second_wedge_order]
  rfl

end JainFirst.MixedContactData
