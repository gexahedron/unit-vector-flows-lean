module

public import JainFirst.PaperFaithful.Pearl2.HighUnaryMaslovFourSupport
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import all JainFirst.TrineHolomorphicDisc

/-! The literal Blaschke product with precisely the physical diagonal divisor. -/

public noncomputable section

open Complex Filter Metric Set TauCeti
open scoped BigOperators Topology

namespace JainFirst.TrineHolomorphicDisc

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

def diagonalBlaschke (u : TrineHolomorphicDisc) (i : Fin 3) (w : ℂ) : ℂ :=
  ∏ a ∈ (u.finite_diagonalPoints i).toFinset, blaschkeFactor a w ^ u.diagonalMultiplicity i a

theorem diagonalBlaschke_analytic (u : TrineHolomorphicDisc) (i : Fin 3) :
    AnalyticOnNhd ℂ (u.diagonalBlaschke i) (closedBall 0 1) := by
  unfold diagonalBlaschke
  exact Finset.analyticOnNhd_fun_prod _ fun z _ ↦ (analyticOnNhd_blaschkeFactor z).pow _

theorem diagonalBlaschke_norm_eq_one (u : TrineHolomorphicDisc) (i : Fin 3) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖u.diagonalBlaschke i w‖ = 1 := by
  rw [diagonalBlaschke, norm_prod]
  exact Finset.prod_eq_one fun z hz ↦ by
    have h := (u.finite_diagonalPoints i).mem_toFinset.1 hz
    rw [norm_pow, norm_blaschkeFactor_eq_one (mem_ball_zero_iff.1 h.1).le hw, one_pow]

theorem diagonalBlaschke_zero_iff (u : TrineHolomorphicDisc) (i : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    u.diagonalBlaschke i w = 0 ↔ w ∈ u.diagonalPoints i := by
  rw [diagonalBlaschke, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨z, hz, he⟩
    have hzero := (pow_eq_zero_iff'.1 he).1
    have e := (blaschkeFactor_eq_zero_iff hw).1 hzero
    exact e.2 ▸ ((u.finite_diagonalPoints i).mem_toFinset.1 hz)
  · intro hz
    have h := u.one_le_diagonalMultiplicity i hz
    refine ⟨w, (u.finite_diagonalPoints i).mem_toFinset.2 hz, ?_⟩
    rw [(blaschkeFactor_eq_zero_iff hw).2 ⟨mem_ball_zero_iff.1 hz.1, rfl⟩]
    exact zero_pow (by omega)

theorem diagonalDifference_order_eq (u : TrineHolomorphicDisc) (i : Fin 3)
    {z : ℂ} (hz : z ∈ u.diagonalPoints i) :
    analyticOrderAt (u.diagonalDifference i z) z = u.diagonalMultiplicity i z := by
  symm
  apply ENat.natCast_toNat_eq_self.2
  intro h
  have he := u.one_le_diagonalMultiplicity i hz
  rw [diagonalMultiplicity, analyticOrderNatAt, h, ENat.toNat_top] at he
  omega

/-- At each physical collision the source factor has exactly the local
intersection order of the actual holomorphic disc. -/
theorem diagonalBlaschke_order_eq (u : TrineHolomorphicDisc) (i : Fin 3)
    {z : ℂ} (hz : z ∈ u.diagonalPoints i) :
    analyticOrderAt (u.diagonalBlaschke i) z = u.diagonalMultiplicity i z := by
  classical
  let S := (u.finite_diagonalPoints i).toFinset
  let m := u.diagonalMultiplicity i z
  let rest (w : ℂ) := ∏ a ∈ S.erase z, blaschkeFactor a w ^ u.diagonalMultiplicity i a
  let f (w : ℂ) := 1 - (starRingEnd ℂ) z * w
  let d (w : ℂ) := (f w)⁻¹ ^ m * rest w
  have hzN := mem_ball_zero_iff.1 hz.1
  have hzC := ball_subset_closedBall hz.1
  have hS : z ∈ S := (u.finite_diagonalPoints i).mem_toFinset.2 hz
  have hf : AnalyticAt ℂ f z := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hfz : f z ≠ 0 := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hzN.le hzN
  have ha : AnalyticAt ℂ rest z :=
    (Finset.analyticOnNhd_fun_prod _ fun a _ ↦ (analyticOnNhd_blaschkeFactor a).pow _) z hzC
  have hRest : rest z ≠ 0 := Finset.prod_ne_zero_iff.2 (fun a ha ↦ by
    have hne : a ≠ z := (Finset.mem_erase.1 ha).1
    have hfactor : blaschkeFactor a z ≠ 0 := fun he ↦ hne ((blaschkeFactor_eq_zero_iff hzN.le).1 he).2.symm
    exact pow_ne_zero _ hfactor)
  apply (u.diagonalBlaschke_analytic i z hzC).analyticOrderAt_eq_natCast.2
  refine ⟨d, ((hf.inv hfz).pow _).mul ha, mul_ne_zero (pow_ne_zero _ (inv_ne_zero hfz)) hRest, ?_⟩
  refine Eventually.of_forall fun w ↦ ?_
  change (∏ a ∈ S, blaschkeFactor a w ^ u.diagonalMultiplicity i a) = (w - z) ^ m • d w
  rw [← Finset.mul_prod_erase _ _ hS, blaschkeFactor_of_norm_lt_one hzN]
  simp only [d, f, rest, m, smul_eq_mul, div_eq_mul_inv, mul_pow, mul_assoc]

end JainFirst.TrineHolomorphicDisc
