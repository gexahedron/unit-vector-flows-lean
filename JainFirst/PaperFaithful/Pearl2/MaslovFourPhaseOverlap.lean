module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourLinePhase
import all JainFirst.PaperFaithful.Pearl2.MaslovFourLinePhase

/-! The two physical rank-one factors force a strict endpoint overlap. -/

public noncomputable section

open Complex Function Matrix TauCeti

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

def trineHomogeneousNormSq (v : Fin 2 → ℂ) : ℝ := normSq (v 0) + normSq (v 1)

private theorem lineMass_eq_coe_normSq (v : Fin 2 → ℂ) :
    lineMass v = (trineHomogeneousNormSq v : ℂ) :=
  lineMass_eq v

private theorem trineLinePhase_pairing (x u v : Fin 2 → ℂ) (c : ℂ) :
    star u ⬝ᵥ (trineLinePhase x c *ᵥ v) =
      star u ⬝ᵥ v + (c - 1) * ((lineMass x)⁻¹ * (star x ⬝ᵥ v)) * (star u ⬝ᵥ x) := by
  rw [trineLinePhase, add_mulVec, one_mulVec, smul_mulVec, lineProjector_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

private theorem phase_pairing_same_line {u v : Fin 2 → ℂ}
    (hu : trineHomogeneousNormSq u = 1) (c : ℂ) :
    star u ⬝ᵥ (trineLinePhase u c *ᵥ v) = c * (star u ⬝ᵥ v) := by
  have hm : lineMass u = 1 := by rw [lineMass_eq_coe_normSq, hu, ofReal_one]
  have hdot : star u ⬝ᵥ u = 1 := hm
  rw [trineLinePhase_pairing, hm, hdot, inv_one, one_mul, mul_one]
  ring

private theorem phase_lineMass (u v : Fin 2 → ℂ) (c : ℂ) :
    lineMass (trineLinePhase u c *ᵥ v) =
      lineMass v + ((normSq c : ℂ) - 1) * ((lineMass u)⁻¹ * normSq (star u ⬝ᵥ v)) := by
  let F := trineLinePhase u c
  calc
    lineMass (F *ᵥ v) = (star v ᵥ* Fᴴ) ⬝ᵥ (F *ᵥ v) := by rw [lineMass, star_mulVec]
    _ = ((star v ᵥ* Fᴴ) ᵥ* F) ⬝ᵥ v := dotProduct_mulVec _ _ _
    _ = star v ⬝ᵥ ((Fᴴ * F) *ᵥ v) := by rw [vecMul_vecMul, dotProduct_mulVec]
    _ = _ := by
      rw [show Fᴴ * F = trineLinePhase u (normSq c) by
        simp only [F, trineLinePhase_conjTranspose, trineLinePhase_mul u, normSq_eq_conj_mul_self],
        trineLinePhase_pairing]
      have h : star v ⬝ᵥ u = (starRingEnd ℂ) (star u ⬝ᵥ v) := star_dotProduct v u
      rw [h]
      simp only [lineMass, normSq_eq_conj_mul_self]
      ring

private theorem phase_normSq {u v : Fin 2 → ℂ}
    (hu : trineHomogeneousNormSq u = 1) (hv : trineHomogeneousNormSq v = 1)
    (hpair : normSq (star u ⬝ᵥ v) = 1 / 4) (r : ℂ) :
    trineHomogeneousNormSq (trineLinePhase u r *ᵥ v) = (3 + normSq r) / 4 := by
  have hc := phase_lineMass u v r
  rw [lineMass_eq_coe_normSq (trineLinePhase u r *ᵥ v),
    lineMass_eq_coe_normSq u, lineMass_eq_coe_normSq v, hu, hv, hpair] at hc
  apply (ofReal_injective : Injective ((↑) : ℝ → ℂ))
  push_cast
  norm_num at hc
  rw [Matrix.mulVec_fin_two]
  linear_combination hc

private theorem unit_phase_norm_pairing (β : ℂ) (hβ : ‖β‖ = 1)
    (t : ℝ) (ht : 0 ≤ t) (hlt : t < 1 / 4) : 1 / 2 < ‖1 + (β - 1) * (t : ℂ)‖ := by
  let e : ℂ := (β - 1) * (t : ℂ)
  have hh := norm_add_le (1 + e) (-e)
  rw [show 1 + e + -e = (1 : ℂ) by ring, norm_one, norm_neg] at hh
  have hβ' := norm_sub_le β (1 : ℂ)
  rw [hβ, norm_one] at hβ'
  have he : ‖e‖ ≤ 2 * t := by
    rw [show ‖e‖ = ‖β - 1‖ * t by
      simp only [e, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht]]
    linarith only [mul_le_mul_of_nonneg_right hβ' ht]
  change 1 / 2 < ‖1 + e‖
  linarith only [hh, he, hlt]

/-- Any genuine mixed two-contact matrix product with a centre at the first
label has endpoint Hermitian overlap of that spinor strictly greater than
one half. The other source contact lies strictly inside the disc. -/
theorem trineTwoPhase_pairing_gt_half {u v : Fin 2 → ℂ}
    (hu : trineHomogeneousNormSq u = 1) (hv : trineHomogeneousNormSq v = 1)
    (hpair : normSq (star u ⬝ᵥ v) = 1 / 4)
    {r β w : ℂ} (hr : ‖r‖ < 1) (hβ : ‖β‖ = 1) (hw : ‖w‖ = 1) :
    let ξ := trineLinePhase u r *ᵥ v
    1 / 2 < ‖star u ⬝ᵥ ((trineLinePhase ξ β * trineLinePhase u w) *ᵥ u)‖ := by
  let ξ := trineLinePhase u r *ᵥ v
  change 1 / 2 < ‖star u ⬝ᵥ ((trineLinePhase ξ β * trineLinePhase u w) *ᵥ u)‖
  have hu0 : u ≠ 0 := by
    intro h
    simp [h, trineHomogeneousNormSq] at hu
  have hmξ : trineHomogeneousNormSq ξ = (3 + normSq r) / 4 :=
    phase_normSq hu hv hpair r
  have hmass_pos : 0 < trineHomogeneousNormSq ξ := by
    rw [hmξ]
    linarith only [normSq_nonneg r]
  have hξ : normSq (star u ⬝ᵥ ξ) = normSq r / 4 := by
    rw [show star u ⬝ᵥ ξ = r * (star u ⬝ᵥ v) from phase_pairing_same_line hu r,
      normSq_mul, hpair]
    ring
  let t := normSq (star u ⬝ᵥ ξ) / trineHomogeneousNormSq ξ
  have ht : 0 ≤ t := div_nonneg (normSq_nonneg _) hmass_pos.le
  have ht_lt : t < 1 / 4 := by
    change normSq (star u ⬝ᵥ ξ) / trineHomogeneousNormSq ξ < 1 / 4
    rw [div_lt_iff₀ hmass_pos, hmξ, hξ]
    have hn : normSq r < 1 := by
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg r]
    linarith only [hn]
  have hdot : star u ⬝ᵥ u = 1 := (lineMass_eq_coe_normSq u).trans (by rw [hu, ofReal_one])
  have hfinal : star u ⬝ᵥ (trineLinePhase ξ β *ᵥ u) = 1 + (β - 1) * (t : ℂ) := by
    rw [trineLinePhase_pairing, hdot, lineMass_eq_coe_normSq ξ,
      show star ξ ⬝ᵥ u = (starRingEnd ℂ) (star u ⬝ᵥ ξ) from star_dotProduct ξ u]
    change _ = 1 + (β - 1) * ((normSq (star u ⬝ᵥ ξ) / trineHomogeneousNormSq ξ : ℝ) : ℂ)
    rw [ofReal_div, normSq_eq_conj_mul_self, div_eq_mul_inv]
    ring
  rw [← mulVec_mulVec, trineLinePhase_mulVec_self hu0, mulVec_smul, dotProduct_smul,
    smul_eq_mul, norm_mul, hw, one_mul, hfinal]
  exact unit_phase_norm_pairing β hβ t ht ht_lt

end JainFirst
