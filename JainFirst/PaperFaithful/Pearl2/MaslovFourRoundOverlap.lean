module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourPhaseOverlap
public import JainFirst.PaperFaithful.Pearl2.MaslovFourHomogeneous
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere
import all JainFirst.PaperFaithful.Pearl2.MaslovFourLinePhase
import all JainFirst.PaperFaithful.Pearl2.MaslovFourPhaseOverlap

/-! Exact comparison of Hermitian overlap with the actual round coordinates. -/

public noncomputable section

open Complex Function Matrix TauCeti
open scoped LinearAlgebra.Projectivization

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000

theorem trineHomogeneousNormSq_pos {v : Fin 2 → ℂ} (hv : v ≠ 0) : 0 < trineHomogeneousNormSq v := by
  have hn : trineHomogeneousNormSq v ≠ 0 := by
    intro h
    exact lineMass_ne_zero hv (by rw [lineMass_eq_coe_normSq, h, ofReal_zero])
  have hn' : 0 ≤ trineHomogeneousNormSq v := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  exact lt_of_le_of_ne hn' hn.symm

private theorem trineHomogeneousNormSq_smul (c : ℂ) (v : Fin 2 → ℂ) :
    trineHomogeneousNormSq (c • v) = normSq c * trineHomogeneousNormSq v := by
  simp only [trineHomogeneousNormSq, Pi.smul_apply, smul_eq_mul, normSq_mul, mul_add]

/-- Every point of the actual Riemann sphere has a unit homogeneous lift. -/
theorem exists_unit_homogeneous_lift (p : OnePoint ℂ) :
    ∃ v : Fin 2 → ℂ, trineHomogeneousNormSq v = 1 ∧ sphereOfHomogeneous v = p := by
  let Q := OnePoint.equivProjectivization ℂ p
  let v := Q.rep
  have hv : v ≠ 0 := Q.rep_ne_zero
  have hp : sphereOfHomogeneous v = p := by
    rw [sphereOfHomogeneous_of_ne hv, show Projectivization.mk ℂ v hv = Q from Q.mk_rep]
    exact (OnePoint.equivProjectivization ℂ).symm_apply_apply p
  let c : ℂ := ((Real.sqrt (trineHomogeneousNormSq v))⁻¹ : ℝ)
  have hpos := trineHomogeneousNormSq_pos hv
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
  refine ⟨c • v, ?_, (sphereOfHomogeneous_smul hv hc).trans hp⟩
  rw [trineHomogeneousNormSq_smul]
  change normSq (((Real.sqrt (trineHomogeneousNormSq v))⁻¹ : ℝ) : ℂ) * trineHomogeneousNormSq v = 1
  rw [normSq_ofReal, ← pow_two, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

theorem trineHomogeneousNormSq_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    trineHomogeneousNormSq (U *ᵥ v) = trineHomogeneousNormSq v := by
  apply ofReal_injective
  rw [← lineMass_eq_coe_normSq, ← lineMass_eq_coe_normSq]
  have hm : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  simp only [lineMass, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hm, vecMul_one]

private theorem trace_unitProjector_prod (u v : Fin 2 → ℂ)
    (hu : trineHomogeneousNormSq u = 1) (hv : trineHomogeneousNormSq v = 1) :
    (rankOneHermitianProjector u * rankOneHermitianProjector v).trace = normSq (star u ⬝ᵥ v) := by
  have hu' : (star u ⬝ᵥ u) = 1 := (lineMass_eq_coe_normSq u).trans (by rw [hu, ofReal_one])
  have hv' : (star v ⬝ᵥ v) = 1 := (lineMass_eq_coe_normSq v).trans (by rw [hv, ofReal_one])
  simp only [rankOneHermitianProjector_def, hu', hv', inv_one, one_smul, vecMulVec_mul_vecMulVec,
    trace_vecMulVec, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_star, dotProduct_comm v (star u), Complex.star_def, normSq_eq_conj_mul_self]
  ring

/-- The exact Bloch-sphere identity in the repository's sphere coordinates. -/
theorem normSq_pairing_eq_round_dot (u v : Fin 2 → ℂ)
    (hu : trineHomogeneousNormSq u = 1) (hv : trineHomogeneousNormSq v = 1) :
    normSq (star u ⬝ᵥ v) =
      (1 + OnePoint.sphereCoords (sphereOfHomogeneous u) ⬝ᵥ
        OnePoint.sphereCoords (sphereOfHomogeneous v)) / 2 := by
  have hu0 : u ≠ 0 := by intro h; simp [h, trineHomogeneousNormSq] at hu
  have hv0 : v ≠ 0 := by intro h; simp [h, trineHomogeneousNormSq] at hv
  have hDu : (star u ⬝ᵥ u) ≠ 0 := lineMass_ne_zero hu0
  have hDv : (star v ⬝ᵥ v) ≠ 0 := lineMass_ne_zero hv0
  let P := rankOneHermitianProjector u
  let Q := rankOneHermitianProjector v
  have hP : P.trace = 1 := trace_rankOneHermitianProjector hDu
  have hQ : Q.trace = 1 := trace_rankOneHermitianProjector hDv
  have hT : (P * Q).trace = normSq (star u ⬝ᵥ v) := trace_unitProjector_prod u v hu hv
  have htrace : ((2 * P - 1) * (2 * Q - 1)).trace = 4 * (normSq (star u ⬝ᵥ v) : ℂ) - 2 := by
    simp only [two_mul, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, trace_add, trace_sub,
      hP, hQ, hT, trace_one, Fintype.card_fin, Nat.cast_ofNat]
    ring
  have h := trace_pauli_mul_pauli (OnePoint.sphereCoords (sphereOfHomogeneous u))
    (OnePoint.sphereCoords (sphereOfHomogeneous v))
  rw [OnePoint.pauli_sphereCoords, OnePoint.pauli_sphereCoords,
    sphereOfHomogeneous_of_ne hu0, sphereOfHomogeneous_of_ne hv0,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Projectivization.hermitianProjector_mk,
    Projectivization.hermitianProjector_mk, htrace] at h
  rw [← sphereOfHomogeneous_of_ne hu0, ← sphereOfHomogeneous_of_ne hv0] at h
  apply ofReal_injective
  push_cast
  linear_combination h / 4

end JainFirst
