module

public import JainFirst.J0ProjectiveInterpolation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector

/-! The actual rank-one matrix phase factor used to realize prescribed contacts. -/

public noncomputable section

open Complex Matrix TauCeti

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private def lineMass (v : Fin 2 → ℂ) : ℂ := star v ⬝ᵥ v

private theorem lineMass_eq (v : Fin 2 → ℂ) :
    lineMass v = ((normSq (v 0) + normSq (v 1) : ℝ) : ℂ) := by
  simp [lineMass, dotProduct, Fin.sum_univ_two, normSq_eq_conj_mul_self]

private theorem lineMass_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) : lineMass v ≠ 0 := by
  have hm : 0 < normSq (v 0) + normSq (v 1) := by
    by_cases h : v 0 = 0
    · have hn : v 1 ≠ 0 := by
        intro hn
        apply hv
        funext i
        fin_cases i
        · exact h
        · exact hn
      exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.2 hn)
    · exact add_pos_of_pos_of_nonneg (normSq_pos.2 h) (normSq_nonneg _)
  rw [lineMass_eq]
  exact_mod_cast hm.ne'

private abbrev lineProjector (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rankOneHermitianProjector v

private theorem lineProjector_mulVec (v x : Fin 2 → ℂ) :
    lineProjector v *ᵥ x = ((lineMass v)⁻¹ * (star v ⬝ᵥ x)) • v := by
  rw [rankOneHermitianProjector_mulVec, lineMass, div_eq_mul_inv, mul_comm]

private theorem lineProjector_conjTranspose (v : Fin 2 → ℂ) :
    (lineProjector v)ᴴ = lineProjector v :=
  isSelfAdjoint_rankOneHermitianProjector v

/-- The factor scales the chosen homogeneous line by the indicated complex
phase and fixes its Hermitian orthogonal line. -/
def trineLinePhase (v : Fin 2 → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + (z - 1) • lineProjector v

@[simp] theorem trineLinePhase_one (v : Fin 2 → ℂ) : trineLinePhase v 1 = 1 := by
  simp [trineLinePhase]

theorem trineLinePhase_mulVec_self {v : Fin 2 → ℂ} (hv : v ≠ 0) (z : ℂ) :
    trineLinePhase v z *ᵥ v = z • v := by
  rw [trineLinePhase, add_mulVec, one_mulVec, smul_mulVec, lineProjector_mulVec]
  change v + (z - 1) • (((lineMass v)⁻¹ * lineMass v) • v) = _
  rw [inv_mul_cancel₀ (lineMass_ne_zero hv), one_smul]
  calc
    v + (z - 1) • v = (1 + (z - 1)) • v := by rw [add_smul, one_smul]
    _ = z • v := by rw [show 1 + (z - 1) = z by ring]

theorem trineLinePhase_mul (v : Fin 2 → ℂ) (z w : ℂ) :
    trineLinePhase v z * trineLinePhase v w = trineLinePhase v (z * w) := by
  let P := lineProjector v
  change (1 + (z - 1) • P) * (1 + (w - 1) • P) = 1 + (z * w - 1) • P
  calc
    _ = (1 + (z - 1) • P) + (w - 1) • (P + (z - 1) • P) := by
      rw [mul_add, mul_one, mul_smul_comm, add_mul, one_mul, smul_mul_assoc,
        show P * P = P from isIdempotentElem_rankOneHermitianProjector v]
    _ = 1 + (z * w - 1) • P := by
      rw [show z * w - 1 = (z - 1) + ((w - 1) + (w - 1) * (z - 1)) by ring]
      simp only [add_smul, smul_add, smul_smul]
      abel

theorem trineLinePhase_conjTranspose (v : Fin 2 → ℂ) (z : ℂ) :
    (trineLinePhase v z)ᴴ = trineLinePhase v ((starRingEnd ℂ) z) := by
  simp [trineLinePhase, conjTranspose_add, conjTranspose_smul, lineProjector_conjTranspose]

theorem trineLinePhase_mem_unitaryGroup (v : Fin 2 → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    trineLinePhase v z ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  change trineLinePhase v z * (trineLinePhase v z)ᴴ = 1
  rw [trineLinePhase_conjTranspose, trineLinePhase_mul v, mul_conj, normSq_eq_norm_sq, hz]
  norm_num

theorem trineLinePhase_det {v : Fin 2 → ℂ} (hv : v ≠ 0) (z : ℂ) :
    (trineLinePhase v z).det = z := by
  let P := lineProjector v
  have hT : P.trace = 1 := trace_rankOneHermitianProjector (lineMass_ne_zero hv)
  have hD : P.det = 0 := by
    change (rankOneHermitianProjector v).det = 0
    rw [rankOneHermitianProjector_def, Matrix.det_smul, Matrix.det_vecMulVec, mul_zero]
  change (1 + (z - 1) • P).det = z
  have he : (1 + (z - 1) • P).det = 1 + (z - 1) * P.trace + (z - 1)^2 * P.det := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he, hD, hT]
  ring

theorem analyticAt_trineLinePhase (v : Fin 2 → ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (i j : Fin 2) : AnalyticAt ℂ (fun w ↦ trineLinePhase v (f w) i j) z := by
  simp only [trineLinePhase, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact analyticAt_const.add ((hf.sub analyticAt_const).mul analyticAt_const)

end JainFirst
