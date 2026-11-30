module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourHomogeneous
public import JainFirst.J0MarkedSourceSlice
import all JainFirst.PaperFaithful.Pearl2.MaslovFourLinePhase
import all JainFirst.J0ProjectiveInterpolation

/-! The two-factor mixed-disc model with explicit holomorphic lifts at both contacts. -/

public noncomputable section

open Complex Function Matrix Metric Set TauCeti
open scoped LinearAlgebra.Projectivization MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

structure MixedContactData where
  vectors : Fin 3 → Fin 2 → ℂ
  vector_ne_zero : ∀ i, vectors i ≠ 0
  wedge_ne_zero : ∀ i j, i ≠ j → trineWedge (vectors i) (vectors j) ≠ 0
  first : Fin 3
  second : Fin 3
  distinct : first ≠ second
  root : Complex.UnitDisc
  root_ne_zero : (root : ℂ) ≠ 0

namespace MixedContactData

def denominator (a : MixedContactData) (z : ℂ) : ℂ :=
  blaschkeFactor (a.root : ℂ) 1 * (1 - (starRingEnd ℂ) (a.root : ℂ) * z)

def phase (a : MixedContactData) (z : ℂ) : ℂ :=
  (blaschkeFactor (a.root : ℂ) 1)⁻¹ * blaschkeFactor (a.root : ℂ) z

theorem centerPhase_mul_denominator (a : MixedContactData) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : a.phase z * a.denominator z = z - a.root := by
  have hn := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.1 hz) a.root.norm_lt_one
  have hphase : ‖blaschkeFactor (a.root : ℂ) 1‖ = 1 :=
    norm_blaschkeFactor_eq_one a.root.norm_lt_one.le (by simp)
  have hc : blaschkeFactor (a.root : ℂ) 1 ≠ 0 :=
    norm_ne_zero_iff.1 (hphase ▸ one_ne_zero)
  simp only [phase, denominator]
  rw [blaschkeFactor_of_norm_lt_one a.root.norm_lt_one z]
  field_simp
  exact mul_div_cancel_right₀ _ (by simpa only [mul_comm z ((starRingEnd ℂ) (a.root : ℂ))] using hn)

theorem phase_norm_boundary (a : MixedContactData) (w : Circle) : ‖a.phase w‖ = 1 := by
  rw [phase, norm_mul, norm_inv, norm_blaschkeFactor_eq_one a.root.norm_lt_one.le (by simp),
    norm_blaschkeFactor_eq_one a.root.norm_lt_one.le w.norm_coe, inv_one, one_mul]

theorem phase_one (a : MixedContactData) : a.phase 1 = 1 := by
  have hphase : ‖blaschkeFactor (a.root : ℂ) 1‖ = 1 :=
    norm_blaschkeFactor_eq_one a.root.norm_lt_one.le (by simp)
  exact inv_mul_cancel₀ (norm_ne_zero_iff.1 (hphase ▸ one_ne_zero))

theorem phase_zero_iff (a : MixedContactData) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    a.phase z = 0 ↔ z = (a.root : ℂ) := by
  have hn := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.1 hz) a.root.norm_lt_one
  have hphase : ‖blaschkeFactor (a.root : ℂ) 1‖ = 1 :=
    norm_blaschkeFactor_eq_one a.root.norm_lt_one.le (by simp)
  have hc : blaschkeFactor (a.root : ℂ) 1 ≠ 0 :=
    norm_ne_zero_iff.1 (hphase ▸ one_ne_zero)
  rw [phase, mul_eq_zero, or_iff_right (inv_ne_zero hc),
    blaschkeFactor_of_norm_lt_one a.root.norm_lt_one z, div_eq_zero_iff, or_iff_left hn, sub_eq_zero]

def leftLine (a : MixedContactData) : Fin 2 → ℂ :=
  trineLinePhase (a.vectors a.first) a.root *ᵥ a.vectors a.second

theorem leftLine_ne_zero (a : MixedContactData) : a.leftLine ≠ 0 := by
  let R := trineLinePhase (a.vectors a.first) a.root
  have hdet : R.det ≠ 0 := by
    rw [show R.det = (a.root : ℂ) from trineLinePhase_det (a.vector_ne_zero a.first) _]
    exact a.root_ne_zero
  let G := GeneralLinearGroup.mkOfDetNeZero R hdet
  exact generalLinear_mulVec_ne_zero G (a.vector_ne_zero a.second)

def left (a : MixedContactData) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  trineLinePhase a.leftLine (a.phase z)

def right (a : MixedContactData) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  trineLinePhase (a.vectors a.first) z

def matrix (a : MixedContactData) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  a.left z * a.right z

theorem det_matrix (a : MixedContactData) (z : ℂ) :
    (a.matrix z).det = a.phase z * z := by
  rw [matrix, det_mul, left, right, trineLinePhase_det a.leftLine_ne_zero,
    trineLinePhase_det (a.vector_ne_zero a.first)]

theorem matrix_one (a : MixedContactData) : a.matrix 1 = 1 := by
  rw [matrix, left, right, phase_one, trineLinePhase_one, trineLinePhase_one, mul_one]

theorem matrix_mem_unitaryGroup (a : MixedContactData) (w : Circle) :
    a.matrix w ∈ unitaryGroup (Fin 2) ℂ :=
  mul_mem (trineLinePhase_mem_unitaryGroup a.leftLine (a.phase_norm_boundary w))
    (trineLinePhase_mem_unitaryGroup (a.vectors a.first) w.norm_coe)

private def correction (a : MixedContactData) : Fin 2 → ℂ :=
  lineProjector (a.vectors a.first) *ᵥ a.vectors a.second

/-- The lift of the omitted factor at each root uses exact algebraic division.
The other factor has the original matrix-action lift. -/
def lift (a : MixedContactData) (i : Fin 3) (z : ℂ) : Fin 2 → ℂ :=
  if i = a.first then a.left z *ᵥ a.vectors i
  else if i = a.second then a.leftLine + a.denominator z • (a.left z *ᵥ a.correction)
  else a.matrix z *ᵥ a.vectors i

private theorem right_second_eq (a : MixedContactData) (z : ℂ) :
    a.right z *ᵥ a.vectors a.second = a.leftLine + (z - (a.root : ℂ)) • a.correction := by
  simp only [right, leftLine, trineLinePhase, add_mulVec, one_mulVec, smul_mulVec, correction, add_assoc,
    ← add_smul]
  congr 1
  congr 1
  ring

/-- At all source points the first lift has cancelled its factor of the first
root. The equality is also valid at that root. -/
theorem first_lift_mul (a : MixedContactData) (z : ℂ) :
    z • a.lift a.first z = a.matrix z *ᵥ a.vectors a.first := by
  simp only [lift, ↓reduceIte, matrix, ← mulVec_mulVec, right,
    trineLinePhase_mulVec_self (a.vector_ne_zero a.first), mulVec_smul]

/-- At all physical source points the second lift has cancelled its factor of
the second root. The normalized Blaschke denominator is retained exactly. -/
theorem second_lift_mul (a : MixedContactData) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    a.phase z • a.lift a.second z = a.matrix z *ᵥ a.vectors a.second := by
  rw [lift, ite_eq_right a.distinct.symm, ite_eq_left rfl, smul_add, smul_smul,
    centerPhase_mul_denominator a hz, matrix, ← mulVec_mulVec, right_second_eq, mulVec_add,
    mulVec_smul]
  have h : a.left z *ᵥ a.leftLine = a.phase z • a.leftLine :=
    trineLinePhase_mulVec_self a.leftLine_ne_zero (a.phase z)
  rw [h]

theorem third_lift_eq (a : MixedContactData) {k : Fin 3} (hki : k ≠ a.first) (hkj : k ≠ a.second)
    (z : ℂ) : a.lift k z = a.matrix z *ᵥ a.vectors k :=
  by rw [lift, ite_eq_right hki, ite_eq_right hkj]

private theorem analyticAt_phase (a : MixedContactData) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : AnalyticAt ℂ a.phase z :=
  analyticAt_const.mul (analyticOnNhd_blaschkeFactor _ z hz)

private theorem analyticAt_denominator (a : MixedContactData) (z : ℂ) :
    AnalyticAt ℂ a.denominator z :=
  analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))

private theorem analyticAt_mulVec_const {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {z : ℂ} (hf : ∀ i j, AnalyticAt ℂ (fun w ↦ F w i j) z) (v : Fin 2 → ℂ) (i : Fin 2) :
    AnalyticAt ℂ (fun w ↦ (F w *ᵥ v) i) z := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  exact ((hf i 0).mul analyticAt_const).add ((hf i 1).mul analyticAt_const)

theorem analyticAt_lift (a : MixedContactData) (k : Fin 3) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (p : Fin 2) :
    AnalyticAt ℂ (fun w ↦ a.lift k w p) z := by
  have hL := analyticAt_trineLinePhase a.leftLine (a.analyticAt_phase hz)
  have hR := analyticAt_trineLinePhase (a.vectors a.first) (analyticAt_id (𝕜 := ℂ) (z := z))
  by_cases hk : k = a.first
  · simp only [lift, ite_eq_left hk]
    exact analyticAt_mulVec_const hL _ p
  simp only [lift, ite_eq_right hk]
  by_cases hj : k = a.second
  · simp only [ite_eq_left hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact analyticAt_const.add ((a.analyticAt_denominator z).mul (analyticAt_mulVec_const hL _ p))
  · simp only [ite_eq_right hj]
    exact analyticAt_mulVec_const (analyticAt_matrix_mul_two hL hR) _ p

end MixedContactData

end JainFirst
