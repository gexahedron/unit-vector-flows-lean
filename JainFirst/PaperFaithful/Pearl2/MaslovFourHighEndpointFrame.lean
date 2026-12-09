module

public import JainFirst.PaperFaithful.Pearl2.TopUnaryFrames
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.TrineTopology

/-! Exact round endpoint pairings in the literal sheared trine witness. -/

public noncomputable section

open Function Matrix TauCeti WithLp

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private def trineFrameMatrix (p : TrineLevel) : Matrix (Fin 3) (Fin 3) ℝ :=
  trineHomeomorphSO3 p

def trineRoundFactor (p : TrineLevel) (i : Fin 3) : Fin 3 → ℝ :=
  ![ofLp (p.val.1 : Vec3), ofLp (p.val.2.1 : Vec3), ofLp (p.val.2.2 : Vec3)] i

private theorem frame_col_zero (p : TrineLevel) :
    (trineFrameMatrix p).col 0 = trineRoundFactor p 0 := by
  ext k
  simp [trineFrameMatrix, trineRoundFactor, coe_trineHomeomorphSO3_apply,
    Matrix.SpecialOrthogonalGroup.ofFrame_apply]

private theorem frame_col_one (p : TrineLevel) :
    (trineFrameMatrix p).col 1 = (Real.sqrt 3)⁻¹ • (trineRoundFactor p 0 + (2 : ℝ) • trineRoundFactor p 1) := by
  ext k
  simp [trineFrameMatrix, trineRoundFactor, coe_trineHomeomorphSO3_apply,
    Matrix.SpecialOrthogonalGroup.ofFrame_apply, ofLp_smul, ofLp_add, mul_add]

private theorem trineRoundFactor_one (p : TrineLevel) :
    trineRoundFactor p 1 = (-(1 / 2) : ℝ) • (trineFrameMatrix p).col 0 +
      (Real.sqrt 3 / 2) • (trineFrameMatrix p).col 1 := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  rw [frame_col_zero, frame_col_one]
  ext k
  simp [smul_eq_mul]
  field_simp
  ring

private theorem trineRoundFactor_two (p : TrineLevel) :
    trineRoundFactor p 2 = -(trineRoundFactor p 0 + trineRoundFactor p 1) := by
  have h := congrArg (ofLp (p := 2)) (trineSum p)
  rw [ofLp_add, ofLp_add, ofLp_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem minimum_frame : trineFrameMatrix (trineShearMorsePoint 0) = 1 := by
  rw [trineFrameMatrix, trineShearMorsePoint_zero]
  change ((trineHomeomorphSO3 (trineHomeomorphSO3.symm 1)) : Matrix (Fin 3) (Fin 3) ℝ) = 1
  rw [Homeomorph.apply_symm_apply]
  rfl

private theorem minimum_round_factors (i : Fin 3) :
    trineRoundFactor (trineShearMorsePoint 0) i =
      ![![1, 0, 0], ![-(1 / 2), Real.sqrt 3 / 2, 0], ![-(1 / 2), -(Real.sqrt 3 / 2), 0]] i := by
  fin_cases i
  · change trineRoundFactor (trineShearMorsePoint 0) 0 = ![1, 0, 0]
    rw [← frame_col_zero, minimum_frame]
    ext k
    fin_cases k <;> simp
  · change trineRoundFactor (trineShearMorsePoint 0) 1 = ![-(1 / 2), Real.sqrt 3 / 2, 0]
    rw [trineRoundFactor_one, minimum_frame]
    ext k
    fin_cases k <;> norm_num [smul_eq_mul]
  · change trineRoundFactor (trineShearMorsePoint 0) 2 = ![-(1 / 2), -(Real.sqrt 3 / 2), 0]
    rw [trineRoundFactor_two, ← frame_col_zero, trineRoundFactor_one, minimum_frame]
    ext k
    fin_cases k <;> norm_num [smul_eq_mul]

private theorem top_round_factors (i : Fin 3) :
    trineRoundFactor (trineShearMorsePoint 3) i =
      ![![0, 0, -1], ![0, -(Real.sqrt 3 / 2), 1 / 2], ![0, Real.sqrt 3 / 2, 1 / 2]] i := by
  have hT : trineFrameMatrix (trineShearMorsePoint 3) = !![0, 0, -1; 0, -1, 0; -1, 0, 0] :=
    TopUnary.topPoint_frame
  fin_cases i
  · change trineRoundFactor (trineShearMorsePoint 3) 0 = ![0, 0, -1]
    rw [← frame_col_zero, hT]
    ext k
    fin_cases k <;> rfl
  · change trineRoundFactor (trineShearMorsePoint 3) 1 = ![0, -(Real.sqrt 3 / 2), 1 / 2]
    rw [trineRoundFactor_one, hT]
    ext k
    fin_cases k <;> norm_num [smul_eq_mul]
  · change trineRoundFactor (trineShearMorsePoint 3) 2 = ![0, Real.sqrt 3 / 2, 1 / 2]
    rw [trineRoundFactor_two, ← frame_col_zero, trineRoundFactor_one, hT]
    ext k
    fin_cases k <;> norm_num [smul_eq_mul]

theorem minimum_round_factor_pairing (i j : Fin 3) (h : i ≠ j) :
    trineRoundFactor (trineShearMorsePoint 0) i ⬝ᵥ
      trineRoundFactor (trineShearMorsePoint 0) j = -(1 / 2) := by
  rw [minimum_round_factors, minimum_round_factors]
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [dotProduct, Fin.sum_univ_three]
  all_goals nlinarith

/-- The large endpoint pairing is confined to label zero. Each other label
has round inner product minus three quarters with its own endpoint. -/
theorem minimum_top_round_factor_pairing (i : Fin 3) :
    trineRoundFactor (trineShearMorsePoint 0) i ⬝ᵥ
      trineRoundFactor (trineShearMorsePoint 3) i =
      if i = 0 then 0 else -(3 / 4) := by
  rw [minimum_round_factors, top_round_factors]
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_three] <;> nlinarith

end JainFirst.PaperFaithful.Pearl2
