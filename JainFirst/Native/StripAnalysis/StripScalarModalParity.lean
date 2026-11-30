module

public import JainFirst.Native.StripAnalysis.StripScalarModalProfile
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import Mathlib.Algebra.Ring.Parity

/-! The signed mode count and the oriented determinant signs of the scalar end lines. -/

public noncomputable section

open Set

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

private def scalarModeCutoff (θ : ℝ) : ℤ := ⌊-θ / Real.pi⌋

private theorem scalarModeCutoff_lt {θ : ℝ} (h : ∀ k : ℤ, scalarStripModeRate k + θ ≠ 0) :
    (scalarModeCutoff θ : ℝ) < -θ / Real.pi := by
  apply Int.floor_lt_self_iff.mpr
  rintro ⟨k, hk⟩
  apply h k
  have hπ := (eq_div_iff Real.pi_ne_zero).mp hk
  rw [scalarStripModeRate, mul_comm Real.pi]
  linarith

private theorem scalarStripForwardModes_eq_Ioc (left right : ℝ)
    (hleft : ∀ k : ℤ, scalarStripModeRate k + left ≠ 0) :
    scalarStripForwardModes left right = Ioc (scalarModeCutoff right) (scalarModeCutoff left) := by
  ext k
  change (scalarStripModeRate k + left < 0 ∧ 0 < scalarStripModeRate k + right) ↔
    scalarModeCutoff right < k ∧ k ≤ scalarModeCutoff left
  have hL : scalarStripModeRate k + left < 0 ↔ (k : ℝ) < -left / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos, scalarStripModeRate]
    constructor <;> intro h <;> nlinarith [h]
  have hR : 0 < scalarStripModeRate k + right ↔ -right / Real.pi < (k : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos, scalarStripModeRate]
    constructor <;> intro h <;> nlinarith [h]
  have hK : (k : ℝ) < -left / Real.pi ↔ k ≤ scalarModeCutoff left :=
    ⟨fun h ↦ Int.le_floor.mpr h.le, fun h ↦ (Int.cast_le.mpr h).trans_lt (scalarModeCutoff_lt hleft)⟩
  have hF : scalarModeCutoff right < k ↔ -right / Real.pi < (k : ℝ) := by
    unfold scalarModeCutoff
    exact Int.floor_lt
  rw [hL, hR, hK, hF]
  exact and_comm

/-- The signed spectral count is the integer difference between the two
strict modal cutoffs. -/
theorem scalarStripModalCount_eq_floor_sub (left right : ℝ)
    (hleft : ∀ k : ℤ, scalarStripModeRate k + left ≠ 0)
    (hright : ∀ k : ℤ, scalarStripModeRate k + right ≠ 0) :
    (Nat.card (scalarStripForwardModes left right) : ℤ) -
        (Nat.card (scalarStripReverseModes left right) : ℤ) =
      ⌊-left / Real.pi⌋ - ⌊-right / Real.pi⌋ := by
  rw [scalarStripForwardModes_eq_Ioc left right hleft, scalarStripReverseModes,
    scalarStripForwardModes_eq_Ioc right left hright]
  simp only [Nat.card_eq_fintype_card]
  change ((Fintype.card (Ioc (scalarModeCutoff right) (scalarModeCutoff left)) : ℤ) -
    (Fintype.card (Ioc (scalarModeCutoff left) (scalarModeCutoff right)) : ℤ)) =
      scalarModeCutoff left - scalarModeCutoff right
  simp
  omega

private theorem sin_neg_eq_cutoff_sign (θ : ℝ) (h : ∀ k : ℤ, scalarStripModeRate k + θ ≠ 0) :
    ∃ a > (0 : ℝ), Real.sin (-θ) = (-1 : ℝ) ^ (scalarModeCutoff θ) * a := by
  let n := scalarModeCutoff θ
  let t := -θ - (n : ℝ) * Real.pi
  have h0 : 0 < t := by
    have hL := scalarModeCutoff_lt h
    rw [lt_div_iff₀ Real.pi_pos] at hL
    change (n : ℝ) * Real.pi < -θ at hL
    dsimp only [t]
    linarith
  have hπ : t < Real.pi := by
    have hU := Int.lt_floor_add_one (-θ / Real.pi)
    rw [div_lt_iff₀ Real.pi_pos] at hU
    change -θ < ((n : ℝ) + 1) * Real.pi at hU
    dsimp only [t]
    linarith
  refine ⟨Real.sin t, Real.sin_pos_of_pos_of_lt_pi h0 hπ, ?_⟩
  have he : t + (n : ℝ) * Real.pi = -θ := by dsimp only [t]; ring
  exact he ▸ Real.sin_add_int_mul_pi t n

/-- The signed scalar count is even exactly when the two oriented scalar
endpoint determinants have the same sign. -/
theorem even_scalarStripModalCount_iff_sin_mul_pos (left right : ℝ)
    (hleft : ∀ k : ℤ, scalarStripModeRate k + left ≠ 0)
    (hright : ∀ k : ℤ, scalarStripModeRate k + right ≠ 0) :
    Even ((Nat.card (scalarStripForwardModes left right) : ℤ) -
        (Nat.card (scalarStripReverseModes left right) : ℤ)) ↔
      0 < Real.sin left * Real.sin right := by
  rw [scalarStripModalCount_eq_floor_sub left right hleft hright]
  let m := scalarModeCutoff left
  let n := scalarModeCutoff right
  obtain ⟨a, ha, hA⟩ := sin_neg_eq_cutoff_sign left hleft
  obtain ⟨b, hb, hB⟩ := sin_neg_eq_cutoff_sign right hright
  have hMul : Real.sin left * Real.sin right = (-1 : ℝ) ^ (m + n) * (a * b) := by
    rw [← neg_mul_neg (Real.sin left), ← Real.sin_neg, ← Real.sin_neg, hA, hB,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    change ((-1 : ℝ) ^ m * a) * ((-1 : ℝ) ^ n * b) =
      ((-1 : ℝ) ^ m * (-1 : ℝ) ^ n) * (a * b)
    ring
  have hParity : Even (m - n) ↔ Even (m + n) := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j + n, by omega⟩
    · rintro ⟨j, hj⟩
      exact ⟨j - n, by omega⟩
  change Even (m - n) ↔ _
  rw [hMul, hParity, neg_one_zpow_eq_ite]
  by_cases h : Even (m + n)
  · simp [h, mul_pos ha hb]
  · have hab := mul_pos ha hb
    simp [h, not_lt_of_ge (neg_nonpos.mpr hab.le)]

end JainFirst.Native.StripAnalysis

