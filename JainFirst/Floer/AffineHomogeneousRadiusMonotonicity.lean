module

public import JainFirst.Floer.AffineHomogeneousEndRadii
import all JainFirst.Floer.AffineHomogeneousEndRadii
import all JainFirst.Floer.AffineSmoothEndRadii
import all JainFirst.NativeInterface.V2.AffineRawSplice

/-! Transport inequalities for homogeneous radii under embedded affine marked coordinates. -/

public noncomputable section

open Finset Set
open scoped BigOperators

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ} (d : Domain n) (e : Domain m) (hn : 2 ≤ n) (hm : 2 ≤ m)
  (f : Fin n ↪ Fin m) {a b : ℝ}

/-- Adding finite marks weakly shrinks the homogeneous input radii, after the
original radii have been rescaled by the positive affine dilation. -/
theorem homogeneousAffineEndRadii_input_le_of_affine (ha : 0 < a)
    (h : ∀ i, finiteCoordinate e (f i) = a * finiteCoordinate d i + b) (i : Fin n) :
    (homogeneousAffineEndRadii e hm).input (f i) ≤ a * (homogeneousAffineEndRadii d hn).input i := by
  have hTerm (j : Fin n) : inverseGapSquare e (f i) (f j) = a⁻¹ ^ 2 * inverseGapSquare d i j := by
    unfold inverseGapSquare
    rw [h i,h j,show a * finiteCoordinate d i + b - (a * finiteCoordinate d j + b) =
      a * (finiteCoordinate d i - finiteCoordinate d j) by ring, mul_inv_rev, mul_pow]
    exact mul_comm _ _
  have hSub : (∑ j, inverseGapSquare e (f i) (f j)) ≤ clearanceSum e (f i) := by
    simpa only [Finset.sum_map, clearanceSum] using
      (Finset.sum_le_sum_of_subset_of_nonneg
        (f := inverseGapSquare e (f i)) (Finset.subset_univ (Finset.univ.map f)) (fun j _ _ ↦ sq_nonneg _))
  have hSum : a⁻¹ ^ 2 * clearanceSum d i ≤ clearanceSum e (f i) := by
    simpa only [clearanceSum, Finset.mul_sum, hTerm] using hSub
  have hs := Real.sqrt_le_sqrt hSum
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr ha.le)] at hs
  have hD : 0 < Real.sqrt (clearanceSum d i) := Real.sqrt_pos_of_pos (clearanceSum_pos d hn i)
  have h₈ : 0 < 8 * (a⁻¹ * Real.sqrt (clearanceSum d i)) := by positivity
  have hR := inv_anti₀ h₈ (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 8))
  change (8 * Real.sqrt (clearanceSum e (f i)))⁻¹ ≤ a * (8 * Real.sqrt (clearanceSum d i))⁻¹
  rw [show a * (8 * Real.sqrt (clearanceSum d i))⁻¹ =
    (8 * (a⁻¹ * Real.sqrt (clearanceSum d i)))⁻¹ by field_simp [ha.ne',hD.ne']]
  exact hR

/-- The width of the target finite mark set dominates the scaled width of the
embedded source marks. -/
theorem inputWidth_mul_le_of_affine {hn' : 1 ≤ n} {hm' : 1 ≤ m}
    (h : ∀ i, finiteCoordinate e (f i) = a * finiteCoordinate d i + b) :
    a * inputWidth d hn' ≤ inputWidth e hm' := by
  rw [inputWidth_eq_coordinateWidth, inputWidth_eq_coordinateWidth, coordinateWidth, coordinateWidth]
  let i : Fin n := ⟨0,hn'⟩
  let j : Fin n := ⟨n-1,by omega⟩
  let lo : Fin m := ⟨0,hm'⟩
  let hi : Fin m := ⟨m-1,by omega⟩
  have hlo : finiteCoordinate e lo ≤ finiteCoordinate e (f i) := (coordinate_strictMono e).monotone (Nat.zero_le _)
  have hhi : finiteCoordinate e (f j) ≤ finiteCoordinate e hi := (coordinate_strictMono e).monotone (by
    change (f j).val ≤ m-1
    omega)
  change a * (finiteCoordinate d j - finiteCoordinate d i) ≤ finiteCoordinate e hi - finiteCoordinate e lo
  calc
    _ = finiteCoordinate e (f j) - finiteCoordinate e (f i) := by rw [h,h]; ring
    _ ≤ _ := sub_le_sub hhi hlo

/-- The homogeneous parent output size contains the scaled original exterior cutoff. -/
theorem homogeneousAffineEndRadii_output_ge_of_affine
    (h : ∀ i, finiteCoordinate e (f i) = a * finiteCoordinate d i + b) :
    a * (homogeneousAffineEndRadii d hn).output ≤ (homogeneousAffineEndRadii e hm).output := by
  rw [homogeneousAffineEndRadii_output, homogeneousAffineEndRadii_output]
  linarith only [inputWidth_mul_le_of_affine d e f h (hn' := (by decide : (1 : ℕ) ≤ 2).trans hn)
    (hm' := (by decide : (1 : ℕ) ≤ 2).trans hm)]

end JainFirst.NativeInterface.V2.MarkedAffineSplice

