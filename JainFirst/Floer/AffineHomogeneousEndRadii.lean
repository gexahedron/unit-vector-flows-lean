module

public import JainFirst.Floer.AffineSmoothEndRadii
public import JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.Floer.AffineSmoothEndRadii
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! Clearance-comparable affine homogeneous radii for all stable marked domains. -/

public noncomputable section

open Complex Finset Set
open scoped BigOperators ContDiff

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

private def clearanceSum (d : Domain n) (i : Fin n) : ℝ := ∑ j, inverseGapSquare d i j

private theorem clearanceSum_pos (d : Domain n) (hn : 2 ≤ n) (i : Fin n) : 0 < clearanceSum d i := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  have hgap := sub_ne_zero.mpr ((coordinate_strictMono d).injective.ne (fun h ↦ hj h.symm))
  exact (sq_pos_of_ne_zero (inv_ne_zero hgap)).trans_le
    (Finset.single_le_sum (f := inverseGapSquare d i) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j))

private def homogeneousInputRadius (d : Domain n) (i : Fin n) : ℝ := (8 * Real.sqrt (clearanceSum d i))⁻¹

private theorem homogeneousInputRadius_pos (d : Domain n) (hn : 2 ≤ n) (i : Fin n) :
    0 < homogeneousInputRadius d i := inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (clearanceSum_pos d hn i)))

private theorem homogeneousInputRadius_le_gap (d : Domain n) (hn : 2 ≤ n) {i j : Fin n} (h : i ≠ j) :
    8 * homogeneousInputRadius d i ≤ ‖(finiteCoordinate d i : ℂ) - (finiteCoordinate d j : ℂ)‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let a := finiteCoordinate d i - finiteCoordinate d j
  have ha : 0 < |a| := abs_pos.mpr (sub_ne_zero.mpr ((coordinate_strictMono d).injective.ne h))
  have hs : 0 < Real.sqrt (clearanceSum d i) := Real.sqrt_pos_of_pos (clearanceSum_pos d hn i)
  have hterm : inverseGapSquare d i j ≤ clearanceSum d i :=
    Finset.single_le_sum (f := inverseGapSquare d i) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hterm' : (|a|⁻¹) ^ 2 ≤ (Real.sqrt (clearanceSum d i)) ^ 2 := by
    rw [Real.sq_sqrt (clearanceSum_pos d hn i).le, ← abs_inv, sq_abs]
    exact hterm
  have hden : |a|⁻¹ ≤ Real.sqrt (clearanceSum d i) :=
    (sq_le_sq₀ (inv_nonneg.mpr ha.le) hs.le).mp hterm'
  rw [homogeneousInputRadius, show 8 * (8 * Real.sqrt (clearanceSum d i))⁻¹ = (Real.sqrt (clearanceSum d i))⁻¹ by
    field_simp [hs.ne']]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ha) hden

private theorem finiteCoordinate_gap_le_width (d : Domain n) (hn : 1 ≤ n) (i j : Fin n) :
    |finiteCoordinate d i - finiteCoordinate d j| ≤ inputWidth d hn := by
  rw [inputWidth_eq_coordinateWidth, coordinateWidth]
  let X := finiteCoordinate d
  let a : Fin n := ⟨0,hn⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have hLow (i : Fin n) : X a ≤ X i := (coordinate_strictMono d).monotone (Nat.zero_le i.val)
  have hHigh (i : Fin n) : X i ≤ X b := (coordinate_strictMono d).monotone (by change i.val ≤ n-1; omega)
  change |X i - X j| ≤ X b - X a
  exact abs_le.mpr ⟨by linarith only [hLow i,hHigh j], by linarith only [hLow j,hHigh i]⟩

/-- A single actual affine-homogeneous collar choice for stable domains. -/
def homogeneousAffineEndRadii (d : Domain n) (hn : 2 ≤ n) :
    AffineEndRadii d ((by decide : (1 : ℕ) ≤ 2).trans hn) where
  input := homogeneousInputRadius d
  input_pos := homogeneousInputRadius_pos d hn
  input_separated i j h := by
    have hi := homogeneousInputRadius_le_gap d hn h
    have hj := homogeneousInputRadius_le_gap d hn (fun he ↦ h he.symm)
    rw [norm_sub_rev] at hj
    linarith only [hi,hj,homogeneousInputRadius_pos d hn i,homogeneousInputRadius_pos d hn j]
  output := 2 * inputWidth d ((by decide : (1 : ℕ) ≤ 2).trans hn)
  output_wide i := by
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j,hj⟩ := exists_ne i
    let h₁ : 1 ≤ n := (by decide : (1 : ℕ) ≤ 2).trans hn
    let a : Fin n := ⟨0,h₁⟩
    have hWi := finiteCoordinate_gap_le_width d h₁ i a
    have hWj := finiteCoordinate_gap_le_width d h₁ i j
    have hR := homogeneousInputRadius_le_gap d hn (i := i) (j := j) (fun he ↦ hj he.symm)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hR ⊢
    change |finiteCoordinate d i - finiteCoordinate d a| + 2 * homogeneousInputRadius d i < 2 * inputWidth d h₁
    linarith only [hWi,hWj,hR,DomainTree.inputWidth_pos_of_stable d hn h₁]

theorem homogeneousAffineEndRadii_input (d : Domain n) (hn : 2 ≤ n) (i : Fin n) :
    (homogeneousAffineEndRadii d hn).input i =
      (8 * Real.sqrt (∑ j, ((finiteCoordinate d i - finiteCoordinate d j)⁻¹) ^ 2))⁻¹ := by
  simp only [homogeneousAffineEndRadii, homogeneousInputRadius, clearanceSum, inverseGapSquare]

theorem homogeneousAffineEndRadii_output (d : Domain n) (hn : 2 ≤ n) :
    (homogeneousAffineEndRadii d hn).output = 2 * inputWidth d ((by decide : (1 : ℕ) ≤ 2).trans hn) := by
  simp only [homogeneousAffineEndRadii]

theorem homogeneousAffineEndRadii_input_le_gap (d : Domain n) (hn : 2 ≤ n) {i j : Fin n} (h : i ≠ j) :
    8 * (homogeneousAffineEndRadii d hn).input i ≤ ‖(finiteCoordinate d i : ℂ) - (finiteCoordinate d j : ℂ)‖ :=
  homogeneousInputRadius_le_gap d hn h

/-- A common lower bound for the finite clearances gives an arity-uniform radius estimate. -/
theorem le_homogeneousAffineEndRadii_input (d : Domain n) (hn : 2 ≤ n) (i : Fin n) {L : ℝ} (hL : 0 < L)
    (hGap : ∀ j : Fin n, j ≠ i → L ≤ |finiteCoordinate d i - finiteCoordinate d j|) :
    L / (8 * Real.sqrt (n : ℝ)) ≤ (homogeneousAffineEndRadii d hn).input i := by
  have hterm (j : Fin n) : inverseGapSquare d i j ≤ L⁻¹ ^ 2 := by
    by_cases hj : j = i
    · subst j
      simpa only [inverseGapSquare, sub_self, inv_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using sq_nonneg L⁻¹
    · have h := inv_anti₀ hL (hGap j hj)
      have hsq := (sq_le_sq₀ (inv_nonneg.mpr (abs_nonneg _)) (inv_nonneg.mpr hL.le)).mpr h
      rwa [← abs_inv, sq_abs] at hsq
  have hsum : clearanceSum d i ≤ (n : ℝ) * L⁻¹ ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin n, L⁻¹ ^ 2 := Finset.sum_le_sum (fun j _ ↦ hterm j)
      _ = _ := by simp [nsmul_eq_mul]
  have hden := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hL.le)] at hden
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast (by omega : 0 < n))
  change L / (8 * Real.sqrt (n : ℝ)) ≤ (8 * Real.sqrt (clearanceSum d i))⁻¹
  rw [show L / (8 * Real.sqrt (n : ℝ)) =
    (8 * (Real.sqrt (n : ℝ) * L⁻¹))⁻¹ by field_simp [hL.ne',hr.ne']]
  exact inv_anti₀ (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (clearanceSum_pos d hn i)))
    (mul_le_mul_of_nonneg_left hden (by norm_num))

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {d : A → Domain n} {a : A}

theorem homogeneousAffineEndRadii_input_contDiffAt (hn : 2 ≤ n)
    (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) a) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun u ↦ (homogeneousAffineEndRadii (d u) hn).input i) a := by
  have hs : ContDiffAt ℝ ∞ (fun u ↦ clearanceSum (d u) i) a :=
    ContDiffAt.sum fun j _ ↦ inverseGapSquare_contDiffAt hd i j
  have hp := clearanceSum_pos (d a) hn i
  have h := (Real.contDiffAt_sqrt hp.ne').comp a hs
  exact (contDiffAt_const.mul h).inv (mul_ne_zero (by norm_num) (Real.sqrt_pos_of_pos hp).ne')

theorem homogeneousAffineEndRadii_output_contDiffAt (hn : 2 ≤ n)
    (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) a) :
    ContDiffAt ℝ ∞ (fun u ↦ (homogeneousAffineEndRadii (d u) hn).output) a := by
  simp only [homogeneousAffineEndRadii_output, inputWidth_eq_coordinateWidth]
  exact contDiffAt_const.mul (contDiffAt_coordinateWidth (contDiffAt_pi.mpr (contDiffAt_finiteCoordinate hd)) _)

end JainFirst.NativeInterface.V2.MarkedAffineSplice

