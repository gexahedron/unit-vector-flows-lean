module

public import JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! An explicit smooth choice of affine end radii on every stable marked domain. -/

public noncomputable section

open Complex Finset Set
open scoped BigOperators ContDiff

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

private def inverseGapSquare (d : Domain n) (i j : Fin n) : ℝ :=
  ((finiteCoordinate d i - finiteCoordinate d j)⁻¹) ^ 2

private def gapSum (d : Domain n) (i : Fin n) : ℝ := 1 + ∑ j, inverseGapSquare d i j

private theorem gapSum_pos (d : Domain n) (i : Fin n) : 0 < gapSum d i := by
  unfold gapSum inverseGapSquare
  positivity

private def smoothInputRadius (d : Domain n) (i : Fin n) : ℝ := (8 * Real.sqrt (gapSum d i))⁻¹

private theorem smoothInputRadius_pos (d : Domain n) (i : Fin n) : 0 < smoothInputRadius d i :=
  inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (gapSum_pos d i)))

private theorem smoothInputRadius_le_gap (d : Domain n) {i j : Fin n} (h : i ≠ j) :
    8 * smoothInputRadius d i ≤ ‖(finiteCoordinate d i : ℂ) - (finiteCoordinate d j : ℂ)‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let a := finiteCoordinate d i - finiteCoordinate d j
  have ha : 0 < |a| := abs_pos.mpr (sub_ne_zero.mpr ((coordinate_strictMono d).injective.ne h))
  have hs : 0 < Real.sqrt (gapSum d i) := Real.sqrt_pos_of_pos (gapSum_pos d i)
  have hterm : inverseGapSquare d i j ≤ gapSum d i := by
    have h1 : inverseGapSquare d i j ≤ ∑ k, inverseGapSquare d i k := by
      apply Finset.single_le_sum (f := inverseGapSquare d i) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact h1.trans (le_add_of_nonneg_left zero_le_one)
  have hterm' : (|a|⁻¹) ^ 2 ≤ (Real.sqrt (gapSum d i)) ^ 2 := by
    rw [Real.sq_sqrt (gapSum_pos d i).le, ← abs_inv, sq_abs]
    exact hterm
  have hden : |a|⁻¹ ≤ Real.sqrt (gapSum d i) :=
    (sq_le_sq₀ (inv_nonneg.mpr ha.le) hs.le).mp hterm'
  rw [smoothInputRadius, show 8 * (8 * Real.sqrt (gapSum d i))⁻¹ = (Real.sqrt (gapSum d i))⁻¹ by
    field_simp [hs.ne']]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ha) hden

private def smoothOutputRadius (d : Domain n) (hn : 1 ≤ n) : ℝ :=
  1 + ∑ i, (1 + (finiteCoordinate d i - affineOutputAnchor d hn) ^ 2 + 2 * smoothInputRadius d i)

/-- A smoothly varying choice of separated input caps and an enclosing output radius. -/
def smoothAffineEndRadii (d : Domain n) (hn : 1 ≤ n) : AffineEndRadii d hn where
  input := smoothInputRadius d
  input_pos := smoothInputRadius_pos d
  input_separated i j h := by
    have hi := smoothInputRadius_le_gap d h
    have hj := smoothInputRadius_le_gap d h.symm
    rw [norm_sub_rev] at hj
    linarith only [hi,hj,smoothInputRadius_pos d i,smoothInputRadius_pos d j]
  output := smoothOutputRadius d hn
  output_wide i := by
    let a (j : Fin n) := finiteCoordinate d j - affineOutputAnchor d hn
    have hsum : 1 + a i ^ 2 + 2 * smoothInputRadius d i ≤
        ∑ j, (1 + a j ^ 2 + 2 * smoothInputRadius d j) :=
      Finset.single_le_sum (f := fun j ↦ 1 + a j ^ 2 + 2 * smoothInputRadius d j)
        (fun j _ ↦ by positivity [smoothInputRadius_pos d j]) (Finset.mem_univ i)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    change |a i| + 2 * smoothInputRadius d i < 1 + ∑ j, (1 + a j ^ 2 + 2 * smoothInputRadius d j)
    have habs : |a i| ≤ 1 + a i ^ 2 := by
      rw [← sq_abs (a i)]
      nlinarith only [sq_nonneg (|a i| - 1 / 2)]
    linarith only [hsum,habs]

/-- The input radius is the reciprocal root sum of the squared inverse gaps.
The diagonal term is zero by the convention for real inversion. -/
theorem smoothAffineEndRadii_input (d : Domain n) (hn : 1 ≤ n) (i : Fin n) :
    (smoothAffineEndRadii d hn).input i =
      (8 * Real.sqrt (1 + ∑ j, ((finiteCoordinate d i - finiteCoordinate d j)⁻¹) ^ 2))⁻¹ := by
  simp only [smoothAffineEndRadii, smoothInputRadius, gapSum, inverseGapSquare]

theorem smoothAffineEndRadii_input_le_gap (d : Domain n) (hn : 1 ≤ n) {i j : Fin n} (h : i ≠ j) :
    8 * (smoothAffineEndRadii d hn).input i ≤ ‖(finiteCoordinate d i : ℂ) - (finiteCoordinate d j : ℂ)‖ :=
  smoothInputRadius_le_gap d h

/-- The radius retains a definite fraction of every common lower bound on the
available finite gaps, up to a factor that depends only on the fixed arity. -/
theorem le_smoothAffineEndRadii_input (d : Domain n) (hn : 1 ≤ n) (i : Fin n)
    {L : ℝ} (hL : 0 < L) (hL₁ : L ≤ 1)
    (hGap : ∀ j : Fin n, j ≠ i → L ≤ |finiteCoordinate d i - finiteCoordinate d j|) :
    L / (8 * Real.sqrt ((n : ℝ) + 1)) ≤ (smoothAffineEndRadii d hn).input i := by
  have hterm (j : Fin n) : inverseGapSquare d i j ≤ L⁻¹ ^ 2 := by
    by_cases hj : j = i
    · subst j
      simpa only [inverseGapSquare, sub_self, inv_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using sq_nonneg L⁻¹
    · have h := inv_anti₀ hL (hGap j hj)
      have hsq := (sq_le_sq₀ (inv_nonneg.mpr (abs_nonneg _)) (inv_nonneg.mpr hL.le)).mpr h
      rwa [← abs_inv, sq_abs] at hsq
  have hsum : (∑ j, inverseGapSquare d i j) ≤ (n : ℝ) * L⁻¹ ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin n, L⁻¹ ^ 2 := Finset.sum_le_sum (fun j _ ↦ hterm j)
      _ = _ := by simp [nsmul_eq_mul]
  have hLinv : 1 ≤ L⁻¹ := (one_le_inv₀ hL).mpr hL₁
  have hLsq : 1 ≤ L⁻¹ ^ 2 := by nlinarith only [hLinv,sq_nonneg (L⁻¹ - 1)]
  have hδ : gapSum d i ≤ ((n : ℝ) + 1) * L⁻¹ ^ 2 := by
    dsimp only [gapSum]
    nlinarith only [hsum,hLsq]
  have hden := Real.sqrt_le_sqrt hδ
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hL.le)] at hden
  have hr : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos_of_pos (by positivity)
  change L / (8 * Real.sqrt ((n : ℝ) + 1)) ≤ (8 * Real.sqrt (gapSum d i))⁻¹
  rw [show L / (8 * Real.sqrt ((n : ℝ) + 1)) =
    (8 * (Real.sqrt ((n : ℝ) + 1) * L⁻¹))⁻¹ by field_simp [hL.ne',hr.ne']]
  exact inv_anti₀ (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (gapSum_pos d i)))
    (mul_le_mul_of_nonneg_left hden (by norm_num))

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {d : A → Domain n} {a : A}

private theorem inverseGapSquare_contDiffAt (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) a) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun u ↦ inverseGapSquare (d u) i j) a := by
  by_cases h : i = j
  · simp only [inverseGapSquare,h,sub_self,inv_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact contDiffAt_const
  · exact (((contDiffAt_finiteCoordinate hd i).sub (contDiffAt_finiteCoordinate hd j)).inv
      (sub_ne_zero.mpr ((coordinate_strictMono (d a)).injective.ne h))).pow 2

theorem smoothAffineEndRadii_input_contDiffAt (hn : 1 ≤ n)
    (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) a) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun u ↦ (smoothAffineEndRadii (d u) hn).input i) a := by
  have hs : ContDiffAt ℝ ∞ (fun u ↦ gapSum (d u) i) a :=
    contDiffAt_const.add (ContDiffAt.sum fun j _ ↦ inverseGapSquare_contDiffAt hd i j)
  have h := (Real.contDiffAt_sqrt (gapSum_pos (d a) i).ne').comp a hs
  exact (contDiffAt_const.mul h).inv (mul_ne_zero (by norm_num) (Real.sqrt_pos_of_pos (gapSum_pos (d a) i)).ne')

theorem smoothAffineEndRadii_output_contDiffAt (hn : 1 ≤ n)
    (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) a) :
    ContDiffAt ℝ ∞ (fun u ↦ (smoothAffineEndRadii (d u) hn).output) a := by
  change ContDiffAt ℝ ∞ (fun u ↦ 1 + ∑ i, (1 +
    (finiteCoordinate (d u) i - finiteCoordinate (d u) ⟨0,hn⟩) ^ 2 +
      2 * (smoothAffineEndRadii (d u) hn).input i)) a
  apply contDiffAt_const.add (ContDiffAt.sum fun i _ ↦ ?_)
  have hq := ((contDiffAt_finiteCoordinate hd i).sub (contDiffAt_finiteCoordinate hd ⟨0,hn⟩)).pow 2
  exact (contDiffAt_const.add hq).add (contDiffAt_const.mul (smoothAffineEndRadii_input_contDiffAt hn hd i))

end JainFirst.NativeInterface.V2.MarkedAffineSplice

