module

public import JainFirst.Floer.AffineHomogeneousEndRadii
import all JainFirst.Floer.AffineHomogeneousEndRadii
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import Mathlib.Topology.Order.Lattice

/-! Affine-homogeneous input cutoffs depending only on the two adjacent finite gaps. -/

public noncomputable section

open Complex Filter Finset Function Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

private def finiteUpper {ι : Type*} [Fintype ι] (i : ι) (f : ι → ℝ) : ℝ :=
  Finset.univ.sup' ⟨i,Finset.mem_univ _⟩ f

private theorem finiteUpper_le_iff {ι : Type*} [Fintype ι] (i : ι) {f : ι → ℝ} {c : ℝ} :
    finiteUpper i f ≤ c ↔ ∀ j, f j ≤ c := by
  simp only [finiteUpper, Finset.sup'_le_iff, Finset.mem_univ, true_implies]

private theorem le_finiteUpper {ι : Type*} [Fintype ι] (i : ι) (f : ι → ℝ) (j : ι) :
    f j ≤ finiteUpper i f := Finset.le_sup' f (Finset.mem_univ j)

private theorem finiteUpper_comp_surj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (i : ι) (j : κ) {π : ι → κ} (hπ : Surjective π) (f : κ → ℝ) :
    finiteUpper i (f ∘ π) = finiteUpper j f := by
  apply le_antisymm
  · exact (finiteUpper_le_iff i).mpr fun k ↦ le_finiteUpper j f (π k)
  · apply (finiteUpper_le_iff j).mpr
    intro k
    obtain ⟨l,rfl⟩ := hπ k
    exact le_finiteUpper i (f ∘ π) l

private theorem tendsto_finiteUpper {ι X : Type*} [Fintype ι] (i : ι) {F : Filter X}
    {f : X → ι → ℝ} {g : ι → ℝ} (h : ∀ j, Tendsto (fun x ↦ f x j) F (𝓝 (g j))) :
    Tendsto (fun x ↦ finiteUpper i (f x)) F (𝓝 (finiteUpper i g)) :=
  Tendsto.finset_sup'_nhds_apply (s := Finset.univ) ⟨i,Finset.mem_univ _⟩ (fun j _ ↦ h j)

private theorem finiteUpper_mul {ι : Type*} [Fintype ι] (i : ι) (f : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    finiteUpper i (fun j ↦ a * f j) = a * finiteUpper i f := by
  apply le_antisymm
  · exact (finiteUpper_le_iff i).mpr fun j ↦ mul_le_mul_of_nonneg_left (le_finiteUpper i f j) ha.le
  · have hF : finiteUpper i f ≤ finiteUpper i (fun j ↦ a * f j) / a :=
      (finiteUpper_le_iff i).mpr fun j ↦ (le_div_iff₀ ha).mpr (by
        rw [mul_comm]
        exact le_finiteUpper i (fun j ↦ a * f j) j)
    simpa only [mul_comm a (finiteUpper i f)] using (le_div_iff₀ ha).mp hF

variable {n : ℕ}

private def precedingReciprocal (d : Domain n) (i : Fin n) : ℝ :=
  finiteUpper i (fun j ↦ (finiteCoordinate d i - finiteCoordinate d j)⁻¹)

private def followingReciprocal (d : Domain n) (i : Fin n) : ℝ :=
  finiteUpper i (fun j ↦ (finiteCoordinate d j - finiteCoordinate d i)⁻¹)

private theorem precedingReciprocal_nonneg (d : Domain n) (i : Fin n) : 0 ≤ precedingReciprocal d i := by
  simpa only [precedingReciprocal,sub_self,inv_zero] using
    le_finiteUpper i (fun j ↦ (finiteCoordinate d i - finiteCoordinate d j)⁻¹) i

private theorem followingReciprocal_nonneg (d : Domain n) (i : Fin n) : 0 ≤ followingReciprocal d i := by
  simpa only [followingReciprocal,sub_self,inv_zero] using
    le_finiteUpper i (fun j ↦ (finiteCoordinate d j - finiteCoordinate d i)⁻¹) i

private theorem precedingReciprocal_eq (d : Domain n) (i : Fin n) : precedingReciprocal d i =
    if h : 0 < i.val then (finiteCoordinate d i - finiteCoordinate d ⟨i.val-1,by omega⟩)⁻¹ else 0 := by
  unfold precedingReciprocal
  split
  · rename_i h
    let a : Fin n := ⟨i.val-1,by omega⟩
    change finiteUpper i _ = (finiteCoordinate d i - finiteCoordinate d a)⁻¹
    have hAi : a < i := by change i.val-1 < i.val; omega
    have hG : 0 < finiteCoordinate d i - finiteCoordinate d a := sub_pos.mpr (coordinate_strictMono d hAi)
    apply le_antisymm _ (le_finiteUpper i _ a)
    apply (finiteUpper_le_iff i).mpr
    intro j
    rcases lt_or_ge j i with hji | hij
    · have hja : j ≤ a := by change j.val ≤ i.val - 1; omega
      exact inv_anti₀ hG (sub_le_sub_left ((coordinate_strictMono d).monotone hja) _)
    · exact (inv_nonpos.mpr (sub_nonpos.mpr ((coordinate_strictMono d).monotone hij))).trans (inv_nonneg.mpr hG.le)
  · rename_i h
    apply le_antisymm _ (precedingReciprocal_nonneg d i)
    apply (finiteUpper_le_iff i).mpr
    intro j
    have hij : i ≤ j := by change i.val ≤ j.val; omega
    exact inv_nonpos.mpr (sub_nonpos.mpr ((coordinate_strictMono d).monotone hij))

private theorem followingReciprocal_eq (d : Domain n) (i : Fin n) : followingReciprocal d i =
    if h : i.val+1 < n then (finiteCoordinate d ⟨i.val+1,h⟩ - finiteCoordinate d i)⁻¹ else 0 := by
  unfold followingReciprocal
  split
  · rename_i h
    let a : Fin n := ⟨i.val+1,h⟩
    change finiteUpper i _ = (finiteCoordinate d a - finiteCoordinate d i)⁻¹
    have hAi : i < a := by change i.val < i.val+1; omega
    have hG : 0 < finiteCoordinate d a - finiteCoordinate d i := sub_pos.mpr (coordinate_strictMono d hAi)
    apply le_antisymm _ (le_finiteUpper i _ a)
    apply (finiteUpper_le_iff i).mpr
    intro j
    rcases lt_or_ge i j with hij | hji
    · have haj : a ≤ j := by change i.val+1 ≤ j.val; omega
      exact inv_anti₀ hG (sub_le_sub_right ((coordinate_strictMono d).monotone haj) _)
    · exact (inv_nonpos.mpr (sub_nonpos.mpr ((coordinate_strictMono d).monotone hji))).trans (inv_nonneg.mpr hG.le)
  · rename_i h
    apply le_antisymm _ (followingReciprocal_nonneg d i)
    apply (finiteUpper_le_iff i).mpr
    intro j
    have hji : j ≤ i := by change j.val ≤ i.val; omega
    exact inv_nonpos.mpr (sub_nonpos.mpr ((coordinate_strictMono d).monotone hji))

private def harmonicClearance (d : Domain n) (i : Fin n) : ℝ := precedingReciprocal d i + followingReciprocal d i

private theorem invGap_le_harmonicClearance (d : Domain n) {i j : Fin n} :
    |finiteCoordinate d i - finiteCoordinate d j|⁻¹ ≤ harmonicClearance d i := by
  unfold harmonicClearance
  rcases le_total j i with hji | hij
  · rw [abs_of_nonneg (sub_nonneg.mpr ((coordinate_strictMono d).monotone hji))]
    have h : (finiteCoordinate d i - finiteCoordinate d j)⁻¹ ≤ precedingReciprocal d i := by
      simpa only [precedingReciprocal] using le_finiteUpper i (fun k ↦ (finiteCoordinate d i - finiteCoordinate d k)⁻¹) j
    exact h.trans (le_add_of_nonneg_right (followingReciprocal_nonneg d i))
  · rw [abs_of_nonpos (sub_nonpos.mpr ((coordinate_strictMono d).monotone hij)),neg_sub]
    have h : (finiteCoordinate d j - finiteCoordinate d i)⁻¹ ≤ followingReciprocal d i := by
      simpa only [followingReciprocal] using le_finiteUpper i (fun k ↦ (finiteCoordinate d k - finiteCoordinate d i)⁻¹) j
    exact h.trans (le_add_of_nonneg_left (precedingReciprocal_nonneg d i))

private theorem harmonicClearance_pos (d : Domain n) (hn : 2 ≤ n) (i : Fin n) : 0 < harmonicClearance d i := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  exact (inv_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr ((coordinate_strictMono d).injective.ne (fun h ↦ hj h.symm))))).trans_le
    (invGap_le_harmonicClearance d (i := i) (j := j))

private def harmonicInputRadius (d : Domain n) (i : Fin n) : ℝ := (8 * harmonicClearance d i)⁻¹

private theorem harmonicInputRadius_pos (d : Domain n) (hn : 2 ≤ n) (i : Fin n) : 0 < harmonicInputRadius d i :=
  inv_pos.mpr (mul_pos (by norm_num) (harmonicClearance_pos d hn i))

private theorem harmonicInputRadius_le_gap (d : Domain n) (hn : 2 ≤ n) {i j : Fin n} (h : i ≠ j) :
    8 * harmonicInputRadius d i ≤ ‖(finiteCoordinate d i : ℂ) - (finiteCoordinate d j : ℂ)‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hA : 0 < |finiteCoordinate d i - finiteCoordinate d j| :=
    abs_pos.mpr (sub_ne_zero.mpr ((coordinate_strictMono d).injective.ne h))
  rw [harmonicInputRadius, show 8 * (8 * harmonicClearance d i)⁻¹ = (harmonicClearance d i)⁻¹ by
    field_simp [(harmonicClearance_pos d hn i).ne']]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hA) (invGap_le_harmonicClearance d (i := i) (j := j))

/-- The canonical stable end radii based on the two finite neighboring gaps. -/
def harmonicAffineEndRadii (d : Domain n) (hn : 2 ≤ n) : AffineEndRadii d ((by decide : (1 : ℕ) ≤ 2).trans hn) where
  input := harmonicInputRadius d
  input_pos := harmonicInputRadius_pos d hn
  input_separated i j h := by
    have hi := harmonicInputRadius_le_gap d hn h
    have hj := harmonicInputRadius_le_gap d hn (fun he ↦ h he.symm)
    rw [norm_sub_rev] at hj
    linarith only [hi,hj,harmonicInputRadius_pos d hn i,harmonicInputRadius_pos d hn j]
  output := 2 * inputWidth d ((by decide : (1 : ℕ) ≤ 2).trans hn)
  output_wide i := by
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j,hj⟩ := exists_ne i
    let h₁ : 1 ≤ n := (by decide : (1 : ℕ) ≤ 2).trans hn
    let a : Fin n := ⟨0,h₁⟩
    have hWi := finiteCoordinate_gap_le_width d h₁ i a
    have hWj := finiteCoordinate_gap_le_width d h₁ i j
    have hR := harmonicInputRadius_le_gap d hn (i := i) (j := j) (fun he ↦ hj he.symm)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hR ⊢
    change |finiteCoordinate d i - finiteCoordinate d a| + 2 * harmonicInputRadius d i < 2 * inputWidth d h₁
    linarith only [hWi,hWj,hR,DomainTree.inputWidth_pos_of_stable d hn h₁]

theorem harmonicAffineEndRadii_output (d : Domain n) (hn : 2 ≤ n) :
    (harmonicAffineEndRadii d hn).output = 2 * inputWidth d ((by decide : (1 : ℕ) ≤ 2).trans hn) := by
  simp only [harmonicAffineEndRadii]

/-- The input formula uses just the adjacent gaps, with no contribution on a missing side. -/
theorem harmonicAffineEndRadii_input (d : Domain n) (hn : 2 ≤ n) (i : Fin n) :
    (harmonicAffineEndRadii d hn).input i =
      (8 * ((if h : 0 < i.val then (finiteCoordinate d i - finiteCoordinate d ⟨i.val-1,by omega⟩)⁻¹ else 0) +
        (if h : i.val+1 < n then (finiteCoordinate d ⟨i.val+1,h⟩ - finiteCoordinate d i)⁻¹ else 0)))⁻¹ := by
  simp only [harmonicAffineEndRadii, harmonicInputRadius, harmonicClearance, precedingReciprocal_eq, followingReciprocal_eq]

theorem harmonicAffineEndRadii_input_le_gap (d : Domain n) (hn : 2 ≤ n) {i j : Fin n} (h : i ≠ j) :
    8 * (harmonicAffineEndRadii d hn).input i ≤ ‖(finiteCoordinate d i : ℂ) - (finiteCoordinate d j : ℂ)‖ :=
  harmonicInputRadius_le_gap d hn h

/-- The harmonic choice compares to clearance with an arity-independent constant. -/
theorem le_harmonicAffineEndRadii_input (d : Domain n) (hn : 2 ≤ n) (i : Fin n) {L : ℝ} (hL : 0 < L)
    (hGap : ∀ j : Fin n, j ≠ i → L ≤ |finiteCoordinate d i - finiteCoordinate d j|) :
    L / 16 ≤ (harmonicAffineEndRadii d hn).input i := by
  have hInv (j : Fin n) : |finiteCoordinate d i - finiteCoordinate d j|⁻¹ ≤ L⁻¹ := by
    by_cases h : j = i
    · subst j
      simp only [sub_self,abs_zero,inv_zero]
      exact inv_nonneg.mpr hL.le
    · exact inv_anti₀ hL (hGap j h)
  have hP : precedingReciprocal d i ≤ L⁻¹ := (finiteUpper_le_iff i).mpr fun j ↦
    (le_abs_self _).trans (by simpa only [abs_inv] using hInv j)
  have hN : followingReciprocal d i ≤ L⁻¹ := (finiteUpper_le_iff i).mpr fun j ↦ by
    refine (le_abs_self ((finiteCoordinate d j - finiteCoordinate d i)⁻¹)).trans ?_
    rw [abs_inv,abs_sub_comm]
    exact hInv j
  have hC : 8 * harmonicClearance d i ≤ 16 * L⁻¹ := by unfold harmonicClearance; linarith only [hP,hN]
  change L / 16 ≤ (8 * harmonicClearance d i)⁻¹
  rw [show L / 16 = (16 * L⁻¹)⁻¹ by field_simp [hL.ne']]
  exact inv_anti₀ (mul_pos (by norm_num) (harmonicClearance_pos d hn i)) hC

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {d : A → Domain n} {a : A}

theorem harmonicAffineEndRadii_input_contDiffAt (hn : 2 ≤ n)
    (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) a) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun u ↦ (harmonicAffineEndRadii (d u) hn).input i) a := by
  have hP : ContDiffAt ℝ ∞ (fun u ↦ precedingReciprocal (d u) i) a := by
    by_cases h : 0 < i.val
    · simp only [precedingReciprocal_eq, dite_eq_left h]
      exact ((contDiffAt_finiteCoordinate hd i).sub (contDiffAt_finiteCoordinate hd _)).inv
        (ne_of_gt (sub_pos.mpr (coordinate_strictMono _ (by change i.val-1 < i.val; omega))))
    · simp only [precedingReciprocal_eq, dite_eq_right h]
      exact contDiffAt_const
  have hN : ContDiffAt ℝ ∞ (fun u ↦ followingReciprocal (d u) i) a := by
    by_cases h : i.val+1 < n
    · simp only [followingReciprocal_eq, dite_eq_left h]
      exact ((contDiffAt_finiteCoordinate hd _).sub (contDiffAt_finiteCoordinate hd i)).inv
        (ne_of_gt (sub_pos.mpr (coordinate_strictMono _ (by change i.val < i.val+1; omega))))
    · simp only [followingReciprocal_eq, dite_eq_right h]
      exact contDiffAt_const
  have hC := (contDiffAt_const (c := (8 : ℝ))).mul (hP.add hN)
  exact hC.inv (mul_ne_zero (by norm_num) (harmonicClearance_pos (d a) hn i).ne')

theorem harmonicAffineEndRadii_output_contDiffAt (hn : 2 ≤ n)
    (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) a) :
    ContDiffAt ℝ ∞ (fun u ↦ (harmonicAffineEndRadii (d u) hn).output) a := by
  simpa only [homogeneousAffineEndRadii_output, harmonicAffineEndRadii_output] using
    homogeneousAffineEndRadii_output_contDiffAt hn hd

end JainFirst.NativeInterface.V2.MarkedAffineSplice

