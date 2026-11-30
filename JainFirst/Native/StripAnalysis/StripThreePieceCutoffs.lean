module

public import JainFirst.StripGluingSplice
import all JainFirst.StripGluingSplice

/-! Concrete disjoint exterior cutoffs and a separate middle cutoff
for the fixed-weight analytic splice. -/

public noncomputable section

open Function Filter Set
open TauCeti.Floer
open scoped BigOperators ContDiff Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

@[expose] def spliceLeftWeight (R s : ℝ) : ℝ := neckCutoff (R/16) (s+R/4)

@[expose] def spliceLeftGuard (R s : ℝ) : ℝ := neckCutoff (R/32) (s+R/8)

@[expose] def spliceMiddleGuard (R s : ℝ) : ℝ :=
  neckCutoff (R/32) (s-3*R/8) * neckCutoff (R/32) (-s-3*R/8)

/-- The three target weights are ordered as left, stationary middle, right. -/
@[expose] def threeStripTargetWeight (R : ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  ![spliceLeftWeight R s,1-spliceLeftWeight R s-spliceLeftWeight R (-s),spliceLeftWeight R (-s)] i

/-- Larger source cutoffs support the genuine frame maps and equal
one wherever their corresponding target weights are active. -/
@[expose] def threeStripSourceWeight (R : ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  ![spliceLeftGuard R s,spliceMiddleGuard R s,spliceLeftGuard R (-s)] i

private theorem neckCutoff_mem_Icc (R s : ℝ) : neckCutoff R s ∈ Icc (0 : ℝ) 1 :=
  ⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩

private theorem neckCutoff_eq_one_of_le {R s : ℝ} (hR : 0 < R) (h : s ≤ -R) :
    neckCutoff R s = 1 :=
  pregluingCutoff_of_le_neg_one ((div_le_iff₀ hR).2 (by simpa only [neg_mul,one_mul] using h))

private theorem neckCutoff_eq_zero_of_le {R s : ℝ} (hR : 0 < R) (h : R ≤ s) :
    neckCutoff R s = 0 :=
  pregluingCutoff_of_one_le ((le_div_iff₀ hR).2 (by simpa only [one_mul] using h))

private theorem spliceLeftWeight_eq_zero {R s : ℝ} (hR : 0 < R) (h : -3*R/16 ≤ s) :
    spliceLeftWeight R s = 0 := neckCutoff_eq_zero_of_le (by positivity) (by linarith)

private theorem spliceLeftWeight_eq_one {R s : ℝ} (hR : 0 < R) (h : s ≤ -5*R/16) :
    spliceLeftWeight R s = 1 := neckCutoff_eq_one_of_le (by positivity) (by linarith)

private theorem spliceLeftGuard_eq_one {R s : ℝ} (hR : 0 < R) (h : s ≤ -5*R/32) :
    spliceLeftGuard R s = 1 := neckCutoff_eq_one_of_le (by positivity) (by linarith)

private theorem spliceLeftGuard_eq_zero {R s : ℝ} (hR : 0 < R) (h : -3*R/32 ≤ s) :
    spliceLeftGuard R s = 0 := neckCutoff_eq_zero_of_le (by positivity) (by linarith)

theorem threeStripTargetWeight_sum (R s : ℝ) : ∑ i : Fin 3, threeStripTargetWeight R i s = 1 := by
  simp [Fin.sum_univ_three,threeStripTargetWeight]
  ring

theorem threeStripTargetWeight_mem_Icc {R : ℝ} (hR : 0 < R) (i : Fin 3) (s : ℝ) :
    threeStripTargetWeight R i s ∈ Icc (0 : ℝ) 1 := by
  fin_cases i
  · exact neckCutoff_mem_Icc _ _
  · change 1-spliceLeftWeight R s-spliceLeftWeight R (-s) ∈ Icc (0 : ℝ) 1
    by_cases hs : 0 ≤ s
    · rw [spliceLeftWeight_eq_zero hR (by linarith),sub_zero]
      exact ⟨sub_nonneg.mpr (neckCutoff_mem_Icc _ _).2,sub_le_self _ (neckCutoff_mem_Icc _ _).1⟩
    · rw [spliceLeftWeight_eq_zero hR (by linarith : -3*R/16 ≤ -s),sub_zero]
      exact ⟨sub_nonneg.mpr (neckCutoff_mem_Icc _ _).2,sub_le_self _ (neckCutoff_mem_Icc _ _).1⟩
  · exact neckCutoff_mem_Icc _ _

theorem threeStripSourceWeight_mem_Icc (R : ℝ) (i : Fin 3) (s : ℝ) :
    threeStripSourceWeight R i s ∈ Icc (0 : ℝ) 1 := by
  fin_cases i
  · exact neckCutoff_mem_Icc _ _
  · change spliceMiddleGuard R s ∈ Icc (0 : ℝ) 1
    unfold spliceMiddleGuard
    exact ⟨mul_nonneg (neckCutoff_mem_Icc _ _).1 (neckCutoff_mem_Icc _ _).1,
      (mul_le_of_le_one_left (neckCutoff_mem_Icc _ _).1 (neckCutoff_mem_Icc _ _).2).trans
        (neckCutoff_mem_Icc _ _).2⟩
  · exact neckCutoff_mem_Icc _ _

theorem threeStripSourceWeight_eq_one_of_target_nonzero {R : ℝ} (hR : 0 < R)
    (i : Fin 3) (s : ℝ) (hs : threeStripTargetWeight R i s ≠ 0) :
    threeStripSourceWeight R i s = 1 := by
  fin_cases i
  · change spliceLeftWeight R s ≠ 0 at hs
    have h := lt_of_not_ge (fun h ↦ hs (spliceLeftWeight_eq_zero hR h))
    exact spliceLeftGuard_eq_one hR (by linarith)
  · change 1-spliceLeftWeight R s-spliceLeftWeight R (-s) ≠ 0 at hs
    have hL : -5*R/16 < s := lt_of_not_ge fun h ↦ hs (by
      rw [spliceLeftWeight_eq_one hR h,spliceLeftWeight_eq_zero hR (by linarith : -3*R/16 ≤ -s)]
      ring)
    have hR' : s < 5*R/16 := lt_of_not_ge fun h ↦ hs (by
      rw [spliceLeftWeight_eq_one hR (by linarith : -s ≤ -5*R/16),
        spliceLeftWeight_eq_zero hR (by linarith : -3*R/16 ≤ s)]
      ring)
    change spliceMiddleGuard R s = 1
    unfold spliceMiddleGuard
    rw [neckCutoff_eq_one_of_le (by positivity : 0 < R/32) (by linarith),
      neckCutoff_eq_one_of_le (by positivity : 0 < R/32) (by linarith),mul_one]
  · change spliceLeftWeight R (-s) ≠ 0 at hs
    have h := lt_of_not_ge (fun h ↦ hs (spliceLeftWeight_eq_zero hR h))
    exact spliceLeftGuard_eq_one hR (by linarith)

theorem threeStripSourceWeight_tsupport {R : ℝ} (hR : 0 < R) :
    tsupport (threeStripSourceWeight R 0) ⊆ Iic (-3*R/32) ∧
    tsupport (threeStripSourceWeight R 1) ⊆ Icc (-13*R/32) (13*R/32) ∧
    tsupport (threeStripSourceWeight R 2) ⊆ Ici (3*R/32) := by
  refine ⟨closure_minimal ?_ isClosed_Iic,closure_minimal ?_ isClosed_Icc,
    closure_minimal ?_ isClosed_Ici⟩
  · intro s hs
    change spliceLeftGuard R s ≠ 0 at hs
    exact (lt_of_not_ge fun h ↦ hs (spliceLeftGuard_eq_zero hR h)).le
  · intro s hs
    change spliceMiddleGuard R s ≠ 0 at hs
    refine ⟨le_of_not_gt fun h ↦ hs ?_,le_of_not_gt fun h ↦ hs ?_⟩
    · unfold spliceMiddleGuard
      rw [neckCutoff_eq_zero_of_le (by positivity : 0 < R/32)
        (show R/32 ≤ -s-3*R/8 by linarith),mul_zero]
    · unfold spliceMiddleGuard
      rw [neckCutoff_eq_zero_of_le (by positivity : 0 < R/32)
        (show R/32 ≤ s-3*R/8 by linarith),zero_mul]
  · intro s hs
    change spliceLeftGuard R (-s) ≠ 0 at hs
    exact le_of_not_gt fun h ↦ hs (spliceLeftGuard_eq_zero hR (by linarith))

theorem contDiff_threeStripSourceWeight (R : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (threeStripSourceWeight R i) := by
  have h (r : ℝ) : ContDiff ℝ ∞ (neckCutoff r) := contDiff_pregluingCutoff.comp (contDiff_id.div_const r)
  fin_cases i
  · exact (h _).comp (contDiff_id.add contDiff_const)
  · exact ((h _).comp (contDiff_id.sub contDiff_const)).mul ((h _).comp (contDiff_id.neg.sub contDiff_const))
  · exact (h _).comp (contDiff_id.neg.add contDiff_const)

theorem contDiff_threeStripTargetWeight (R : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (threeStripTargetWeight R i) := by
  have h (r : ℝ) : ContDiff ℝ ∞ (neckCutoff r) := contDiff_pregluingCutoff.comp (contDiff_id.div_const r)
  fin_cases i
  · exact (h _).comp (contDiff_id.add contDiff_const)
  · exact (contDiff_const.sub ((h _).comp (contDiff_id.add contDiff_const))).sub
      ((h _).comp (contDiff_id.neg.add contDiff_const))
  · exact (h _).comp (contDiff_id.neg.add contDiff_const)

private theorem hasDerivAt_shifted_neckCutoff (r sign c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ neckCutoff r (sign*x+c))
      (deriv (neckCutoff r) (sign*s+c)*sign) s := by
  have h₀ := ((contDiff_neckCutoff r).differentiable (by norm_num) (sign*s+c)).hasDerivAt
  have h₁ := ((hasDerivAt_id s).const_mul sign).add_const c
  simpa only [Function.comp_def,id_eq,mul_one] using h₀.comp s h₁

/-- Every source cutoff has derivative bounded by the same constant
times the reciprocal of the actual neck length. -/
theorem abs_deriv_threeStripSourceWeight_le {R : ℝ} (hR : 0 < R) (i : Fin 3) (s : ℝ) :
    |deriv (threeStripSourceWeight R i) s| ≤ 64*cutoffDerivativeBound/R := by
  have hD (x : ℝ) : |deriv (neckCutoff (R/32)) x| ≤ 32*cutoffDerivativeBound/R := by
    have h := abs_deriv_neckCutoff_le (R/32) x
    rw [abs_of_pos (by positivity : 0 < R/32)] at h
    convert h using 1
    field_simp
  have hBound : 32*cutoffDerivativeBound/R ≤ 64*cutoffDerivativeBound/R := by
    apply div_le_div_of_nonneg_right _ hR.le
    linarith [cutoffDerivativeBound_nonneg]
  fin_cases i
  · have hd := hasDerivAt_shifted_neckCutoff (R/32) 1 (R/8) s
    change |deriv (fun x : ℝ ↦ neckCutoff (R/32) (x+R/8)) s| ≤ _
    rw [show (fun x : ℝ ↦ neckCutoff (R/32) (x+R/8)) =
      (fun x : ℝ ↦ neckCutoff (R/32) (1*x+R/8)) from funext (by simp),hd.deriv,one_mul,mul_one]
    exact (hD _).trans hBound
  · let d₀ := deriv (neckCutoff (R/32)) (s-3*R/8)
    let d₁ := deriv (neckCutoff (R/32)) (-s-3*R/8)
    let f₀ := neckCutoff (R/32) (s-3*R/8)
    let f₁ := neckCutoff (R/32) (-s-3*R/8)
    have h₀ : HasDerivAt (fun x : ℝ ↦ neckCutoff (R/32) (x-3*R/8)) d₀ s := by
      simpa only [d₀,one_mul,mul_one,← sub_eq_add_neg] using
        hasDerivAt_shifted_neckCutoff (R/32) 1 (-(3*R/8)) s
    have h₁ : HasDerivAt (fun x : ℝ ↦ neckCutoff (R/32) (-x-3*R/8)) (-d₁) s := by
      simpa only [d₁,neg_one_mul,mul_neg,mul_one,← sub_eq_add_neg] using
        hasDerivAt_shifted_neckCutoff (R/32) (-1) (-(3*R/8)) s
    change |deriv (fun x : ℝ ↦ neckCutoff (R/32) (x-3*R/8) * neckCutoff (R/32) (-x-3*R/8)) s| ≤ _
    have hd : deriv (fun x : ℝ ↦ neckCutoff (R/32) (x-3*R/8) * neckCutoff (R/32) (-x-3*R/8)) s =
        d₀*f₁+f₀*(-d₁) := (h₀.mul h₁).deriv
    rw [hd]
    calc
      _ ≤ |d₀*f₁|+|f₀*(-d₁)| := abs_add_le _ _
      _ ≤ |d₀|+|d₁| := by
        rw [abs_mul,abs_mul,abs_neg]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_neckCutoff_le _ _))
          (mul_le_of_le_one_left (abs_nonneg _) (abs_neckCutoff_le _ _))
      _ ≤ 64*cutoffDerivativeBound/R := (add_le_add (hD _) (hD _)).trans_eq (by ring)
  · have hd : HasDerivAt (fun x : ℝ ↦ neckCutoff (R/32) (-x+R/8))
        (-deriv (neckCutoff (R/32)) (-s+R/8)) s := by
      simpa only [neg_one_mul,mul_neg,mul_one] using hasDerivAt_shifted_neckCutoff (R/32) (-1) (R/8) s
    change |deriv (fun x : ℝ ↦ neckCutoff (R/32) (-x+R/8)) s| ≤ _
    rw [hd.deriv,abs_neg]
    exact (hD _).trans hBound

end JainFirst.StripGluing
