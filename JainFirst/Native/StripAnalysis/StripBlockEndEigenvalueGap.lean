module

public import JainFirst.Native.StripAnalysis.StripEndEigenvalueGap

/-! Blockwise end equations retain the minimum factor eigenvalue gap, even
when coercivity in the native product sup norm does not retain that gap.
We keep the same end paths and the two given trace planes. -/

public noncomputable section

open Function MeasureTheory Set
open scoped BigOperators ContDiff

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option autoImplicit false

variable {ι W : Type} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {A : (ℝ → W) → ℝ → W} {L U : Submodule ℝ W}
  (P : ∀ i, W →L[ℝ] V i) (B : ∀ i, (ℝ → V i) → ℝ → V i)
  (Lᵢ Uᵢ : ∀ i, Submodule ℝ (V i)) (g : ι → ℝ)
  (hGap : ∀ i, SpectralGapRealization (B i) (Lᵢ i) (Uᵢ i) (g i))
  (hL : ∀ i, MapsTo (P i) L (Lᵢ i)) (hU : ∀ i, MapsTo (P i) U (Uᵢ i))
  (hSplit : ∀ i (v : ℝ → W), ContDiffOn ℝ 1 v (Icc 0 1) → v 0 ∈ L → v 1 ∈ U →
    ∀ t ∈ Icc (0 : ℝ) 1, P i (A v t) = B i (P i ∘ v) t)

include hGap hL hU hSplit
/-- Summing the integrated squared block norms gives an exact common
coercivity estimate, with no cardinality loss and no change of trace planes.
This is not a coercivity assertion for the native product sup norm. -/
theorem sum_block_end_norm_sq_le {gap : ℝ} (hgap : 0 ≤ gap)
    (hmin : ∀ i, gap ≤ g i) (v : ℝ → W) (hv : ContDiffOn ℝ 1 v (Icc 0 1))
    (hvL : v 0 ∈ L) (hvU : v 1 ∈ U) :
    gap ^ 2 * (∑ i, ∫ t in Icc (0 : ℝ) 1, ‖P i (v t)‖ ^ 2) ≤
      ∑ i, ∫ t in Icc (0 : ℝ) 1, ‖P i (A v t)‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : ContDiffOn ℝ 1 (P i ∘ v) (Icc 0 1) :=
    (P i).contDiff.comp_contDiffOn hv
  have hc := (hGap i).2 (P i ∘ v) hi (hL i hvL) (hU i hvU)
  have he : (∫ t in Icc (0 : ℝ) 1, ‖B i (P i ∘ v) t‖ ^ 2) =
      ∫ t in Icc (0 : ℝ) 1, ‖P i (A v t)‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [hSplit i v hv hvL hvU t ht]
  rw [he] at hc
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) hc
  · exact pow_le_pow_left₀ hgap (hmin i) 2
  · exact setIntegral_nonneg measurableSet_Icc fun t _ ↦ sq_nonneg ‖P i (v t)‖

/-- Each nonzero smooth eigenmode restricts to a nonzero factor
eigenmode; its eigenvalue is therefore bounded below by the factor gap.
The ambient norm is not required to be a Hilbert norm. -/
theorem le_abs_eigenvalue_of_block_end_gaps
    (hFaithful : ∀ w : W, (∀ i, P i w = 0) → w = 0) {gap μ : ℝ}
    (hmin : ∀ i, gap ≤ g i) (v : ℝ → W) (hv : ContDiffOn ℝ 1 v (Icc 0 1))
    (hvL : v 0 ∈ L) (hvU : v 1 ∈ U)
    (hNonzero : ∃ t ∈ Icc (0 : ℝ) 1, v t ≠ 0)
    (hEig : ∀ t ∈ Icc (0 : ℝ) 1, A v t = μ • v t) : gap ≤ |μ| := by
  classical
  obtain ⟨t, ht, hvt⟩ := hNonzero
  have hExists : ∃ i, P i (v t) ≠ 0 := by
    by_contra! h
    exact hvt (hFaithful (v t) h)
  obtain ⟨i, hi⟩ := hExists
  refine (hmin i).trans (le_abs_eigenvalue_of_spectralGapRealization (hGap i)
    (P i ∘ v) ((P i).contDiff.comp_contDiffOn hv) (hL i hvL) (hU i hvU)
    ⟨t,ht,hi⟩ ?_)
  intro s hs
  rw [← hSplit i v hv hvL hvU s hs, hEig s hs, map_smul]
  rfl

end JainFirst.Native.StripAnalysis

/-- info: 'JainFirst.Native.StripAnalysis.sum_block_end_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.sum_block_end_norm_sq_le

/-- info: 'JainFirst.Native.StripAnalysis.le_abs_eigenvalue_of_block_end_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.le_abs_eigenvalue_of_block_end_gaps
