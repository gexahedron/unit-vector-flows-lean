module

public import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A complete real normed-space time profile that is C1 on the closed
unit interval has a global C1 extension with the same ordinary derivative
on the interval interior. No behavior outside the interval is prescribed. -/

public noncomputable section

open Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

/-- Extend a C1 profile from the physical closed width by integrating the
constant extension of its continuous within derivative. Values agree on
the entire closed interval and ordinary derivatives agree in its interior. -/
theorem exists_contDiffOne_eqOn_closedInterval
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F}
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) :
    ∃ e : ℝ → F, ContDiff ℝ 1 e ∧
      EqOn e f (Icc (0 : ℝ) 1) ∧
      EqOn (deriv e) (deriv f) (Ioo (0 : ℝ) 1) := by
  let D : ℝ → F := derivWithin f (Icc (0 : ℝ) 1)
  have hD : ContinuousOn D (Icc (0 : ℝ) 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let g : ℝ → F := fun s => D (projIcc 0 1 zero_le_one s)
  have hg : Continuous g :=
    hD.comp_continuous continuous_projIcc.subtype_val fun s =>
      (projIcc 0 1 zero_le_one s).2
  let e : ℝ → F := fun t => f 0 + ∫ s in 0..t, g s
  have he : ContDiff ℝ 1 e :=
    (hD.contDiff_and_deriv_const_add_integral_comp_projIcc
      zero_le_one (f 0)).1
  have heq : EqOn e f (Icc (0 : ℝ) 1) := by
    intro t ht
    have hc : ContinuousOn f (Icc (0 : ℝ) t) :=
      hf.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)
    have hd : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt f (g s) s := by
      intro s hs
      have hsW : s ∈ Icc (0 : ℝ) 1 :=
        ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hsN : Icc (0 : ℝ) 1 ∈ 𝓝 s :=
        Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
      have h :=
        (hf.differentiableOn one_ne_zero s hsW).hasDerivWithinAt.hasDerivAt hsN
      simpa only [g, D, projIcc_of_mem zero_le_one hsW] using h
    have hi : ∫ s in 0..t, g s = f t - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        ht.1 hc hd (hg.intervalIntegrable _ _)
    change f 0 + ∫ s in 0..t, g s = f t
    rw [hi]
    calc
      f 0 + (f t - f 0) = (f t - f 0) + f 0 := add_comm _ _
      _ = f t := sub_add_cancel _ _
  exact ⟨e, he, heq, (heq.mono Ioo_subset_Icc_self).deriv isOpen_Ioo⟩

end JainFirst.Unconditional.ContinuationActualIndex
