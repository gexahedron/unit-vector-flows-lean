module

public import JainFirst.Floer.Strip
public import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.MeasureTheory.Measure.Prod
import all JainFirst.Floer.Strip

/-! Integrability of two-ended exponential bounds on the actual strip measure. -/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Analysis

local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- The transverse interval has measure one, so the maintained one-dimensional
exponential estimate applies to the literal strip measure. -/
theorem memLp_exp_neg_mul_abs_strip {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) :
    MemLp (fun z : ℝ × ℝ ↦ Real.exp (-(a * |z.1|))) p μ := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have heq : μ = (volume : Measure ℝ).prod ν := by
    have hs : Floer.openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
      ext z
      simp [Floer.openStrip]
    rw [hs, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [heq]
  exact (TauCeti.memLp_exp_neg_mul_abs ha p).comp_measurePreserving measurePreserving_fst

/-- Any measurable field with a two-ended exponential bound belongs to every
`Lᵖ` on the strip, including the bounded endpoint exponent. -/
theorem memLp_strip_of_exp_bound {V : Type} [NormedAddCommGroup V]
    {f : ℝ × ℝ → V} (hf : AEStronglyMeasurable f μ) {a C : ℝ} (ha : 0 < a)
    (hbound : ∀ z ∈ Floer.openStrip, ‖f z‖ ≤ C * Real.exp (-(a * |z.1|)))
    (p : ℝ≥0∞) : MemLp f p μ := by
  refine ((memLp_exp_neg_mul_abs_strip ha p).const_mul C).of_le hf ?_
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz
  exact (hbound z hz).trans (le_abs_self _)

/-- A continuous field with one exponential estimate on both tails has a
global estimate at the same rate. The middle strip is compact. -/
theorem exists_global_strip_exp_bound {V : Type} [NormedAddCommGroup V]
    {f : ℝ × ℝ → V} (hf : ContinuousOn f Floer.closedStrip)
    {a C R : ℝ} (ha : 0 ≤ a)
    (hbound : ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
      ‖f z‖ ≤ C * Real.exp (-(a * |z.1|))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Floer.closedStrip,
      ‖f z‖ ≤ B * Real.exp (-(a * |z.1|)) := by
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKs : K ⊆ Floer.closedStrip := fun _ hz ↦ hz.2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.mono hKs)
  let D := max M 0 * Real.exp (a * R)
  refine ⟨max C D, (mul_nonneg (le_max_right M 0) (Real.exp_pos _).le).trans
    (le_max_right C D), ?_⟩
  intro z hz
  by_cases ht : R ≤ |z.1|
  · exact (hbound z hz ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left C D) (Real.exp_pos _).le)
  · have hzK : z ∈ K := ⟨abs_le.mp (le_of_lt (lt_of_not_ge ht)), hz⟩
    have he : 1 ≤ Real.exp (a * R) * Real.exp (-(a * |z.1|)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr (le_of_lt (lt_of_not_ge ht)))]
    calc
      ‖f z‖ ≤ max M 0 := (hM z hzK).trans (le_max_left M 0)
      _ ≤ max M 0 * (Real.exp (a * R) * Real.exp (-(a * |z.1|))) :=
        le_mul_of_one_le_right (le_max_right M 0) he
      _ = D * Real.exp (-(a * |z.1|)) := (mul_assoc _ _ _).symm
      _ ≤ max C D * Real.exp (-(a * |z.1|)) :=
        mul_le_mul_of_nonneg_right (le_max_right C D) (Real.exp_pos _).le

/-- Smooth-end estimates need hold only beyond a finite cutoff: continuity
on the middle strip and the unchanged positive rate give `Lᵖ` membership. -/
theorem memLp_strip_of_exp_decay {V : Type} [NormedAddCommGroup V]
    {f : ℝ × ℝ → V} (hf : ContinuousOn f Floer.closedStrip)
    {a C R : ℝ} (ha : 0 < a)
    (hbound : ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
      ‖f z‖ ≤ C * Real.exp (-(a * |z.1|)))
    (p : ℝ≥0∞) : MemLp f p μ := by
  obtain ⟨B, -, hB⟩ := exists_global_strip_exp_bound hf ha.le hbound
  have hs : Floer.openStrip ⊆ Floer.closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  exact memLp_strip_of_exp_bound ((hf.mono hs).aestronglyMeasurable
    (isOpen_Ioo.preimage continuous_snd).measurableSet) ha (fun z hz ↦ hB z (hs hz)) p

end JainFirst.Analysis
