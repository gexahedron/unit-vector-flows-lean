module

public import JainFirst.Native.BlockF2Morrey
public import JainFirst.Native.BlockF2TraceBound
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Pointwise exponential control in the actual growing strip norm

Conjugating a smooth jet by either signed exponential is a bounded operator on
the literal raw completion. The derivative correction is the actual scalar
product rule. Morrey control then bounds `exp (δ |s|) ξ` on the whole closed
strip. No derivative of the nonsmooth absolute-value weight is taken.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open NativeInterface.V2

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private abbrev Jet := CornerCoordinates × CornerCoordinates × CornerCoordinates
private abbrev Raw := Lp Jet 4 (volume.restrict Floer.openStrip)

private def signedShear (a : ℝ) : Jet →L[ℝ] Jet :=
  let v₀ := ContinuousLinearMap.fst ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates)
  let v₁ := (ContinuousLinearMap.fst ℝ CornerCoordinates CornerCoordinates).comp
    (ContinuousLinearMap.snd ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates))
  let v₂ := (ContinuousLinearMap.snd ℝ CornerCoordinates CornerCoordinates).comp
    (ContinuousLinearMap.snd ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates))
  v₀.prod ((v₁ + a • v₀).prod v₂)

private theorem signedShear_apply (a : ℝ) (v : Jet) :
    signedShear a v = (v.1, v.2.1 + a • v.1, v.2.2) := by
  simp only [signedShear, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_apply]

private theorem signedShear_bound (a : ℝ) (v : Jet) :
    ‖signedShear a v‖ ≤ (1 + |a|) * ‖v‖ := by
  have h₀ := norm_fst_le v
  have h₁ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h₂ := (norm_snd_le v.2).trans (norm_snd_le v)
  have hscale : ‖v‖ ≤ (1 + |a|) * ‖v‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg a])
  rw [signedShear_apply, Prod.norm_def, Prod.norm_def]
  refine max_le (h₀.trans hscale) (max_le ?_ (h₂.trans hscale))
  calc
    ‖v.2.1 + a • v.1‖ ≤ ‖v.2.1‖ + |a| * ‖v.1‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le v.2.1 (a • v.1)
    _ ≤ ‖v‖ + |a| * ‖v‖ := add_le_add h₁
      (mul_le_mul_of_nonneg_left h₀ (abs_nonneg a))
    _ = (1 + |a|) * ‖v‖ := by ring

private theorem signedShear_norm (a : ℝ) : ‖signedShear a‖ ≤ 1 + |a| :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (signedShear_bound a)

private def signedRatio (δ a : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (a * z.1 - δ * |z.1|)

private theorem signedRatio_bound {δ a : ℝ} (ha : |a| ≤ δ) (z : ℝ × ℝ) :
    |signedRatio δ a z| ≤ 1 := by
  rw [signedRatio, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, sub_nonpos]
  calc
    a * z.1 ≤ |a * z.1| := le_abs_self _
    _ = |a| * |z.1| := abs_mul _ _
    _ ≤ δ * |z.1| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)

private def signedField (δ a : ℝ) (z : ℝ × ℝ) : Jet →L[ℝ] Jet :=
  signedRatio δ a z • signedShear a

private theorem signedField_memLp {δ a : ℝ} (ha : |a| ≤ δ) :
    MemLp (signedField δ a) ∞ (volume.restrict Floer.openStrip) := by
  have hc : Continuous (signedField δ a) :=
    (Real.continuous_exp.comp
      ((continuous_const.mul continuous_fst).sub
        (continuous_const.mul continuous_fst.abs))).smul continuous_const
  apply memLp_top_of_bound hc.aestronglyMeasurable (1 + |a|)
  apply ae_of_all
  intro z
  rw [signedField, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (signedRatio_bound ha z) (norm_nonneg _)).trans
    (by simpa only [one_mul] using signedShear_norm a)

private def signedRead (δ a : ℝ) (ha : |a| ≤ δ) : Raw →L[ℝ] Raw :=
  Lp.operatorMultiplication 4 ((signedField_memLp ha).toLp (signedField δ a))

private theorem signedRead_ae (δ a : ℝ) (ha : |a| ≤ δ) (v : Raw) :
    signedRead δ a ha v =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ signedRatio δ a z • signedShear a (v z) := by
  filter_upwards [Lp.operatorMultiplication_ae
    ((signedField_memLp ha).toLp (signedField δ a)) v,
    (signedField_memLp ha).coeFn_toLp] with z hz hc
  rw [show signedRead δ a ha v z =
    ((signedField_memLp ha).toLp (signedField δ a)) z (v z) from hz, hc]
  rfl

private theorem norm_signedRead_le (δ a : ℝ) (ha : |a| ≤ δ) (v : Raw) :
    ‖signedRead δ a ha v‖ ≤ (1 + |a|) * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [signedRead_ae δ a ha v] with z hz
  rw [hz, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (signedRatio_bound ha z) (norm_nonneg _)).trans
    (by simpa only [one_mul] using signedShear_bound a (v z))

private theorem signedRead_realizes {δ a : ℝ} (ha : |a| ≤ δ)
    (ξ : ℝ × ℝ → CornerCoordinates) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (v : Raw) (hv : (v : ℝ × ℝ → Jet)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    signedRead δ a ha v =ᵐ[volume.restrict Floer.openStrip]
      stripJet 0 (fun z ↦ Real.exp (a * z.1) • ξ z) := by
  filter_upwards [signedRead_ae δ a ha v, hv,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz hvz hzin
  have hzs : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hzin
  have hdw := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul a).exp
  have hdξ := (hξ.differentiableOn (by norm_num) z hzs).hasFDerivWithinAt
  have hD := (hdw.hasFDerivWithinAt.smul hdξ).fderivWithin
    (uniqueDiffOn_closedStrip z hzs)
  simp only [Pi.smul_def'] at hD
  have hs : fderivWithin ℝ (fun w ↦ Real.exp (a * w.1) • ξ w) Floer.closedStrip z (1, 0) =
      Real.exp (a * z.1) •
        (fderivWithin ℝ ξ Floer.closedStrip z (1, 0) + a • ξ z) := by
    rw [hD]
    simp [smul_add, smul_smul, mul_comm, add_comm]
  have ht : fderivWithin ℝ (fun w ↦ Real.exp (a * w.1) • ξ w) Floer.closedStrip z (0, 1) =
      Real.exp (a * z.1) • fderivWithin ℝ ξ Floer.closedStrip z (0, 1) := by
    rw [hD]
    simp
  have hscale : signedRatio δ a z * Real.exp (δ * |z.1|) = Real.exp (a * z.1) := by
    rw [signedRatio, ← Real.exp_add]
    congr 1
    ring
  rw [hz, hvz]
  change signedRatio δ a z • signedShear a (Real.exp (δ * |z.1|) •
    (ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
      fderivWithin ℝ ξ Floer.closedStrip z (0, 1))) = _
  rw [map_smul, smul_smul, hscale, signedShear_apply]
  simp only [stripJet, zero_mul, Real.exp_zero, one_smul, hs, ht, Prod.smul_mk]

/-- The literal growing raw norm controls exponentially weighted pointwise values,
uniformly on the entire closed strip, for every smooth represented section. -/
theorem exists_strip_weighted_value_bound (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ξ : ℝ × ℝ → CornerCoordinates)
        (v : Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates) 4
          (volume.restrict Floer.openStrip)),
        ContDiffOn ℝ 1 ξ Floer.closedStrip →
        (v : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
          =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
        ∀ z ∈ Floer.closedStrip, Real.exp (δ * |z.1|) * ‖ξ z‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hb⟩ := exists_strip_value_bound 0 le_rfl
  refine ⟨C * (1 + δ), mul_nonneg hC (by positivity), fun ξ v hξ hv z hz ↦ ?_⟩
  have hbound (a : ℝ) (ha : |a| ≤ δ) :
      Real.exp (a * z.1) * ‖ξ z‖ ≤ C * (1 + |a|) * ‖v‖ := by
    have hw : ContDiff ℝ 1 (fun w : ℝ × ℝ ↦ Real.exp (a * w.1)) := by fun_prop
    have h := hb (fun w ↦ Real.exp (a * w.1) • ξ w) (signedRead δ a ha v)
      (hw.contDiffOn.smul hξ) (signedRead_realizes ha ξ hξ v hv) z hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
    exact h.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (norm_signedRead_le δ a ha v) hC)
  by_cases hs : 0 ≤ z.1
  · simpa only [abs_of_nonneg hδ, abs_of_nonneg hs] using
      hbound δ (by rw [abs_of_nonneg hδ])
  · have hs' : z.1 ≤ 0 := le_of_not_ge hs
    simpa only [abs_neg, abs_of_nonneg hδ, abs_of_nonpos hs', mul_neg, neg_mul] using
      hbound (-δ) (by rw [abs_neg, abs_of_nonneg hδ])

private theorem signedRead_mem_completion (δ a : ℝ) (ha : |a| ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (v : StripW1p δ planes 4) : signedRead δ a ha v.val ∈ StripW1p 0 planes 4 := by
  let S := (StripW1p 0 planes 4).comap (signedRead δ a ha).toLinearMap
  have hS : IsClosed (S : Set Raw) :=
    (Submodule.isClosed_topologicalClosure _).preimage (signedRead δ a ha).continuous
  have hspan : Submodule.span ℝ (stripCore δ planes 4) ≤ S := by
    apply Submodule.span_le.mpr
    rintro w ⟨ξ, hξ, hsupp, hplanes, hreal⟩
    have hw : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ Real.exp (a * z.1)) := by fun_prop
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨(fun z ↦ Real.exp (a * z.1) • ξ z), hw.contDiffOn.smul hξ,
      HasCompactSupport.smul_left (f := fun z : ℝ × ℝ ↦ Real.exp (a * z.1)) hsupp,
      ?_, signedRead_realizes ha ξ (hξ.of_le (by simp)) w hreal⟩
    intro s
    exact ⟨(planes false s).smul_mem _ (hplanes s).1,
      (planes true s).smul_mem _ (hplanes s).2⟩
  exact Submodule.topologicalClosure_minimal _ hspan hS v.property

/-- Actual signed end reading from the growing completion into the unweighted
literal V2 completion, with the same curved boundary planes. -/
def signedStripReading (δ a : ℝ) (ha : |a| ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ CornerCoordinates) :
    StripW1p δ planes 4 →L[ℝ] StripW1p 0 planes 4 :=
  ((signedRead δ a ha).comp (StripW1p δ planes 4).subtypeL).codRestrict _
    (signedRead_mem_completion δ a ha planes)

/-- The signed reading is bounded in the actual source and target raw norms. -/
theorem norm_signedStripReading_le (δ a : ℝ) (ha : |a| ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ CornerCoordinates) (v : StripW1p δ planes 4) :
    ‖signedStripReading δ a ha planes v‖ ≤ (1 + |a|) * ‖v‖ :=
  norm_signedRead_le δ a ha v.val

/-- The reading is precisely the jet of the signed weighted section on every
smooth represented input, including the scalar derivative correction. -/
theorem signedStripReading_realizes (δ a : ℝ) (ha : |a| ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ CornerCoordinates) (v : StripW1p δ planes 4)
    (ξ : ℝ × ℝ → CornerCoordinates) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (hreal : (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    ((signedStripReading δ a ha planes v).val :
      ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
        =ᵐ[volume.restrict Floer.openStrip]
          stripJet 0 (fun z ↦ Real.exp (a * z.1) • ξ z) :=
  signedRead_realizes ha ξ hξ v.val hreal

end JainFirst.Native.Slice.Block
