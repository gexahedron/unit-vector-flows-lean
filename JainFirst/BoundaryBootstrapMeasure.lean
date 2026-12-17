module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Complex.ReImTopology

public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Measure facts for weak reflection across a real edge

A horizontal line is null, and cutting off a locally integrable function along a
set preserves local integrability when control is given up to its closure.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Filter

/-- Almost every complex number has nonzero imaginary part. -/
theorem Complex.ae_im_ne_zero : ∀ᵐ z : ℂ, z.im ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.1 (Complex.volume_setOf_im_eq 0)

namespace Complex

open scoped ComplexConjugate

/-- An integral over `ℂ` is the integral over the open upper half-plane of the function plus its
composition with conjugation: the real axis is null and `z ↦ conj z` preserves the measure. -/
theorem integral_eq_setIntegral_add_comp_conj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E} (hf : Integrable f) :
    ∫ z, f z = ∫ z in {z : ℂ | 0 < z.im}, (f z + f (starRingEnd ℂ z)) := by
  have hH : MeasurableSet {z : ℂ | 0 ≤ z.im} := measurableSet_le measurable_const measurable_im
  have hpre : (conjLIE : ℂ → ℂ) ⁻¹' {z : ℂ | 0 ≤ z.im}ᶜ = {z : ℂ | 0 < z.im} := by
    ext z
    simp
  rw [integral_add (g := fun z => f (starRingEnd ℂ z)) hf.integrableOn
      (conjLIE.measurePreserving.integrable_comp_of_integrable hf).integrableOn,
    ← integral_add_compl hH hf,
    setIntegral_congr_set (setOf_le_im_ae_eq 0),
    ← conjLIE.measurePreserving.setIntegral_preimage_emb
      conjLIE.toHomeomorph.measurableEmbedding f {z : ℂ | 0 ≤ z.im}ᶜ, hpre]
  simp only [conjLIE_apply]

/-- The planar measure of a rectangle `s ×ℂ t` is the product of the lengths of its sides. -/
@[simp]
theorem volume_reProdIm (s t : Set ℝ) : volume (s ×ℂ t) = volume s * volume t := by
  have h := volume_preserving_equiv_real_prod.measure_preimage_equiv (s ×ˢ t)
  rw [Measure.volume_eq_prod, Measure.prod_prod] at h
  rwa [← preimage_equivRealProd_prod]

/-- The planar measure of a closed rectangle `[a, b] × [c, d]`, as a real number. -/
theorem volume_real_reProdIm_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (Icc a b ×ℂ Icc c d) = (b - a) * (d - c) := by
  rw [measureReal_def, volume_reProdIm, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

end Complex

namespace MeasureTheory.LocallyIntegrableOn

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] {μ : Measure X} {f : X → F} {s t : Set X}

/-- A function locally integrable on `s` up to the closure of a null-measurable set `t`, cut off
to `t`, is locally integrable on `s`. -/
theorem indicator_of_closure (hf : LocallyIntegrableOn f (s ∩ closure t) μ)
    (ht : NullMeasurableSet t μ) : LocallyIntegrableOn (t.indicator f) s μ := by
  intro x hx
  by_cases h : x ∈ closure t
  · obtain ⟨u, hu, hfu⟩ := hf x ⟨hx, h⟩
    rw [nhdsWithin_inter', Filter.mem_inf_principal] at hu
    refine ⟨_, hu, (integrableOn_indicator_iff ht).2 (hfu.mono_set ?_)⟩
    rintro z ⟨hz, hzu⟩
    exact hzu (subset_closure hz)
  · refine ⟨(closure t)ᶜ, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h),
      (integrableOn_indicator_iff ht).2 (integrableOn_empty.mono_set ?_)⟩
    rintro z ⟨hz, hz'⟩
    exact hz' (subset_closure hz)

end MeasureTheory.LocallyIntegrableOn

namespace TauCeti

/-- Almost every point of the interior of a half-disc has positive imaginary part. -/
theorem ae_restrict_interior_inter_setOf_im_nonneg_im_pos (Ω : Opens ℂ) :
    ∀ᵐ z ∂volume.restrict (Opens.interior ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) : Set ℂ),
      0 < z.im := by
  refine (ae_restrict_iff' (Opens.interior _).isOpen.measurableSet).2
    (.of_forall fun z hz => ?_)
  rw [Opens.coe_interior, interior_inter_setOf_im_nonneg Ω.isOpen] at hz
  exact hz.2

end TauCeti
