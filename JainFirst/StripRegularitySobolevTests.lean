module

public import JainFirst.StripGluingSobolev
import all JainFirst.StripGluingSobolev

/-!
# Interior test sections in the GLU2 strip completion

This file reuses GLU2's actual `W1p` domain and its test-section inclusion.
Compactly supported interior tests satisfy every pair of linear boundary-plane
conditions and enter that completion with their actual value/derivative jet.
There is no Fredholm or index construction in this file.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti TopologicalSpace
open TauCeti.StripSobolev
open scoped ENNReal

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every compactly supported `C²` field in the open strip is a boundary test
section for any pair of real boundary planes. -/
theorem mem_stripTestSection_of_interiorSupport (F₀ F₁ : Submodule ℝ V)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 2 ξ) (hc : HasCompactSupport ξ)
    (hs : tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1) : ξ ∈ testSection F₀ F₁ := by
  have hzero {z : ℝ × ℝ} (hz : z ∉ univ ×ˢ Ioo (0 : ℝ) 1) : ξ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hs h))
  obtain ⟨R, hR⟩ := hc.isCompact.exists_bound_of_continuousOn
    (continuous_fst.continuousOn : ContinuousOn (fun z : ℝ × ℝ ↦ z.1) (tsupport ξ))
  refine mem_testSection_iff.2 ⟨hξ, fun s ↦ ?_, fun s ↦ ?_, R + 1, fun s t hst ↦ ?_⟩
  · rw [hzero (by simp)]
    exact F₀.zero_mem
  · rw [hzero (by simp)]
    exact F₁.zero_mem
  · apply image_eq_zero_of_notMem_tsupport
    intro hz
    have h := hR (s, t) hz
    simp only [Real.norm_eq_abs] at h
    linarith

/-- Interior test sections lift to GLU2's `W¹,ᵖ` completion with exactly their
classical jet, for every `1 ≤ p ≤ ∞`. -/
theorem exists_stripW1p_interiorTest (F₀ F₁ : Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 2 ξ) (hc : HasCompactSupport ξ)
    (hs : tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1) :
    ∃ x : JainFirst.StripGluing.Sobolev.W1p F₀ F₁ p,
      x.val =ᵐ[stripMeasure] jet ξ := by
  let ξb : testSection F₀ F₁ :=
    ⟨ξ, mem_stripTestSection_of_interiorSupport F₀ F₁ hξ hc hs⟩
  refine ⟨JainFirst.StripGluing.Sobolev.toW1p F₀ F₁ p ξb, ?_⟩
  obtain ⟨-, -, -, R, hR⟩ := mem_testSection_iff.1 ξb.property
  exact (memLp_jet_of_contDiff (contDiff_one_of_mem_testSection ξb.property) hR).coeFn_toLp

end JainFirst.UREG
