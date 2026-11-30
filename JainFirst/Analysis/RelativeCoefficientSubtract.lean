module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Subtracting the reference parameter in the same open coefficient domain. -/

public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Analysis

variable {P X V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Freeze the Banach parameter while keeping the prescribed coefficient domain. -/
theorem contDiffOn_coeff_freeze (reference : P) {U : Set X} {f : P × X → V}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun x : X ↦ f (reference, x)) U :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ ⟨mem_univ _, hx⟩)

/-- Subtract the value at the reference parameter. -/
def relativeCoefficientSubtract (reference : P) (f : P × X → V) (q : P × X) : V :=
  f q - f (reference, q.2)

theorem contDiffOn_relativeCoefficientSubtract (reference : P) {U : Set X} {f : P × X → V}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (relativeCoefficientSubtract reference f) (univ ×ˢ U) := by
  exact hf.sub ((contDiffOn_coeff_freeze reference hf).comp contDiff_snd.contDiffOn (fun _ h ↦ h.2))

/-- Read a zeroth-order relative coefficient as the action on its scalar weight. -/
def relativeValueCoefficient (reference : P) (f : P × X → V) (q : P × X) : ℝ →L[ℝ] V :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (relativeCoefficientSubtract reference f q)

theorem contDiffOn_relativeValueCoefficient (reference : P) {U : Set X} {f : P × X → V}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (relativeValueCoefficient reference f) (univ ×ˢ U) :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ V) (1 : ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn
    (contDiffOn_relativeCoefficientSubtract reference hf)

end JainFirst.Analysis
