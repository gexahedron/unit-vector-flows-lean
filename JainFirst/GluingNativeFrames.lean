module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Residual frames and regularity transport

A state-dependent residual frame contributes its derivative times the residual to
the linearization. That term vanishes at a solution, but generally not at the
preglued map. At a zero, surjectivity and Fredholmness transport through the genuine
continuous linear equivalence. A bounded varying frame also transports actual `Lᵖ`
residuals with the required norm estimate.
-/

public noncomputable section

open Function Filter MeasureTheory
open scoped ENNReal Topology

namespace JainFirst.StripGluing

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The exact derivative in a state-dependent residual frame, including the term
which is nonzero at a preglued map with a nonzero residual. -/
theorem hasFDerivAt_framedSection {f : X → Y} {x : X} {D : X →L[ℝ] Y}
    (e : X → Y ≃L[ℝ] Z) {de : X →L[ℝ] Y →L[ℝ] Z}
    (he : HasFDerivAt (fun x ↦ (e x).toContinuousLinearMap) de x)
    (hf : HasFDerivAt f D x) :
    HasFDerivAt (fun y ↦ e y (f y))
      ((e x).toContinuousLinearMap.comp D + de.flip (f x)) x :=
  he.clm_apply hf

/-- At a genuine solution, the derivative is the original derivative followed by
the frame. The residual-dependent term is discharged by the zero equation. -/
theorem hasFDerivAt_framedSection_of_zero {f : X → Y} {x : X} {D : X →L[ℝ] Y}
    (e : X → Y ≃L[ℝ] Z) {de : X →L[ℝ] Y →L[ℝ] Z}
    (he : HasFDerivAt (fun x ↦ (e x).toContinuousLinearMap) de x)
    (hf : HasFDerivAt f D x) (hx : f x = 0) :
    HasFDerivAt (fun y ↦ e y (f y)) ((e x).toContinuousLinearMap.comp D) x := by
  simpa only [hx, map_zero, add_zero] using hasFDerivAt_framedSection e he hf

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Invertible residual frames preserve exactly the zero set. -/
theorem framedSection_zero_iff (e : X → Y ≃L[ℝ] Z) (f : X → Y) (x : X) :
    e x (f x) = 0 ↔ f x = 0 :=
  (e x).map_eq_zero_iff

/-- Surjectivity of the derivative transports through the actual residual frame. -/
theorem surjective_framedLinearization_iff (e : Y ≃L[ℝ] Z) (D : X →L[ℝ] Y) :
    Surjective (e.toContinuousLinearMap.comp D) ↔ Surjective D := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (e y)
    exact ⟨x, e.injective hx⟩
  · exact fun h ↦ e.surjective.comp h

/-- Fredholmness is unchanged by a genuine bounded invertible residual frame. -/
theorem isFredholm_framedLinearization_iff (e : Y ≃L[ℝ] Z) (D : X →L[ℝ] Y) :
    (e.toContinuousLinearMap.comp D).IsFredholm ↔ D.IsFredholm :=
  ContinuousLinearMap.isFredholm_equiv_comp

section Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- A bounded varying frame transports a residual to an actual `Lᵖ` element.
The coefficient acts on the chosen measurable representative and the output is
identified almost everywhere; no representative equality is asserted pointwise. -/
theorem exists_framedResidualLp (r : Lp Y p μ) (T : α → Y →L[ℝ] Z)
    {C : ℝ} (hT : ∀ᵐ a ∂μ, ‖T a‖ ≤ C)
    (hmeas : AEStronglyMeasurable (fun a ↦ T a (r a)) μ) :
    ∃ s : Lp Z p μ, s =ᵐ[μ] (fun a ↦ T a (r a)) ∧ ‖s‖ ≤ C * ‖r‖ := by
  have hbound : ∀ᵐ a ∂μ, ‖T a (r a)‖ ≤ C * ‖r a‖ := by
    filter_upwards [hT] with a ha
    exact ((T a).le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hmem := (Lp.memLp r).of_le_mul hmeas hbound
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [hbound, hmem.coeFn_toLp] with a ha he
  rwa [he]

/-- An invertible varying residual frame loses no weak zero when it is represented
in `Lᵖ`. This is the almost-everywhere counterpart of `framedSection_zero_iff`. -/
theorem framedResidualLp_zero_iff (r : Lp Y p μ) (s : Lp Z p μ)
    (e : α → Y ≃L[ℝ] Z) (hs : s =ᵐ[μ] fun a ↦ e a (r a)) :
    s = 0 ↔ r = 0 := by
  constructor
  · intro hz
    apply Lp.ext
    filter_upwards [hs, Lp.coeFn_zero Z p μ, Lp.coeFn_zero Y p μ] with a ha hs₀ hr₀
    rw [hz, hs₀] at ha
    rw [hr₀]
    exact ((e a).map_eq_zero_iff.mp ha.symm)
  · intro hz
    apply Lp.ext
    filter_upwards [hs, Lp.coeFn_zero Y p μ, Lp.coeFn_zero Z p μ] with a ha hr₀ hs₀
    rw [hz, hr₀] at ha
    simpa only [Pi.zero_apply, map_zero, hs₀] using ha

end Lp

end JainFirst.StripGluing
