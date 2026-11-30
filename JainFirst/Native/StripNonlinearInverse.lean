module

public import JainFirst.Native.StripNonlinearSection
public import JainFirst.Native.BlockF2CompatibleStripInverse

/-!
# The genuine stationary nonlinear derivative is invertible

The native constant-strip inverse applies to the derivative of the constructed
nonlinear section. The weight interval depends only on the limiting compatible
structure and transverse Lagrangian planes, not on the value reader or the
nonlinear coordinate coefficient away from the origin.
-/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SymplecticForm V} {J : AlmostComplexStructure V} {F₀ F₁ : Submodule ℝ V}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁ F₀)

/-- One weight interval gives the actual nonlinear derivative a bounded inverse,
Fredholmness, surjectivity and index zero in the original completed norm. -/
theorem exists_smallWeight_stripNonlinearSection_invertible
    (hc : form.Compatible J) (h₀ : form.IsLagrangian F₀) (h₁ : form.IsLagrangian F₁)
    (htrans : Disjoint F₀ F₁) :
    ∃ ε > (0 : ℝ), ∀ (δ : ℝ), |δ| < ε →
      ∀ (R : StripW1p δ planes 4 →L[ℝ] (ℝ × ℝ →ᵇ V))
        (G : V → V →L[ℝ] V) (r : ℝ) (_hr : 0 < r)
        (hG : ContDiffOn ℝ ∞ G (ball 0 r)),
        G 0 = J.toLinearMap.toContinuousLinearMap →
        let D := fderiv ℝ (stripNonlinearSection δ planes 4 R G r hG.continuousOn) 0
        D.IsInvertible ∧ D.IsFredholm ∧ Surjective D ∧ D.index = 0 := by
  obtain ⟨ε, hε, hinv⟩ := exists_smallWeight_stripConstantPrincipal_isInvertible hc h₀ h₁ htrans
  refine ⟨ε, hε, fun δ hδ R G r hr hG hcenter ↦ ?_⟩
  dsimp only
  rw [(hasFDerivAt_stripNonlinearSection_zero δ planes 4 R hr hG).fderiv, hcenter]
  have hi := hinv δ hδ
  obtain ⟨hF, hB⟩ := ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp hi
  exact ⟨hi, hF, hB.surjective, ContinuousLinearMap.index_eq_zero_of_bijective _ hB⟩

end JainFirst.Native.Slice.Block
