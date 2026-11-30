module

public import JainFirst.StripGluingWeak
import TauCeti.MeasureTheory.Measure.Haar.Prod
import all JainFirst.StripGluingEquation
import all JainFirst.StripGluingLp

/-!
# The equation of a completed strip correction

A zero of the actual Sobolev section is a weak solution of the full coordinate equation.
The weak derivative and the equation are identified without assuming a classical jet
representative. This supplies the analytic input to the existing elliptic bootstrap;
ellipticity and adapted geometric charts are separate conditions.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open TauCeti.StripSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {F₀ F₁ : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The weak derivative of a base map plus a completed correction. -/
def stripWeakDerivative (w : ℝ × ℝ → V) (x : Sobolev.W1p F₀ F₁ p)
    (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] V :=
  fderiv ℝ w z + Sobolev.jetDerivativeL (x.1 z)

/-- Adding the canonical completed correction to a `C¹` base gives a genuine weakly
differentiable map, with precisely the reconstructed derivative. -/
theorem hasWeakFDerivOn_stripCorrection (hp : 2 < p) (hpt : p ≠ ∞)
    {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w (univ ×ˢ Icc (0 : ℝ) 1))
    (x : Sobolev.W1p F₀ F₁ p) :
    HasWeakFDerivOn volume ⟨univ ×ˢ Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo⟩
      (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) (stripWeakDerivative w x) := by
  have hw' : ContDiffOn ℝ 1 w
      (⟨univ ×ˢ Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo⟩ : Opens (ℝ × ℝ)) :=
    hw.mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  exact hw'.hasWeakFDerivOn_fderiv.add
    (Sobolev.hasWeakFDerivOn_planeRepresentative F₀ F₁ hp hpt x)

/-- The full coordinate expression evaluated with the weak derivative of a correction.
Its almost-everywhere value equals the Sobolev equation even for nonclassical increments. -/
theorem stripEquation_ae_weakCoordinateOperator (hp : 2 < p) (hpt : p ≠ ∞)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {w : ℝ × ℝ → V}
    (hA : Continuous (uncurry A)) (hG : Continuous (uncurry G))
    (hw : AEStronglyMeasurable w stripMeasure)
    (hb : AEStronglyMeasurable (fun z ↦ fderiv ℝ w z (0, 1)) stripMeasure)
    {B C : ℝ} {K L : ℝ≥0} (hB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hC : ∀ z y, ‖A z y‖ ≤ C) (hAL : ∀ z, LipschitzWith K (A z))
    (hGL : ∀ z, LipschitzWith L (G z)) (residual : StripEquationLp (V := V) p)
    (hresidual : residual =ᵐ[stripMeasure] coordinateOperator A G w)
    (x : Sobolev.W1p F₀ F₁ p) :
    stripEquation A G w (fun z ↦ fderiv ℝ w z (0, 1)) residual x =ᵐ[stripMeasure]
      fun z ↦ stripWeakDerivative w x z (1, 0) +
        A z (w z + planeRepresentativeL F₀ F₁ p x z)
          (stripWeakDerivative w x z (0, 1)) +
        G z (w z + planeRepresentativeL F₀ F₁ p x z) := by
  have hs := Nonlinear.quasilinearSection_apply_ae (planeRepresentativeL_ae F₀ F₁ p hp hpt)
    hA hG hw hb hB hC hAL hGL x
  filter_upwards [hs, hresidual,
    Lp.coeFn_add residual (Nonlinear.quasilinearSection (planeRepresentativeL F₀ F₁ p)
      A G w (fun z ↦ fderiv ℝ w z (0, 1)) x)] with z hz hr ha
  change (residual + Nonlinear.quasilinearSection (planeRepresentativeL F₀ F₁ p)
    A G w (fun z ↦ fderiv ℝ w z (0, 1)) x) z = _
  rw [ha, Pi.add_apply, hr, hz]
  simp only [coordinateOperator, stripWeakDerivative, add_apply,
    Sobolev.jetDerivativeL_apply, one_smul, zero_smul, add_zero, zero_add]
  abel

/-- A zero in the completed jet space satisfies the full coordinate equation weakly.
No hypothesis asserting equality with the jet of a classical correction is used. -/
theorem stripEquation_zero_weakEquation (hp : 2 < p) (hpt : p ≠ ∞)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {w : ℝ × ℝ → V}
    (hA : Continuous (uncurry A)) (hG : Continuous (uncurry G))
    (hw : ContDiffOn ℝ 1 w (univ ×ˢ Icc (0 : ℝ) 1))
    (hb : AEStronglyMeasurable (fun z ↦ fderiv ℝ w z (0, 1)) stripMeasure)
    {B C : ℝ} {K L : ℝ≥0} (hB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hC : ∀ z y, ‖A z y‖ ≤ C) (hAL : ∀ z, LipschitzWith K (A z))
    (hGL : ∀ z, LipschitzWith L (G z)) (residual : StripEquationLp (V := V) p)
    (hresidual : residual =ᵐ[stripMeasure] coordinateOperator A G w)
    (x : Sobolev.W1p F₀ F₁ p)
    (hx : stripEquation A G w (fun z ↦ fderiv ℝ w z (0, 1)) residual x = 0) :
    HasWeakFDerivOn volume ⟨univ ×ˢ Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo⟩
        (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) (stripWeakDerivative w x) ∧
      ∀ᵐ z ∂stripMeasure, stripWeakDerivative w x z (1, 0) +
        A z (w z + planeRepresentativeL F₀ F₁ p x z)
          (stripWeakDerivative w x z (0, 1)) +
        G z (w z + planeRepresentativeL F₀ F₁ p x z) = 0 := by
  refine ⟨hasWeakFDerivOn_stripCorrection hp hpt hw x, ?_⟩
  have he := stripEquation_ae_weakCoordinateOperator hp hpt hA hG
    (hw.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc))
    hb hB hC hAL hGL residual hresidual x
  rw [hx] at he
  exact he.symm.trans (Lp.coeFn_zero V p stripMeasure)

end JainFirst.StripGluing
