module

public import JainFirst.StripGluingOperator
public import JainFirst.StripRegularitySobolevTests
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.Analysis.Distribution.TestFunction.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The complex-coordinate realization of the strip test operator

The open complex strip and GLU2's closed real strip carry isometric `Lᵖ` spaces:
the two boundary lines have measure zero. The concrete completed jet operator, transported
by that isometry, contains every smooth interior test with its exact classical operator
value. This discharges the test-lift input of UREG2 for these coefficient realizations.
Fredholmness and nonlinear differentiability are not asserted here.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace
open TauCeti.StripSobolev
open scoped ENNReal Distributions

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

/-- The interior of the unit-width strip in complex coordinates. -/
def openComplexStrip : Opens ℂ :=
  ⟨{z | z.im ∈ Ioo 0 1}, isOpen_Ioo.preimage continuous_im⟩

/-- Removing the two boundary lines does not change the real strip measure. -/
theorem stripMeasure_eq_open :
    stripMeasure = (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo 0 1) := by
  rw [stripMeasure_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ, restrict_Ioo_eq_restrict_Icc]

/-- Complex real coordinates preserve the actual strip measures, including their
open versus closed boundary conventions. -/
theorem measurePreserving_stripCoordinates :
    MeasurePreserving Complex.measurableEquivRealProd
      ((volume : Measure ℂ).restrict openComplexStrip) stripMeasure := by
  have h := Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (by measurability : MeasurableSet ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1))
  rw [← stripMeasure_eq_open] at h
  have hs : Complex.measurableEquivRealProd ⁻¹'
      ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) = (openComplexStrip : Set ℂ) := by
    ext z
    simp [openComplexStrip]
  rwa [hs] at h

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The isometric change from GLU2's real strip `Lᵖ` space to the complex open strip. -/
def complexStripLpEquiv :
    Lp V p stripMeasure ≃ₗᵢ[ℝ] Lp V p ((volume : Measure ℂ).restrict openComplexStrip) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_stripCoordinates
    measurePreserving_stripCoordinates.symm
    (Eventually.of_forall Complex.measurableEquivRealProd.apply_symm_apply)

/-- The coordinate isometry is almost everywhere the ordinary real-coordinate substitution. -/
theorem complexStripLpEquiv_ae (x : Lp V p stripMeasure) :
    complexStripLpEquiv p x =ᵐ[volume.restrict openComplexStrip]
      fun z ↦ x (Complex.equivRealProdCLM z) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ x

/-- The first-order Cauchy--Riemann coefficient acting on a value/derivative jet. -/
def stripCRJetCoeff (J S : V →L[ℝ] V) : V × V × V →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) +
    J.comp ((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))) +
    S.comp (ContinuousLinearMap.fst ℝ V (V × V))

omit [Fact (1 ≤ p)] in
/-- The jet coefficient has the expected classical formula. -/
theorem stripCRJetCoeff_apply (J S : V →L[ℝ] V) (v : V × V × V) :
    stripCRJetCoeff J S v = v.2.1 + J v.2.2 + S v.1 := by
  simp [stripCRJetCoeff]

/-- GLU2's concrete completed strip operator in the complex-coordinate equation space. -/
def complexStripJetOperator (F₀ F₁ : Submodule ℝ V)
    (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure) :
    JainFirst.StripGluing.Sobolev.W1p F₀ F₁ p →L[ℝ]
      Lp V p ((volume : Measure ℂ).restrict openComplexStrip) :=
  (complexStripLpEquiv p).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (JainFirst.StripGluing.stripJetOperator p F₀ F₁ M)

/-- Every interior smooth test lifts to the actual completed strip realization with its
exact classical Cauchy--Riemann value. The sole coefficient identification is `hM`. -/
theorem exists_complexStripJetOperator_interiorTest (F₀ F₁ : Submodule ℝ V)
    (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure) (J S : ℂ → V →L[ℝ] V)
    (hM : ∀ᵐ z ∂stripMeasure,
      M z = stripCRJetCoeff (J (Complex.equivRealProdCLM.symm z))
        (S (Complex.equivRealProdCLM.symm z))) (φ : 𝓓(openComplexStrip, V)) :
    ∃ x : JainFirst.StripGluing.Sobolev.W1p F₀ F₁ p,
      complexStripJetOperator p F₀ F₁ M x =ᵐ[volume.restrict openComplexStrip]
        fun z ↦ fderiv ℝ (φ : ℂ → V) z 1 +
          J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z) := by
  let e := Complex.equivRealProdCLM
  let ξ : ℝ × ℝ → V := (φ : ℂ → V) ∘ e.symm
  have hξ : ContDiff ℝ 2 ξ := φ.contDiff.of_le (by norm_num) |>.comp e.symm.contDiff
  have hξc : HasCompactSupport ξ := φ.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph
  have hξs : tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1 := by
    intro z hz
    have h := φ.tsupport_subset
      (tsupport_comp_subset_preimage (φ : ℂ → V) e.symm.continuous hz)
    exact ⟨mem_univ _, h⟩
  obtain ⟨x, hx⟩ := exists_stripW1p_interiorTest F₀ F₁ p hξ hξc hξs
  refine ⟨x, ?_⟩
  have hjet := JainFirst.StripGluing.stripJetOperator_ae p F₀ F₁ M x
  have hmp := measurePreserving_stripCoordinates.quasiMeasurePreserving
  have hξe : ξ ∘ e = (φ : ℂ → V) := funext fun z ↦ by
    simp only [ξ, comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hecoord : (Complex.measurableEquivRealProd : ℂ → ℝ × ℝ) =
      Complex.equivRealProdCLM := by
    funext z
    simp only [Complex.measurableEquivRealProd_apply, Complex.equivRealProdCLM_apply]
  filter_upwards [complexStripLpEquiv_ae p
      (JainFirst.StripGluing.stripJetOperator p F₀ F₁ M x),
    hmp.ae_eq_comp hjet, hmp.ae_eq_comp hx, hmp.ae_eq_comp hM]
    with z he hj hxz hMz
  change (complexStripLpEquiv p (JainFirst.StripGluing.stripJetOperator p F₀ F₁ M x)) z = _
  simp only [comp_apply, hecoord] at hj hxz hMz
  rw [he, hj, hxz, hMz, ContinuousLinearEquiv.symm_apply_apply, stripCRJetCoeff_apply,
    jet_apply]
  have hs := fderiv_comp_equivRealProdCLM_one ξ z
  have ht := fderiv_comp_equivRealProdCLM_I ξ z
  rw [hξe] at hs ht
  simp only [stdComplexLineReal_eq, stdComplexLineImag_eq] at hs ht
  dsimp only
  rw [← hs, ← ht]
  simp only [ξ, e, comp_apply, ContinuousLinearEquiv.symm_apply_apply]

end JainFirst.UREG
