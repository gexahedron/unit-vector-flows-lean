module

public import JainFirst.Floer.V5.Native.Fredholm2Weights
public import JainFirst.PolygonFredholmExcision
import all JainFirst.StripGluingSobolev

/-!
# The shifted operator on the constructed weighted completion

The raw weighted Cauchy--Riemann operator is conjugate to `∂s + J ∂t - δ`.
A bounded two-sided inverse for the unshifted operator remains invertible when
`|δ| ‖Q‖ < 1`; the two defects are estimated on the very same completion.

The unshifted inverse is an explicit hypothesis, not a Fredholm or spectral-gap
certificate inferred from transversality. Constructing that inverse at exponent
four for the geometric transverse asymptotic problem remains open.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def shiftedJetRead (δ : ℝ) (J : V →L[ℝ] V) : V × V × V →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) +
    J.comp ((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))) - δ • ContinuousLinearMap.fst ℝ V (V × V)

variable (δ : ℝ) (F₀ F₁ : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The bounded shifted asymptotic expression on the existing unweighted strip domain. -/
def shiftedStripDbar (J : V →L[ℝ] V) :
    StripGluing.Sobolev.W1p F₀ F₁ p →L[ℝ] Lp V p stripMeasure :=
  ((shiftedJetRead δ J).compLpL p stripMeasure).comp
    (StripGluing.Sobolev.W1p F₀ F₁ p).subtypeL

/-- The raw Cauchy--Riemann expression on exponentially weighted jets. -/
def weightedStripDbar (J : V →L[ℝ] V) :
    weightedStrip δ F₀ F₁ p →L[ℝ] Lp V p stripMeasure :=
  ((shiftedJetRead 0 J).compLpL p stripMeasure).comp
    (weightedStrip δ F₀ F₁ p).subtypeL

/-- Exponential coordinates give the exact shifted completed operator, with its minus sign. -/
theorem weightedStripDbar_conjugacy (J : V →L[ℝ] V) :
    weightedStripDbar δ F₀ F₁ p J =
      (shiftedStripDbar δ F₀ F₁ p J).comp
        (weightedStripEquiv δ F₀ F₁ p).toContinuousLinearMap := by
  ext1 x
  apply Lp.ext
  filter_upwards [(shiftedJetRead (V := V) 0 J).coeFn_compLpL x.1,
    (shiftedJetRead δ J).coeFn_compLpL (weightedStripEquiv δ F₀ F₁ p x).1,
    weightedStripEquiv_ae δ F₀ F₁ p x] with z h₀ hδ he
  change ((shiftedJetRead 0 J).compLpL p stripMeasure x.1) z =
    ((shiftedJetRead δ J).compLpL p stripMeasure
      (weightedStripEquiv δ F₀ F₁ p x).1) z
  rw [h₀, hδ, he]
  simp [shiftedJetRead]
  module

/-- The shifted operator differs from the unshifted one by exactly `-δ` times value reading. -/
theorem shiftedStripDbar_eq (J : V →L[ℝ] V) :
    shiftedStripDbar δ F₀ F₁ p J = shiftedStripDbar 0 F₀ F₁ p J -
      δ • StripGluing.Sobolev.valueL F₀ F₁ p := by
  have he : shiftedJetRead δ J = shiftedJetRead 0 J +
      (-δ) • ContinuousLinearMap.fst ℝ V (V × V) := by
    dsimp [shiftedJetRead]
    module
  rw [shiftedStripDbar, he, ContinuousLinearMap.add_compLpL,
    ContinuousLinearMap.smul_compLpL, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp]
  change shiftedStripDbar 0 F₀ F₁ p J + (-δ) • StripGluing.Sobolev.valueL F₀ F₁ p = _
  module

private theorem norm_stripValue_le_one : ‖StripGluing.Sobolev.valueL F₀ F₁ p‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure x.1‖ ≤ 1 * ‖x‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL x.1] with z hz
  rw [hz, one_mul]
  exact norm_fst_le _

variable [CompleteSpace V]

/-- An actual two-sided unshifted inverse gives a shifted inverse below its quantitative
radius. Both inverse defects are proved; a right inverse alone is not a hypothesis substitute. -/
theorem shiftedStripDbar_isInvertible_of_inverse (J : V →L[ℝ] V)
    (Q : Lp V p stripMeasure →L[ℝ] StripGluing.Sobolev.W1p F₀ F₁ p)
    (hleft : Q.comp (shiftedStripDbar 0 F₀ F₁ p J) =
      ContinuousLinearMap.id ℝ (StripGluing.Sobolev.W1p F₀ F₁ p))
    (hright : (shiftedStripDbar 0 F₀ F₁ p J).comp Q =
      ContinuousLinearMap.id ℝ (Lp V p stripMeasure))
    (hsmall : |δ| * ‖Q‖ < 1) : (shiftedStripDbar δ F₀ F₁ p J).IsInvertible := by
  have hl : Q.comp (shiftedStripDbar δ F₀ F₁ p J) - ContinuousLinearMap.id ℝ _ =
      (-δ) • Q.comp (StripGluing.Sobolev.valueL F₀ F₁ p) := by
    rw [shiftedStripDbar_eq, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul,
      hleft]
    module
  have hr : (shiftedStripDbar δ F₀ F₁ p J).comp Q - ContinuousLinearMap.id ℝ _ =
      (-δ) • (StripGluing.Sobolev.valueL F₀ F₁ p).comp Q := by
    rw [shiftedStripDbar_eq, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
      hright]
    module
  apply PolygonFredholm.isInvertible_of_two_approx _ Q
  · rw [hl, norm_smul, Real.norm_eq_abs, abs_neg]
    calc
      _ ≤ |δ| * (‖Q‖ * ‖StripGluing.Sobolev.valueL F₀ F₁ p‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
      _ ≤ |δ| * ‖Q‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_stripValue_le_one F₀ F₁ p) (norm_nonneg Q))
          (abs_nonneg δ)
      _ < 1 := hsmall
  · rw [hr, norm_smul, Real.norm_eq_abs, abs_neg]
    calc
      _ ≤ |δ| * (‖StripGluing.Sobolev.valueL F₀ F₁ p‖ * ‖Q‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
      _ ≤ |δ| * ‖Q‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_stripValue_le_one F₀ F₁ p) (norm_nonneg Q))
          (abs_nonneg δ)
      _ < 1 := hsmall

/-- The same explicit unshifted inverse constructs invertibility on the raw weighted
completion, through the proved exponential coordinate equivalence. -/
theorem weightedStripDbar_isInvertible_of_inverse (J : V →L[ℝ] V)
    (Q : Lp V p stripMeasure →L[ℝ] StripGluing.Sobolev.W1p F₀ F₁ p)
    (hleft : Q.comp (shiftedStripDbar 0 F₀ F₁ p J) =
      ContinuousLinearMap.id ℝ (StripGluing.Sobolev.W1p F₀ F₁ p))
    (hright : (shiftedStripDbar 0 F₀ F₁ p J).comp Q =
      ContinuousLinearMap.id ℝ (Lp V p stripMeasure))
    (hsmall : |δ| * ‖Q‖ < 1) : (weightedStripDbar δ F₀ F₁ p J).IsInvertible := by
  rw [weightedStripDbar_conjugacy, ContinuousLinearMap.isInvertible_comp_equiv]
  exact shiftedStripDbar_isInvertible_of_inverse δ F₀ F₁ p J Q hleft hright hsmall

/-- The constructed weighted inverse also proves Fredholmness and index zero; neither
Fredholmness nor an index equality is required of the geometric application. -/
theorem weightedStripDbar_isFredholm_index_of_inverse (J : V →L[ℝ] V)
    (Q : Lp V p stripMeasure →L[ℝ] StripGluing.Sobolev.W1p F₀ F₁ p)
    (hleft : Q.comp (shiftedStripDbar 0 F₀ F₁ p J) =
      ContinuousLinearMap.id ℝ (StripGluing.Sobolev.W1p F₀ F₁ p))
    (hright : (shiftedStripDbar 0 F₀ F₁ p J).comp Q =
      ContinuousLinearMap.id ℝ (Lp V p stripMeasure))
    (hsmall : |δ| * ‖Q‖ < 1) :
    (weightedStripDbar δ F₀ F₁ p J).IsFredholm ∧
      (weightedStripDbar δ F₀ F₁ p J).index = 0 := by
  have h := weightedStripDbar_isInvertible_of_inverse δ F₀ F₁ p J Q hleft hright hsmall
  exact ⟨h.isFredholm, ContinuousLinearMap.index_eq_zero_of_bijective _ h.bijective⟩

end JainFirst.Floer.V5.Native
