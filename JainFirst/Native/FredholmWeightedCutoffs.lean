module

public import JainFirst.Floer.V5.Native.Fredholm2Shift
public import JainFirst.Floer.V5.Native.FredholmInterior
import all JainFirst.Floer.V5.Native.Fredholm2Weights
import all JainFirst.Floer.V5.Native.Fredholm2Shift

/-!
# Cutoffs on the actual weighted strip domain

For every real weight `δ`, every `1 ≤ p ≤ ∞`, and every scalar `C²` cutoff `β`
with `|β| + |β'| ≤ K`, multiplication on the existing raw weighted completion has
norm at most `K`. Its almost-everywhere action is the full product rule on all
three jet entries. The bound does not grow with the weight. For finite-dimensional
fibres and `p > 2`, its commutator with the completed constant-principal CR operator
is compact whenever `β'` vanishes outside a finite longitudinal window.

The maps and their commutator are constructed here. No inverse, Fredholmness,
compactness, or completion-identification premise is used in these assertions.
They are local ingredients of polygon excision, not the polygon Fredholm theorem.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal

namespace JainFirst.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open JainFirst.Floer.V5.Native

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (δ : ℝ) (F₀ F₁ : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Multiplication on the weighted completion, including the longitudinal product rule. -/
def weightedMultiply (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K) :
    weightedStrip δ F₀ F₁ p →L[ℝ] weightedStrip δ F₀ F₁ p :=
  (weightedStripEquiv δ F₀ F₁ p).symm.toContinuousLinearMap.comp
    ((StripGluing.Sobolev.multiply F₀ F₁ p β hβ K hK).comp
      (weightedStripEquiv δ F₀ F₁ p).toContinuousLinearMap)

/-- Weighted multiplication has the actual raw product-rule jet, with no extra weight term. -/
theorem weightedMultiply_ae (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K) (x : weightedStrip δ F₀ F₁ p) :
    (weightedMultiply δ F₀ F₁ p β hβ K hK x).1 =ᵐ[stripMeasure]
      fun z ↦ (β z.1 • (x.1 z).1,
        β z.1 • (x.1 z).2.1 + deriv β z.1 • (x.1 z).1,
        β z.1 • (x.1 z).2.2) := by
  let y := StripGluing.Sobolev.multiply F₀ F₁ p β hβ K hK
    (weightedStripEquiv δ F₀ F₁ p x)
  have hinv := (weightJet (V := V) (-δ)).coeFn_compLpL y.1
  have hmul := StripGluing.Sobolev.multiply_ae F₀ F₁ p β hβ K hK
    (weightedStripEquiv δ F₀ F₁ p x)
  have hweight := weightedStripEquiv_ae δ F₀ F₁ p x
  change ((weightedStripEquiv δ F₀ F₁ p).symm y).1 =ᵐ[stripMeasure] _
  rw [coe_weightedStripEquiv_symm]
  filter_upwards [hinv, hmul, hweight] with z hi hm hw
  rw [hi]
  change y.1 z = _ at hm
  rw [hm, hw]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  swap
  · rfl
  change β z.1 • ((x.1 z).2.1 + δ • (x.1 z).1) +
    deriv β z.1 • (x.1 z).1 + (-δ) • (β z.1 • (x.1 z).1) = _
  simp only [smul_add, smul_smul, neg_mul, neg_smul]
  module

/-- The cutoff norm is bounded in raw weighted jets by `sup (|β| + |β'|)`. -/
theorem norm_weightedMultiply_le (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K) :
    ‖weightedMultiply δ F₀ F₁ p β hβ K hK‖ ≤ K := by
  have hK₀ : 0 ≤ K := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hK 0)
  apply ContinuousLinearMap.opNorm_le_bound _ hK₀
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul (f :=
    (weightedMultiply δ F₀ F₁ p β hβ K hK x).1) (g := x.1)
  filter_upwards [weightedMultiply_ae δ F₀ F₁ p β hβ K hK x] with z hz
  rw [hz]
  have h₀ : ‖(x.1 z).1‖ ≤ ‖x.1 z‖ := norm_fst_le _
  have hₛ : ‖(x.1 z).2.1‖ ≤ ‖x.1 z‖ :=
    (norm_fst_le _).trans (norm_snd_le _)
  have hₜ : ‖(x.1 z).2.2‖ ≤ ‖x.1 z‖ :=
    (norm_snd_le _).trans (norm_snd_le _)
  have hb : |β z.1| ≤ K := (le_add_of_nonneg_right (abs_nonneg _)).trans (hK z.1)
  simp only [Prod.norm_def, norm_smul, Real.norm_eq_abs]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |β z.1| * ‖x.1 z‖ + |deriv β z.1| * ‖x.1 z‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hₛ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
      _ = (|β z.1| + |deriv β z.1|) * ‖x.1 z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hK z.1) (norm_nonneg _)
  · exact (mul_le_mul_of_nonneg_left hₜ (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- The value component in the same raw weighted coordinates as the CR operator. -/
def weightedValueL : weightedStrip δ F₀ F₁ p →L[ℝ] Lp V p stripMeasure :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure).comp
    (weightedStrip δ F₀ F₁ p).subtypeL

/-- Reading the weighted value commutes exactly with the exponential coordinate change. -/
theorem weightedValueL_eq :
    weightedValueL δ F₀ F₁ p = (StripGluing.Sobolev.valueL F₀ F₁ p).comp
      (weightedStripEquiv δ F₀ F₁ p).toContinuousLinearMap := by
  ext1 x
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL x.1,
    (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL
      (weightedStripEquiv δ F₀ F₁ p x).1,
    weightedStripEquiv_ae δ F₀ F₁ p x] with z h₁ h₂ h₃
  change ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure x.1) z = _
  rw [h₁]
  change _ = ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure
    (weightedStripEquiv δ F₀ F₁ p x).1) z
  rw [h₂, h₃]
  rfl

/-- The cutoff commutator is the derivative of the cutoff times the weighted value. -/
theorem weightedStripDbar_multiply (J : V →L[ℝ] V)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K) :
    (weightedStripDbar δ F₀ F₁ p J).comp (weightedMultiply δ F₀ F₁ p β hβ K hK) -
      (StripGluing.Sobolev.scalarMultiply p β hβ.continuous K
        (fun s ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hK s))).comp
          (weightedStripDbar δ F₀ F₁ p J) =
      (StripGluing.Sobolev.scalarMultiply p (deriv β)
        (hβ.continuous_deriv (by norm_num)) K
        (fun s ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hK s))).comp
          (weightedValueL δ F₀ F₁ p) := by
  let R : V × V × V →L[ℝ] V := shiftedJetRead 0 J
  ext1 x
  apply Lp.ext
  have hm := weightedMultiply_ae δ F₀ F₁ p β hβ K hK x
  have hD := R.coeFn_compLpL x.1
  have hDm := R.coeFn_compLpL (weightedMultiply δ F₀ F₁ p β hβ K hK x).1
  have hv := (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL x.1
  have hb := StripGluing.Sobolev.scalarMultiply_ae p β hβ.continuous K
    (fun s ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hK s))
    (weightedStripDbar δ F₀ F₁ p J x)
  have hd := StripGluing.Sobolev.scalarMultiply_ae p (deriv β)
    (hβ.continuous_deriv (by norm_num)) K
    (fun s ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hK s))
    (weightedValueL δ F₀ F₁ p x)
  have hsub := Lp.coeFn_sub
    (weightedStripDbar δ F₀ F₁ p J (weightedMultiply δ F₀ F₁ p β hβ K hK x))
    (StripGluing.Sobolev.scalarMultiply p β hβ.continuous K
      (fun s ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hK s))
      (weightedStripDbar δ F₀ F₁ p J x))
  change (fun z ↦ ((weightedStripDbar δ F₀ F₁ p J).comp
    (weightedMultiply δ F₀ F₁ p β hβ K hK) - _ ) x z) =ᵐ[stripMeasure] _
  filter_upwards [hm, hD, hDm, hv, hb, hd, hsub] with z hm hD hDm hv hb hd hs
  simp only [ContinuousLinearMap.comp_apply, sub_apply]
  rw [hs]
  simp only [Pi.sub_apply]
  rw [hb, hd]
  change (R.compLpL p stripMeasure (weightedMultiply δ F₀ F₁ p β hβ K hK x).1) z -
    β z.1 • (R.compLpL p stripMeasure x.1) z =
      deriv β z.1 • ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure x.1) z
  rw [hDm, hD, hv, hm]
  simp [R, shiftedJetRead, smul_add]

/-- A longitudinal cutoff with derivative in a finite window has compact CR commutator
on the actual weighted completion. Local Rellich compactness is proved upstream in
the existing strip library, and is applied here rather than assumed. -/
theorem isCompactOperator_weightedStripDbar_commutator [FiniteDimensional ℝ V]
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (J : V →L[ℝ] V)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K)
    {R : ℝ} (hsupport : ∀ s, R < |s| → deriv β s = 0) :
    IsCompactOperator
      ((weightedStripDbar δ F₀ F₁ q J).comp (weightedMultiply δ F₀ F₁ q β hβ K hK) -
        (StripGluing.Sobolev.scalarMultiply q β hβ.continuous K
          (fun s ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hK s))).comp
            (weightedStripDbar δ F₀ F₁ q J)) := by
  have hK₀ : 0 ≤ K := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hK 0)
  have hd : ∀ s, |deriv β s| ≤ K :=
    fun s ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hK s)
  let a : ℝ × ℝ → V →L[ℝ] V := fun z ↦ deriv β z.1 • ContinuousLinearMap.id ℝ V
  have ha : Continuous a :=
    ((hβ.continuous_deriv (by norm_num)).comp continuous_fst).smul continuous_const
  have hab : ∀ᵐ z ∂stripMeasure, ‖a z‖ ≤ K := by
    apply ae_of_all
    intro z
    change ‖deriv β z.1 • ContinuousLinearMap.id ℝ V‖ ≤ K
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ContinuousLinearMap.norm_id_le).trans (hd z.1)
  obtain ⟨b, hb, hcompact⟩ := exists_compact_coefficient_of_window F₀ F₁ hq
    ha.aestronglyMeasurable hK₀ hab (ae_of_all _ fun z hz ↦ by
      change deriv β z.1 • ContinuousLinearMap.id ℝ V = 0
      rw [hsupport z.1 hz, zero_smul])
  have heq : StripGluing.Sobolev.scalarMultiply q (deriv β)
      (hβ.continuous_deriv (by norm_num)) K hd = Lp.operatorMultiplication q b := by
    ext1 x
    apply Lp.ext
    filter_upwards [StripGluing.Sobolev.scalarMultiply_ae q (deriv β)
      (hβ.continuous_deriv (by norm_num)) K hd x,
      Lp.operatorMultiplication_ae b x, hb] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  rw [weightedStripDbar_multiply, weightedValueL_eq, heq,
    ← ContinuousLinearMap.comp_assoc]
  exact hcompact.comp_clm (weightedStripEquiv δ F₀ F₁ q).toContinuousLinearMap

end JainFirst.Native
