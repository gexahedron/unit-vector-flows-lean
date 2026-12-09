module

public import JainFirst.Native.FredholmStripExcision
public import JainFirst.StripGluingOperator
import all JainFirst.Native.FredholmStripExcision
import all JainFirst.Native.FredholmWeightedCutoffs

/-!
# Weighted excision with variable first-order coefficients

For every essentially bounded measurable first-order jet coefficient `M`, every
real weight and finite `p > 2`, the concrete two-sided strip excision transition
intertwines the doubled completed operator modulo a compact operator. The cutoff
commutator coefficient is constructed explicitly as `β' M (0, ·, 0)`. Its action
is compact by local Rellich compactness. No regularity of `M` beyond membership
in the actual `L∞` space, and no Fredholm or compactness premise, is required.

Thus interior domain dependence of the principal coefficient is retained. This
is a theorem about the displayed completed operator; identifying it with a
geometric polygon linearization and constructing global capping maps remain open.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal

namespace JainFirst.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open JainFirst.Floer.V5.Native JainFirst.StripGluing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (δ : ℝ) (F₀ F₁ : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- An actual measurable first-order operator on the raw weighted jet completion. -/
def weightedJetOperator (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure) :
    weightedStrip δ F₀ F₁ p →L[ℝ] Lp V p stripMeasure :=
  (Lp.operatorMultiplication p M).comp (weightedStrip δ F₀ F₁ p).subtypeL

/-- The completed operator applies its coefficient to the actual raw weighted jet. -/
theorem weightedJetOperator_ae (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure)
    (x : weightedStrip δ F₀ F₁ p) :
    weightedJetOperator δ F₀ F₁ p M x =ᵐ[stripMeasure] fun z ↦ M z (x.1 z) :=
  Lp.operatorMultiplication_ae M x.1

/-- The coefficient's essential supremum bounds the completed operator norm. -/
theorem norm_weightedJetOperator_le (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure) :
    ‖weightedJetOperator δ F₀ F₁ p M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro x
  exact Lp.norm_operatorMultiplication_apply_le M x.1

/-- Insert a value into the longitudinal derivative slot of a jet. -/
def longitudinalSlot : V →L[ℝ] V × V × V :=
  (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inl ℝ V V)

private theorem norm_longitudinalSlot_le : ‖longitudinalSlot (V := V)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simp [longitudinalSlot, Prod.norm_def]

private theorem cutoff_jet (b d : ℝ) (v : V × V × V) :
    (b • v.1, b • v.2.1 + d • v.1, b • v.2.2) =
      b • v + d • longitudinalSlot v.1 := by
  ext <;> simp [longitudinalSlot]

/-- Constructing the exact cutoff coefficient proves compactness of the commutator
for arbitrary bounded variable principal and zeroth-order jet coefficients. -/
theorem exists_weightedJet_commutator [FiniteDimensional ℝ V]
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)
    (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K)
    {R : ℝ} (hsupport : ∀ s, R < |s| → deriv β s = 0) :
    ∃ a : Lp (V →L[ℝ] V) ∞ stripMeasure,
      a =ᵐ[stripMeasure] (fun z ↦ deriv β z.1 • (M z).comp longitudinalSlot) ∧
      (weightedJetOperator δ F₀ F₁ q M).comp (weightedMultiply δ F₀ F₁ q β hβ K hK) -
        (StripGluing.Sobolev.scalarMultiply q β hβ.continuous K
          (fun s ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hK s))).comp
            (weightedJetOperator δ F₀ F₁ q M) =
        (Lp.operatorMultiplication q a).comp (weightedValueL δ F₀ F₁ q) ∧
      IsCompactOperator
        ((Lp.operatorMultiplication q a).comp (weightedValueL δ F₀ F₁ q)) := by
  have hK₀ : 0 ≤ K := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hK 0)
  have hd : ∀ s, |deriv β s| ≤ K :=
    fun s ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hK s)
  let a₀ : ℝ × ℝ → V →L[ℝ] V :=
    fun z ↦ deriv β z.1 • (M z).comp longitudinalSlot
  have hcont : Continuous
      (fun x : ℝ × (V × V × V →L[ℝ] V) ↦ x.1 • x.2.comp longitudinalSlot) := by
    fun_prop
  have ha₀ : AEStronglyMeasurable a₀ stripMeasure :=
    hcont.comp_aestronglyMeasurable
      (((hβ.continuous_deriv (by norm_num)).comp continuous_fst).aestronglyMeasurable.prodMk
        (Lp.aestronglyMeasurable M))
  have hbound : ∀ᵐ z ∂stripMeasure, ‖a₀ z‖ ≤ K * ‖M‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top M] with z hz
    change ‖deriv β z.1 • (M z).comp longitudinalSlot‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |deriv β z.1| * (‖M z‖ * ‖longitudinalSlot (V := V)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
      _ ≤ K * (‖M‖ * 1) := by
        exact mul_le_mul (hd z.1)
          (mul_le_mul hz norm_longitudinalSlot_le (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK₀
      _ = _ := by ring
  obtain ⟨a, ha, hc⟩ := exists_compact_coefficient_of_window (R := R) F₀ F₁ hq ha₀
    (mul_nonneg hK₀ (norm_nonneg M)) hbound (ae_of_all _ fun z hz ↦ by
      simp only [a₀, hsupport z.1 hz, zero_smul])
  refine ⟨a, ha, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    have hsub := Lp.coeFn_sub
      (weightedJetOperator δ F₀ F₁ q M (weightedMultiply δ F₀ F₁ q β hβ K hK x))
      (StripGluing.Sobolev.scalarMultiply q β hβ.continuous K
        (fun s ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hK s))
        (weightedJetOperator δ F₀ F₁ q M x))
    filter_upwards [weightedJetOperator_ae δ F₀ F₁ q M
      (weightedMultiply δ F₀ F₁ q β hβ K hK x),
      weightedMultiply_ae δ F₀ F₁ q β hβ K hK x,
      StripGluing.Sobolev.scalarMultiply_ae q β hβ.continuous K
        (fun s ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hK s))
        (weightedJetOperator δ F₀ F₁ q M x),
      weightedJetOperator_ae δ F₀ F₁ q M x,
      Lp.operatorMultiplication_ae a (weightedValueL δ F₀ F₁ q x),
      (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL x.1,
      ha, hsub] with z hDβ hβx hb hD hax hv haz hs
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hDβ, hβx, hb, hD, hax, haz]
    change _ = (a₀ z) (((ContinuousLinearMap.fst ℝ V (V × V)).compLpL q
      stripMeasure x.1) z)
    rw [hv, cutoff_jet]
    simp [a₀, map_add]
  · rw [weightedValueL_eq, ← ContinuousLinearMap.comp_assoc]
    exact hc.comp_clm (weightedStripEquiv δ F₀ F₁ q).toContinuousLinearMap

/-- The constructed excision maps have compact commutator for every bounded
measurable first-order field, including domain-dependent principal coefficients. -/
theorem isCompactOperator_stripExcision_jet_commutator [FiniteDimensional ℝ V]
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)
    (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure) (R : ℝ) :
    IsCompactOperator
      (((weightedJetOperator δ F₀ F₁ q M).prodMap (weightedJetOperator δ F₀ F₁ q M)).comp
        (stripExcisionSource δ F₀ F₁ q R).toContinuousLinearMap -
      (stripExcisionTarget (V := V) q R).toContinuousLinearMap.comp
        ((weightedJetOperator δ F₀ F₁ q M).prodMap (weightedJetOperator δ F₀ F₁ q M))) := by
  apply compact_excisionTransition
  obtain ⟨a, -, heq, hc⟩ := exists_weightedJet_commutator δ F₀ F₁ hq M
    (neckCutoff R) (contDiff_neckCutoff R)
    (1 + cutoffDerivativeBound / |R|) (cutoff_bound R) (deriv_neckCutoff_eq_zero R)
  have hscalar : StripGluing.Sobolev.scalarMultiply q (neckCutoff R)
      (contDiff_neckCutoff R).continuous (1 + cutoffDerivativeBound / |R|)
      (fun s ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (cutoff_bound R s)) =
      StripGluing.Sobolev.scalarMultiply (V := V) q (neckCutoff R)
        (contDiff_neckCutoff R).continuous 1 (abs_neckCutoff_le R) := by
    ext1 x
    apply Lp.ext
    exact (StripGluing.Sobolev.scalarMultiply_ae q (neckCutoff R)
      (contDiff_neckCutoff R).continuous (1 + cutoffDerivativeBound / |R|) _ x).trans
      (StripGluing.Sobolev.scalarMultiply_ae q (neckCutoff R)
        (contDiff_neckCutoff R).continuous 1 (abs_neckCutoff_le R) x).symm
  rw [← hscalar, heq]
  exact hc

end JainFirst.Native
