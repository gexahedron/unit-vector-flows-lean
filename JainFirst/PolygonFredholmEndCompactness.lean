module

public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import all TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Compact zeroth-order errors on noncompact ends

Local Rellich compactness alone does not make an end error compact. The missing
ingredient is an operator-norm bound on the tails. Here a bounded coefficient tending
uniformly to zero outside an exhaustion gives that bound, at every exponent `1 ≤ p`.
The value reading may already include a pinned exponential weight; the same weight is
used on its source and target, so it does not change the coefficient estimate.

No compactness or decay estimate for the actual polygon coefficients is assumed to
follow from the perturbation specification. Applications must supply the local compact
readings and the displayed uniform tail bounds.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.PolygonFredholm

variable {α B E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A local compact value reading and a uniformly small tail make multiplication by
an operator-valued coefficient compact. The local readings have the same weighted
values as `V` on `K n` and vanish elsewhere. No monotonicity of `K` is needed. -/
theorem isCompactOperator_coefficient_of_local_readings
    (V : B →L[ℝ] Lp E p μ) (a : Lp (E →L[ℝ] F) ∞ μ)
    (K : ℕ → Set α) (R : ℕ → B →L[ℝ] Lp E p μ)
    (hR : ∀ n, IsCompactOperator (R n))
    (hvalues : ∀ n b, R n b =ᵐ[μ] (K n).indicator (V b))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (htail : ∀ n, ∀ᵐ x ∂μ, x ∉ K n → ‖a x‖ ≤ ε n) :
    IsCompactOperator ((Lp.operatorMultiplication p a).comp V) := by
  let M := Lp.operatorMultiplication p a
  have hbound (n : ℕ) : ‖M.comp V - M.comp (R n)‖ ≤ ε n * ‖V‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hε n) (norm_nonneg V))
    intro b
    have hpoint : ∀ᵐ x ∂μ,
        ‖((M.comp V - M.comp (R n)) b : Lp F p μ) x‖ ≤ ε n * ‖V b x‖ := by
      filter_upwards [Lp.coeFn_sub (M (V b)) (M (R n b)),
        Lp.operatorMultiplication_ae a (V b),
        Lp.operatorMultiplication_ae a (R n b), hvalues n b, htail n] with x hs hv hr hK ha
      change ‖(M (V b) - M (R n b)) x‖ ≤ _
      rw [hs]
      change ‖(Lp.operatorMultiplication p a (V b)) x -
        (Lp.operatorMultiplication p a (R n b)) x‖ ≤ _
      rw [hv, hr, hK]
      by_cases hx : x ∈ K n
      · simp [indicator_of_mem hx, mul_nonneg (hε n) (norm_nonneg (V b x))]
      · rw [indicator_of_notMem hx, map_zero, sub_zero]
        exact ((a x).le_opNorm (V b x)).trans
          (mul_le_mul_of_nonneg_right (ha hx) (norm_nonneg _))
    calc
      ‖(M.comp V - M.comp (R n)) b‖ ≤ ε n * ‖V b‖ :=
        Lp.norm_le_mul_norm_of_ae_le_mul hpoint
      _ ≤ ε n * (‖V‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left (V.le_opNorm b) (hε n)
      _ = (ε n * ‖V‖) * ‖b‖ := (mul_assoc _ _ _).symm
  have hnorm : Tendsto (fun n ↦ ‖M.comp (R n) - M.comp V‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ norm_nonneg _) _
      (by simpa using hlim.mul_const ‖V‖)
    intro n
    rw [norm_sub_rev]
    exact hbound n
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.2 hnorm)
    (Eventually.of_forall fun n ↦ (hR n).clm_comp M)

/-- Extending a compact restriction by zero gives a compact reading in the original
`Lp` space. This keeps the local Rellich premise on the restricted measure. -/
theorem exists_compact_reading_of_restriction
    (V : B →L[ℝ] Lp E p μ) {K : Set α} (hK : MeasurableSet K)
    (hcompact : IsCompactOperator
      ((LpToLpRestrictCLM α E ℝ μ p K).comp V)) :
    ∃ R : B →L[ℝ] Lp E p μ, IsCompactOperator R ∧
      ∀ b, R b =ᵐ[μ] K.indicator (V b) := by
  have hμ : μ ≤ (1 : ℝ≥0∞) • μ.restrict univ := by simp
  let J₀ := (extendByZeroLpₗᵢ (F := E) (p := p) ℝ μ hK.nullMeasurableSet
    (subset_univ K)).toContinuousLinearMap
  let J : Lp E p (μ.restrict K) →L[ℝ] Lp E p μ :=
    (Lp.LpToLpOfMeasureLeSMul (by simp) hμ).comp J₀
  let R := J.comp ((LpToLpRestrictCLM α E ℝ μ p K).comp V)
  refine ⟨R, hcompact.clm_comp J, fun b ↦ ?_⟩
  have hJ (f : Lp E p (μ.restrict K)) : J f =ᵐ[μ] K.indicator f := by
    have hext := coeFn_extendByZeroLpₗᵢ ℝ hK.nullMeasurableSet (subset_univ K) f
    have hext' : J₀ f =ᵐ[μ] K.indicator f := by
      change (extendByZeroLpₗᵢ ℝ μ hK.nullMeasurableSet (subset_univ K) f : α → E)
        =ᵐ[μ] K.indicator f
      simpa only [Measure.restrict_univ] using hext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hμ (J₀ f)).trans hext'
  have hres := LpToLpRestrictCLM_coeFn ℝ K (V b)
  exact (hJ _).trans ((ae_eq_restrict_iff_indicator_ae_eq hK).1 hres)

/-- **Decay plus local Rellich implies compactness on all ends.** The exhaustion may
include both input and output tails. In particular this applies to the identical growing
weight on both types of ends, once `V` is the weighted value reading. -/
theorem isCompactOperator_coefficient_of_local_restrictions
    (V : B →L[ℝ] Lp E p μ) (a : Lp (E →L[ℝ] F) ∞ μ)
    (K : ℕ → Set α) (hK : ∀ n, MeasurableSet (K n))
    (hcompact : ∀ n, IsCompactOperator
      ((LpToLpRestrictCLM α E ℝ μ p (K n)).comp V))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (htail : ∀ n, ∀ᵐ x ∂μ, x ∉ K n → ‖a x‖ ≤ ε n) :
    IsCompactOperator ((Lp.operatorMultiplication p a).comp V) := by
  choose R hR hvalues using fun n ↦
    exists_compact_reading_of_restriction V (hK n) (hcompact n)
  exact isCompactOperator_coefficient_of_local_readings V a K R hR hvalues ε hε hlim htail

/-- An exponentially decaying coefficient on both ends of a strip gives a compact
zeroth-order error. The measure may be restricted to either half-strip or to a pinned
tail region. Local compactness includes the labelled boundary edges when present. -/
theorem isCompactOperator_coefficient_of_strip_exponential_decay
    {μ : Measure (ℝ × ℝ)} (V : B →L[ℝ] Lp E p μ)
    (a : Lp (E →L[ℝ] F) ∞ μ)
    (hcompact : ∀ n : ℕ, IsCompactOperator
      ((LpToLpRestrictCLM (ℝ × ℝ) E ℝ μ p {z | |z.1| ≤ (n : ℝ)}).comp V))
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hdecay : ∀ᵐ z ∂μ, ‖a z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    IsCompactOperator ((Lp.operatorMultiplication p a).comp V) := by
  have hlim : Tendsto (fun n : ℕ ↦ C * Real.exp (-κ * (n : ℝ))) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)
    simpa only [Function.comp_def, neg_mul, mul_zero] using ht.const_mul C
  apply isCompactOperator_coefficient_of_local_restrictions V a
    (fun n ↦ {z | |z.1| ≤ (n : ℝ)})
    (fun n ↦ (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet)
    hcompact
    (fun n ↦ C * Real.exp (-κ * (n : ℝ))) (fun n ↦ by positivity) hlim
  intro n
  filter_upwards [hdecay] with z hz htail
  apply hz.trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  have hs : (n : ℝ) ≤ |z.1| := (lt_of_not_ge htail).le
  nlinarith

end JainFirst.PolygonFredholm
