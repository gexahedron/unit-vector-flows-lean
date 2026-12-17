module

public import JainFirst.PolygonFredholmEndCompactness
public import JainFirst.StripWeightedChartEnds

/-!
# Compact end errors from weighted strip jets

UREG3's Morrey estimate converts weighted classical jet membership into exponential
decay. Combining both signed weights gives decay in `|s|`, and hence compactness of
zeroth-order coefficients dominated by that error. Local Rellich compactness is still
required on bounded strip windows, in the same prescribed source completion.

This is an interface between the UREG3 weighted charts and polygon excision. It does
not assert that every finite-energy geometric solution enters these weighted charts.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal

namespace JainFirst.PolygonFredholm

variable {B E F G : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
/-- The two signed weighted jets give the absolute-length exponential estimate,
including both labelled edges of the strip. This is a consequence of the UREG3/GLU3
Morrey theorem, not an additional pointwise decay hypothesis. -/
theorem exists_abs_exp_bound_of_weighted_jets (hp : 2 < p)
    {ξ : ℝ × ℝ → G} (κ : ℝ)
    (hξ : ContDiffOn ℝ 1 ξ (univ ×ˢ Ioo 0 1))
    (hc : ContinuousOn ξ (univ ×ˢ Icc 0 1))
    (hplus : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (κ * z.1) • ξ z)) p stripMeasure)
    (hminus : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (-κ * z.1) • ξ z)) p stripMeasure) :
    ∃ C ≥ 0, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
      ‖ξ z‖ ≤ C * Real.exp (-κ * |z.1|) := by
  obtain ⟨Cp, hCp, hbp⟩ := UREG.exists_exp_strip_bound_of_weighted_jet hp κ hξ hc hplus
  obtain ⟨Cm, -, hbm⟩ := UREG.exists_exp_strip_bound_of_weighted_jet hp (-κ) hξ hc hminus
  refine ⟨max Cp Cm, hCp.trans (le_max_left _ _), fun z hz ↦ ?_⟩
  by_cases hs : 0 ≤ z.1
  · rw [abs_of_nonneg hs]
    exact (hbp z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · rw [abs_of_neg (lt_of_not_ge hs)]
    have he : -κ * -z.1 = -(-κ) * z.1 := by ring
    rw [he]
    exact (hbm z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- A coefficient controlled by an actual weighted coordinate error is compact after
a locally compact value reading. The exponent is the pinned one when `p = 4`, and
the coefficient may take values in arbitrary bounded real-linear maps. -/
theorem isCompactOperator_coefficient_of_weighted_jets (hp : 2 < p)
    (V : B →L[ℝ] Lp E p stripMeasure) (a : Lp (E →L[ℝ] F) ∞ stripMeasure)
    (hlocal : ∀ n : ℕ, IsCompactOperator
      ((LpToLpRestrictCLM (ℝ × ℝ) E ℝ stripMeasure p {z | |z.1| ≤ (n : ℝ)}).comp V))
    {ξ : ℝ × ℝ → G} {κ : ℝ} (hκ : 0 < κ)
    (hξ : ContDiffOn ℝ 1 ξ (univ ×ˢ Ioo 0 1))
    (hc : ContinuousOn ξ (univ ×ˢ Icc 0 1))
    (hplus : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (κ * z.1) • ξ z)) p stripMeasure)
    (hminus : MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (-κ * z.1) • ξ z)) p stripMeasure)
    {L : ℝ} (hL : 0 ≤ L) (hcoeff : ∀ᵐ z ∂stripMeasure, ‖a z‖ ≤ L * ‖ξ z‖) :
    IsCompactOperator ((Lp.operatorMultiplication p a).comp V) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_exp_bound_of_weighted_jets hp κ hξ hc hplus hminus
  apply isCompactOperator_coefficient_of_strip_exponential_decay V a hlocal
    (mul_nonneg hL hC) hκ
  filter_upwards [hcoeff, ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)]
    with z hz hstrip
  calc
    ‖a z‖ ≤ L * ‖ξ z‖ := hz
    _ ≤ L * (C * Real.exp (-κ * |z.1|)) :=
      mul_le_mul_of_nonneg_left (hbound z hstrip) hL
    _ = L * C * Real.exp (-κ * |z.1|) := (mul_assoc _ _ _).symm

end JainFirst.PolygonFredholm
