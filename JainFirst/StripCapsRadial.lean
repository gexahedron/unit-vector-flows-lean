module

public import JainFirst.StripEndEnergy
import all JainFirst.StripEndEnergy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smooth radial caps in a linear boundary model

Composing a curve smooth on the closed unit interval with `Real.smoothTransition` gives a
globally smooth curve with constant ends. Radial contraction of this curve has smooth
boundary curves in the two linear boundary planes. Its area is the radial slice action.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Topology

namespace JainFirst

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "T" => Icc (0 : ℝ) 1

/-- A curve with its parameter flattened at the two endpoints. -/
def stripCapReparam (v : ℝ → V) (t : ℝ) : V :=
  v (Real.smoothTransition t)

/-- A radial cap, constant at the centre before the left edge and constant in the radial
direction after the right edge. Its transverse parameter is flattened at both endpoints. -/
def stripCapRadial (v : ℝ → V) (z : ℝ × ℝ) : V :=
  Real.smoothTransition z.1 • stripCapReparam v z.2

/-- Endpoint flattening preserves every finite order and infinite smoothness. -/
theorem contDiff_stripCapReparam {k : ℕ∞} {v : ℝ → V}
    (hv : ContDiffOn ℝ k v T) : ContDiff ℝ k (stripCapReparam v) := by
  exact hv.comp_contDiff Real.smoothTransition.contDiff fun t ↦
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

/-- The radial cap is smooth on the whole plane, using only smoothness of the original
curve on the closed interval. -/
theorem contDiff_stripCapRadial {k : ℕ∞} {v : ℝ → V}
    (hv : ContDiffOn ℝ k v T) : ContDiff ℝ k (stripCapRadial v) := by
  exact (Real.smoothTransition.contDiff.comp contDiff_fst).smul
    ((contDiff_stripCapReparam hv).comp contDiff_snd)

/-- The left edge of the radial cap is its centre. -/
@[simp] theorem stripCapRadial_zero (v : ℝ → V) (t : ℝ) :
    stripCapRadial v (0, t) = 0 := by
  simp [stripCapRadial]

/-- The right edge is the flattened original curve. -/
@[simp] theorem stripCapRadial_one (v : ℝ → V) (t : ℝ) :
    stripCapRadial v (1, t) = stripCapReparam v t := by
  simp [stripCapRadial]

/-- The bottom edge of a radial cap remains in the bottom boundary plane. -/
theorem stripCapRadial_bottom_mem {v : ℝ → V} {L : Submodule ℝ V}
    (hv : v 0 ∈ L) (s : ℝ) : stripCapRadial v (s, 0) ∈ L := by
  simpa [stripCapRadial, stripCapReparam] using L.smul_mem (Real.smoothTransition s) hv

/-- The top edge of a radial cap remains in the top boundary plane. -/
theorem stripCapRadial_top_mem {v : ℝ → V} {L : Submodule ℝ V}
    (hv : v 1 ∈ L) (s : ℝ) : stripCapRadial v (s, 1) ∈ L := by
  simpa [stripCapRadial, stripCapReparam] using L.smul_mem (Real.smoothTransition s) hv

/-- Radial contraction cannot increase a uniform bound on the curve. -/
theorem norm_stripCapRadial_le {v : ℝ → V} {ε : ℝ}
    (hv : ∀ t ∈ T, ‖v t‖ ≤ ε) (z : ℝ × ℝ) : ‖stripCapRadial v z‖ ≤ ε := by
  rw [stripCapRadial, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)).trans
    (by simpa [stripCapReparam] using (hv (Real.smoothTransition z.2)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩))

/-- If the curve lies in a ball centred at zero, its radial cap lies in the same ball. -/
theorem stripCapRadial_mem_ball {v : ℝ → V} {r : ℝ}
    (hv : ∀ t ∈ T, ‖v t‖ < r) (z : ℝ × ℝ) : stripCapRadial v z ∈ Metric.ball 0 r := by
  rw [Metric.mem_ball, dist_zero_right, stripCapRadial, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)).trans_lt
    (by simpa [stripCapReparam] using (hv (Real.smoothTransition z.2)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩))

/-- The derivative of a flattened curve uses the derivative within the original interval,
including at its endpoints. -/
theorem hasDerivAt_stripCapReparam {v : ℝ → V} (hv : ContDiffOn ℝ 1 v T) (t : ℝ) :
    HasDerivAt (stripCapReparam v)
      (deriv Real.smoothTransition t • derivWithin v T (Real.smoothTransition t)) t := by
  have hd := (hv.differentiableOn one_ne_zero (Real.smoothTransition t)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩).hasDerivWithinAt
  exact hd.scomp_hasDerivAt t
    (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero t).hasDerivAt
    (fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)

/-- A derivative bound for the curve on the closed interval gives a bound for its flattened
derivative. -/
theorem norm_deriv_stripCapReparam_le {v : ℝ → V} (hv : ContDiffOn ℝ 1 v T)
    {B ε : ℝ} (hB : 0 ≤ B) (hχ : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ B)
    (hv' : ∀ t ∈ T, ‖derivWithin v T t‖ ≤ ε) (t : ℝ) :
    ‖deriv (stripCapReparam v) t‖ ≤ B * ε := by
  rw [(hasDerivAt_stripCapReparam hv t).deriv, norm_smul]
  exact mul_le_mul (hχ t)
    (hv' _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (norm_nonneg _) hB

/-- One constant bounds the derivative of the endpoint-flattening function everywhere. -/
theorem exists_stripCapTransition_deriv_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ B := by
  obtain ⟨B, hB⟩ := (Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl).norm
    |>.bddAbove_range_of_hasCompactSupport Real.smoothTransition.hasCompactSupport_deriv.norm
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ↦ ?_⟩
  exact (hB (mem_range_self t)).trans (le_max_left _ _)

section Area

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem isIsotropic_line (σ : SymplecticForm V) (v : V) :
    σ.IsIsotropic (Submodule.span ℝ {v}) :=
  SymplecticForm.isIsotropic_span_iff.mpr (by simp)

/-- The area of a smooth radial cap equals the slice action of its flattened right edge.
The horizontal boundary curves lie on radial lines, which are automatically isotropic. -/
theorem integral_stripCapRadial_eq_stripSliceAction
    {σ : SymplecticForm V} {v : ℝ → V} (hv : ContDiffOn ℝ 2 v T) :
    (∫ z in T ×ˢ T, stripAreaDensity σ (stripCapRadial v) z) =
      stripSliceAction σ (stripCapReparam v) := by
  have h := integral_stripAreaDensity_eq_stripSliceAction_sub
    (u := stripCapRadial v) zero_le_one
    (fun z _ ↦ (contDiff_stripCapRadial hv).contDiffAt)
    (isIsotropic_line σ (v 0)) (isIsotropic_line σ (v 1))
    (fun s _ ↦ stripCapRadial_bottom_mem (Submodule.subset_span (mem_singleton (v 0))) s)
    (fun s _ ↦ stripCapRadial_top_mem (Submodule.subset_span (mem_singleton (v 1))) s)
  simpa [stripSliceAction] using h

/-- The radial slice action is bounded quadratically by a uniform bound for the value and
the derivative within the closed interval. The constant is independent of the curve. -/
theorem abs_stripSliceAction_stripCapReparam_le
    (σ : SymplecticForm V) {v : ℝ → V} (hv : ContDiffOn ℝ 1 v T)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hχ : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ B)
    (hval : ∀ t ∈ T, ‖v t‖ ≤ ε) (hder : ∀ t ∈ T, ‖derivWithin v T t‖ ≤ ε) :
    |stripSliceAction σ (stripCapReparam v)| ≤
      (‖σ.toBilinForm.toContinuousBilinearMap‖ * B / 2) * ε ^ 2 := by
  let A := σ.toBilinForm.toContinuousBilinearMap
  have hn (t : ℝ) : ‖stripCapReparam v t‖ ≤ ε :=
    hval _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hd (t : ℝ) : ‖deriv (stripCapReparam v) t‖ ≤ B * ε :=
    norm_deriv_stripCapReparam_le hv hB hχ hder t
  have hbound (t : ℝ) :
      ‖σ (stripCapReparam v t) (deriv (stripCapReparam v) t)‖ ≤ ‖A‖ * ε * (B * ε) := by
    exact (A.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hn t) (norm_nonneg A)) (hd t)
        (norm_nonneg _) (mul_nonneg (norm_nonneg A) hε))
  have hI := norm_integral_le_of_norm_le_const
    (μ := volume.restrict T) (Filter.Eventually.of_forall hbound)
  rw [← Real.norm_eq_abs, stripSliceAction, norm_mul]
  have hm : (volume.restrict T).real univ = 1 := by simp [Measure.real]
  rw [hm, mul_one] at hI
  calc
    ‖(1 / 2 : ℝ)‖ * ‖∫ t in T, σ (stripCapReparam v t) (deriv (stripCapReparam v) t)‖
        ≤ (1 / 2) * (‖A‖ * ε * (B * ε)) := by
      norm_num only [norm_div, norm_one, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hI (by norm_num)
    _ = _ := by dsimp [A]; ring

/-- Smooth radial caps have area at most a fixed constant times the square of the C¹ size
of their boundary slice. -/
theorem exists_stripCapRadial_area_bound (σ : SymplecticForm V) :
    ∃ K : ℝ, 0 < K ∧ ∀ (v : ℝ → V) (ε : ℝ),
      ContDiffOn ℝ 2 v T → 0 ≤ ε →
      (∀ t ∈ T, ‖v t‖ ≤ ε) → (∀ t ∈ T, ‖derivWithin v T t‖ ≤ ε) →
      |∫ z in T ×ˢ T, stripAreaDensity σ (stripCapRadial v) z| ≤ K * ε ^ 2 := by
  obtain ⟨B, hB, hχ⟩ := exists_stripCapTransition_deriv_bound
  let K := ‖σ.toBilinForm.toContinuousBilinearMap‖ * B / 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K + 1, by positivity, ?_⟩
  intro v ε hv hε hval hder
  rw [integral_stripCapRadial_eq_stripSliceAction hv]
  exact (abs_stripSliceAction_stripCapReparam_le σ (hv.of_le (by norm_num)) hB.le hε
    hχ hval hder).trans (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) (sq_nonneg ε))

/-- C¹-small boundary slices give radial caps whose symplectic areas tend to zero. -/
theorem tendsto_integral_stripCapRadial_zero
    {σ : SymplecticForm V} {v : ℕ → ℝ → V} {ε : ℕ → ℝ}
    (hv : ∀ n, ContDiffOn ℝ 2 (v n) T)
    (hε : ∀ n, 0 ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hval : ∀ n t, t ∈ T → ‖v n t‖ ≤ ε n)
    (hder : ∀ n t, t ∈ T → ‖derivWithin (v n) T t‖ ≤ ε n) :
    Tendsto (fun n ↦ ∫ z in T ×ˢ T, stripAreaDensity σ (stripCapRadial (v n)) z)
      atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := exists_stripCapRadial_area_bound σ
  apply squeeze_zero_norm (fun n ↦ ?_)
    (by simpa using (tendsto_const_nhds.mul (hlim.pow 2) :
      Tendsto (fun n ↦ K * ε n ^ 2) atTop (𝓝 (K * 0 ^ 2))))
  rw [Real.norm_eq_abs]
  exact hK (v n) (ε n) (hv n) (hε n)
    (hval n) (hder n)

end Area

end JainFirst
