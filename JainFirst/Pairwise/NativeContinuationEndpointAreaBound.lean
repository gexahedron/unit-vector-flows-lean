module

public import JainFirst.Pairwise.NativeContinuationEndpointAreaCorrection
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Uniform endpoint area allowances

The shear correction depends only on the two radial edges. A compact horizontal
window controls it uniformly, independently of every interior cap derivative
and of the length of an intervening continuation neck.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace JainFirst.Floer.PlanarGraphContinuation

set_option autoImplicit false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "T" => Icc (0 : ℝ) 1

/-- The literal endpoint primitive correction for the flattened cap. -/
def endpointCapAreaCorrection (σ₀ σ₁ : ℝ → ℝ) (e : ℝ) (f : Point → Point) : ℝ :=
  e * ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t *
    (primitive σ₀ σ₁ (f (1, t)).1 - primitive σ₀ σ₁ (f (0, t)).1)

/-- Small primitive difference on the two radial edges controls the complete
correction. Neither the cap interior nor its derivatives occur in the bound. -/
theorem abs_endpointCapAreaCorrection_le {σ₀ σ₁ : ℝ → ℝ} {e B : ℝ}
    {f : Point → Point} (hB : 0 ≤ B)
    (hbound : ∀ t ∈ T,
      |primitive σ₀ σ₁ (f (1, t)).1 - primitive σ₀ σ₁ (f (0, t)).1| ≤ B) :
    |endpointCapAreaCorrection σ₀ σ₁ e f| ≤ |e| * B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (μ := (volume : Measure ℝ))
    (f := fun t ↦ deriv Real.smoothTransition t *
      (primitive σ₀ σ₁ (f (1, t)).1 - primitive σ₀ σ₁ (f (0, t)).1)) zero_le_one
    (Filter.Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ |deriv Real.smoothTransition t| * B :=
          mul_le_mul_of_nonneg_left (hbound t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
        _ = B * |deriv Real.smoothTransition t| := mul_comm _ _)
    (((Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl).abs.const_mul B).intervalIntegrable 0 1)
  have hTV : (∫ t in (0 : ℝ)..1, |deriv Real.smoothTransition t|) ≤ 1 :=
    integral_abs_deriv_le_one (Real.smoothTransition.contDiff (n := 1))
      Real.smoothTransition.monotone
      (fun t ↦ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩) 0 1
  have hi : |∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t *
      (primitive σ₀ σ₁ (f (1, t)).1 - primitive σ₀ σ₁ (f (0, t)).1)| ≤ B := by
    simp only [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hTV hB)
  simpa only [endpointCapAreaCorrection, abs_mul] using
    mul_le_mul_of_nonneg_left hi (abs_nonneg e)

/-- A fixed bound on the two endpoint primitives gives a common allowance
for every endpoint clock in the original interval `[0,1]`. -/
theorem abs_endpointCapAreaCorrection_le_two_mul {σ₀ σ₁ : ℝ → ℝ} {e B : ℝ}
    {f : Point → Point} (he : |e| ≤ 1) (hB : 0 ≤ B)
    (hbound : ∀ t ∈ T,
      |primitive σ₀ σ₁ (f (1, t)).1| ≤ B ∧
        |primitive σ₀ σ₁ (f (0, t)).1| ≤ B) :
    |endpointCapAreaCorrection σ₀ σ₁ e f| ≤ 2 * B := by
  have hdiff (t : ℝ) (ht : t ∈ T) :
      |primitive σ₀ σ₁ (f (1, t)).1 - primitive σ₀ σ₁ (f (0, t)).1| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [(hbound t ht).1, (hbound t ht).2])
  exact (abs_endpointCapAreaCorrection_le (by positivity) hdiff).trans
    (by simpa using mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2 * B))

/-- The same compact horizontal window controls the endpoint corrections of
all caps. The bound precedes the cap, clock, and all their parameters. -/
theorem exists_uniform_endpointCapAreaCorrection_bound {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁) (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ (e : ℝ) (f : Point → Point), |e| ≤ 1 →
      (∀ t ∈ T, (f (1, t)).1 ∈ Icc (-R) R ∧ (f (0, t)).1 ∈ Icc (-R) R) →
      |endpointCapAreaCorrection σ₀ σ₁ e f| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_primitive_bound h₀ h₁ R
  refine ⟨2 * B, by positivity, fun e f he hf ↦ ?_⟩
  exact abs_endpointCapAreaCorrection_le_two_mul he hB.le
    (fun t ht ↦ ⟨hbound _ (hf t ht).1, hbound _ (hf t ht).2⟩)

/-- If the original endpoint primitive differences vanish uniformly, so do
the actual shear corrections. Clocks may vary within the original unit interval. -/
theorem tendsto_endpointCapAreaCorrection_zero {α : Type*} {l : Filter α}
    {σ₀ σ₁ : ℝ → ℝ} {e : α → ℝ} {f : α → Point → Point}
    (he : ∀ i, |e i| ≤ 1)
    (hsmall : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ t ∈ T,
      |primitive σ₀ σ₁ (f i (1, t)).1 - primitive σ₀ σ₁ (f i (0, t)).1| ≤ ε) :
    Tendsto (fun i ↦ endpointCapAreaCorrection σ₀ σ₁ (e i) (f i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hsmall (ε / 2) (half_pos hε)] with i hi
  rw [dist_zero_right, Real.norm_eq_abs]
  have h := abs_endpointCapAreaCorrection_le (e := e i) (half_pos hε).le hi
  exact (h.trans (by simpa using
    mul_le_mul_of_nonneg_right (he i) (half_pos hε).le)).trans_lt (half_lt_self hε)

end JainFirst.Floer.PlanarGraphContinuation
