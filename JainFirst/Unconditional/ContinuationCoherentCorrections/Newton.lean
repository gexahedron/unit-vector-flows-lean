module

public import JainFirst.StripGluingNewton
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniform exponential Newton corrections on the retained slices

The source and target may depend on the breaking and on its neck.  The
section, its centre derivative, its supplied right inverse and its region
are parameters throughout.  This construction selects only zeros; it does
not replace an equation, a slice, a weight or a right inverse.

The analytic inputs are the original preglue residual, quadratic remainder
and bounded slice inverse.  A common radius and a later neck are selected
before every member.  The zeros lie strictly inside half that radius, which
is needed by the moving-slice continuity argument.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.StripGluing

set_option autoImplicit false

/-- A positive radius small enough for the quantitative contraction, with
room inside the original coordinate ball. -/
theorem exists_newton_radius {ρ B C : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ r > (0 : ℝ), r < ρ ∧ 4 * B * C * r ≤ 1 := by
  let r := min (ρ / 2) (1 / (4 * B * C + 1))
  have hden : 0 < 4 * B * C + 1 := by positivity
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨r, hr, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  have hBC : 0 ≤ 4 * B * C := by positivity
  calc
    4 * B * C * r ≤ 4 * B * C * (1 / (4 * B * C + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hBC
    _ ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hden).2 (by linarith)

/-- The exponentially decaying error is uniformly smaller than a fixed
positive radius after one neck threshold. -/
theorem exists_exponential_neck {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (A start : ℝ) :
    ∃ N : ℝ, start ≤ N ∧ ∀ R : ℝ, N ≤ R → A * Real.exp (-(κ * R)) < r / 2 := by
  have hTend : Tendsto (fun R : ℝ ↦ A * Real.exp (-(κ * R))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul A
    simpa [Function.comp_def] using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hTend.eventually (gt_mem_nhds (half_pos hr)))
  exact ⟨max start N, le_max_left _ _, fun R hR ↦ hN R ((le_max_right _ _).trans hR)⟩

variable {P : Type*} {E F : P → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]
  [∀ p, CompleteSpace (E p)]
  [∀ p, NormedAddCommGroup (F p)] [∀ p, NormedSpace ℝ (F p)]

/-- Construct one family of zeros on the exact supplied slices.  The
constants are uniform before the parameter, and the original inverse is
retained at every parameter.  No zero or coherent family is a hypothesis.

The index `p` can be a dependent pair consisting of a member of the finite
breaking carrier and an admitted neck.  Thus one application makes a single
choice on the whole carrier, including different source and target types.
-/
theorem exists_uniform_exponential_slice_zeros
    (length : P → ℝ) (f : ∀ p, E p → F p)
    (D : ∀ p, E p →L[ℝ] F p) (Q : ∀ p, F p →L[ℝ] E p)
    (region : ∀ p, Set (E p)) {ρ B C κ A start : ℝ}
    (hρ : 0 < ρ) (hB : 0 < B) (hC : 0 ≤ C) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hregion : ∀ p, closedBall (0 : E p) ρ ⊆ region p)
    (hDQ : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ (F p))
    (hQ : ∀ p, ‖Q p‖ ≤ B)
    (hquadratic : ∀ p, ∀ x ∈ closedBall (0 : E p) ρ,
      ∀ y ∈ closedBall (0 : E p) ρ,
      ‖remainder (f p) (D p) x - remainder (f p) (D p) y‖ ≤
        C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hresidual : ∀ p, start ≤ length p →
      ‖f p 0‖ ≤ A * Real.exp (-(κ * length p))) :
    ∃ r > (0 : ℝ), r < ρ ∧ 4 * B * C * r ≤ 1 ∧
      ∃ N : ℝ, start ≤ N ∧
        ∃ x : ∀ p, N ≤ length p → E p,
          ∀ (p : P) (hp : N ≤ length p),
            closedBall (0 : E p) r ⊆ region p ∧
            x p hp ∈ closedBall (0 : E p) r ∧ x p hp ∈ region p ∧
            x p hp ∈ (Q p).range ∧ f p (x p hp) = 0 ∧
            ‖x p hp‖ ≤ (2 * B * A) * Real.exp (-(κ * length p)) ∧
            ‖x p hp‖ < r / 2 ∧
            (∀ y ∈ closedBall (0 : E p) r,
              y ∈ (Q p).range → f p y = 0 → y = x p hp) := by
  obtain ⟨r, hr, hrρ, hsmall⟩ := exists_newton_radius hρ hB.le hC
  obtain ⟨N, hN, hsize⟩ := exists_exponential_neck hκ hr (2 * B * A) start
  have hball (p : P) : closedBall (0 : E p) r ⊆ closedBall (0 : E p) ρ :=
    closedBall_subset_closedBall hrρ.le
  have hex (p : P) (hp : N ≤ length p) :
      ∃ x ∈ closedBall (0 : E p) r, x ∈ (Q p).range ∧ f p x = 0 ∧
        ‖x‖ ≤ 2 * B * ‖f p 0‖ ∧
        (∀ y ∈ closedBall (0 : E p) r, y ∈ (Q p).range → f p y = 0 → y = x) := by
    have he := hresidual p (hN.trans hp)
    have hs := hsize (length p) hp
    have hdefect : B * ‖f p 0‖ ≤ r / 2 := by
      have h := mul_le_mul_of_nonneg_left he hB.le
      have hz : 0 ≤ B * ‖f p 0‖ := mul_nonneg hB.le (norm_nonneg _)
      nlinarith
    obtain ⟨x, hx, hxQ, hx0, hnorm, huniq, _⟩ :=
      exists_unique_zero_in_slice (f p) (D p) (Q p) hB.le hC hr.le
        (hDQ p) (hQ p)
        (fun u hu v hv ↦ hquadratic p u (hball p hu) v (hball p hv)) hsmall hdefect
    exact ⟨x, hx, hxQ, hx0, hnorm, huniq⟩
  choose x hx hxQ hx0 hnorm huniq using hex
  refine ⟨r, hr, hrρ, hsmall, N, hN, x, fun p hp ↦ ?_⟩
  have hbound : ‖x p hp‖ ≤ (2 * B * A) * Real.exp (-(κ * length p)) := by
    calc
      ‖x p hp‖ ≤ 2 * B * ‖f p 0‖ := hnorm p hp
      _ ≤ 2 * B * (A * Real.exp (-(κ * length p))) :=
        mul_le_mul_of_nonneg_left (hresidual p (hN.trans hp)) (by positivity)
      _ = (2 * B * A) * Real.exp (-(κ * length p)) := by ring
  exact ⟨(hball p).trans (hregion p), hx p hp, hregion p (hball p (hx p hp)),
    hxQ p hp, hx0 p hp, hbound, hbound.trans_lt (hsize (length p) hp), huniq p hp⟩

end JainFirst.Unconditional.ContinuationCoherentCorrections
