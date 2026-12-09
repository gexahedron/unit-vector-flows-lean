module

public import JainFirst.StripGluingInverse
public import JainFirst.StripGluingNewton
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Uniform nonlinear correction of a preglued family

This is the functional-analytic assembly step for strip gluing. A bounded approximate inverse,
vanishing operator defect, a uniform quadratic estimate, and exponentially small equation
defect give actual zeros with exponentially small corrections. No geometric estimate is hidden
in a structure or an instance. The theorem does not construct the boundary Sobolev chart,
identify the represented zeros with smooth strips, or prove parameter recovery near breaking.
-/

public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.StripGluing

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Uniform analytic gluing from explicit estimates. The right inverse has norm at most
`2 B`; the correction has norm at most `4 B A exp (-δ R)`. The zero is unique in the ball
and the slice given by this right inverse, and is reached by Newton--Picard iteration.

In the geometric application `f R 0` is the pregluing defect in the equation's Sobolev norm.
Pointwise neck control alone is not this premise; its passage to that norm remains required.
-/
theorem eventually_exists_unique_zero_of_exp_defect
    (f : ℝ → E → F) (D : ℝ → E →L[ℝ] F) (S : ℝ → F →L[ℝ] E)
    {A B C δ r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 < r) (hδ : 0 < δ)
    (hS : ∀ᶠ R in atTop, ‖S R‖ ≤ B)
    (happrox : Tendsto (fun R ↦ ‖(D R).comp (S R) - ContinuousLinearMap.id ℝ F‖)
      atTop (𝓝 0))
    (hquadratic : ∀ᶠ R in atTop, ∀ x ∈ closedBall (0 : E) r,
      ∀ y ∈ closedBall (0 : E) r,
        ‖remainder (f R) (D R) x - remainder (f R) (D R) y‖ ≤
          C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hdefect : ∀ᶠ R in atTop, ‖f R 0‖ ≤ A * Real.exp (-(δ * R)))
    (hsmall : 8 * B * C * r ≤ 1) :
    ∀ᶠ R in atTop, ∃ (Q : F →L[ℝ] E) (x : E),
      (D R).comp Q = ContinuousLinearMap.id ℝ F ∧ ‖Q‖ ≤ 2 * B ∧
      x ∈ closedBall (0 : E) r ∧ x ∈ Q.range ∧ f R x = 0 ∧
      ‖x‖ ≤ 4 * B * A * Real.exp (-(δ * R)) ∧
      (∀ y ∈ closedBall (0 : E) r, y ∈ Q.range → f R y = 0 → y = x) ∧
      Tendsto (fun n : ℕ ↦ (picardMap (f R) (D R) Q)^[n] 0) atTop (𝓝 x) := by
  have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-(δ * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
  have hsize : ∀ᶠ R in atTop, (2 * B) * (A * Real.exp (-(δ * R))) ≤ r / 2 := by
    have ht : Tendsto (fun R : ℝ ↦ (2 * B) * (A * Real.exp (-(δ * R))))
        atTop (𝓝 0) := by simpa using (hexp.const_mul A).const_mul (2 * B)
    exact (ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < r / 2))).mono
      fun _ h ↦ h.le
  filter_upwards [eventually_exists_uniform_rightInverse D S hS happrox,
    hquadratic, hdefect, hsize] with R hR hq hd hs
  obtain ⟨Q, hDQ, hQ⟩ := hR
  have hsmall' : 4 * (2 * B) * C * r ≤ 1 := by nlinarith
  have hdefect' : (2 * B) * ‖f R 0‖ ≤ r / 2 :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans hs
  obtain ⟨x, hx, hslice, hzero, hnorm, huniq, hiter⟩ :=
    exists_unique_zero_in_slice (f R) (D R) Q (by positivity) hC hr.le hDQ hQ hq
      hsmall' hdefect'
  refine ⟨Q, x, hDQ, hQ, hx, hslice, hzero, ?_, huniq, hiter⟩
  calc
    ‖x‖ ≤ 2 * (2 * B) * ‖f R 0‖ := hnorm
    _ ≤ 2 * (2 * B) * (A * Real.exp (-(δ * R))) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

end JainFirst.StripGluing
