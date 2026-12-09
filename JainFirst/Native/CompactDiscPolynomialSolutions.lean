module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomial solutions with a rotating real boundary condition

For every integer twist `k ≥ -1`, a polynomial in `z` and `conj z` has a global
smooth solution of the scalar inhomogeneous Cauchy--Riemann equation whose values
on the unit circle satisfy `ξ z = z ^ k * conj (ξ z)`. The construction integrates
each conjugate monomial and adds one holomorphic monomial. It includes arbitrary
complex coefficients and finite sums; no boundary regularity theorem is used.
-/

@[expose] public noncomputable section

open Complex ComplexConjugate TauCeti
open scoped ContDiff

namespace JainFirst.Native.CompactDiscPolynomial

set_option backward.isDefEq.respectTransparency false

/-- The boundary Fourier exponent of a conjugate-monomial primitive. -/
def boundaryExponent (a b : ℕ) : ℤ := (a : ℤ) - ((b + 1 : ℕ) : ℤ)

/-- A global primitive of `c * z ^ a * conj z ^ b`. -/
def primitive (c : ℂ) (a b : ℕ) (z : ℂ) : ℂ :=
  (c / (b + 1 : ℂ)) * z ^ a * (conj z) ^ (b + 1)

/-- A holomorphic correction enforcing the rotating real boundary condition. -/
def correction (k : ℤ) (c : ℂ) (a b : ℕ) (z : ℂ) : ℂ :=
  if 0 ≤ boundaryExponent a b then
    -(c / (b + 1 : ℂ)) * z ^ (boundaryExponent a b).toNat
  else
    conj (c / (b + 1 : ℂ)) * z ^ (k - boundaryExponent a b).toNat

/-- The explicit scalar polynomial solution. -/
def solution (k : ℤ) (c : ℂ) (a b : ℕ) (z : ℂ) : ℂ :=
  primitive c a b z + correction k c a b z

theorem primitive_contDiff (c : ℂ) (a b : ℕ) :
    ContDiff ℝ ∞ (primitive c a b) :=
  (contDiff_const.mul (contDiff_id.pow a)).mul (conjCLE.contDiff.pow (b + 1))

theorem correction_contDiff (k : ℤ) (c : ℂ) (a b : ℕ) :
    ContDiff ℝ ∞ (correction k c a b) := by
  unfold correction
  split_ifs <;> exact contDiff_const.mul (contDiff_id.pow _)

theorem solution_contDiff (k : ℤ) (c : ℂ) (a b : ℕ) :
    ContDiff ℝ ∞ (solution k c a b) :=
  (primitive_contDiff c a b).add (correction_contDiff k c a b)

private theorem conjWirtingerDeriv_conj_apply_one (z : ℂ) :
    conjWirtingerDeriv (conj : ℂ → ℂ) z 1 = 1 := by
  have h : (conj : ℂ → ℂ) = wirtingerPartsCLM (0 : ℂ) 1 := by
    funext w
    simp
  rw [h, conjWirtingerDeriv_wirtingerPartsCLM_apply_one]

theorem primitive_conjWirtingerDeriv (c : ℂ) (a b : ℕ) (z : ℂ) :
    conjWirtingerDeriv (primitive c a b) z 1 = c * z ^ a * (conj z) ^ b := by
  have hh : DifferentiableAt ℂ (fun w : ℂ ↦ (c / (b + 1 : ℂ)) * w ^ a) z :=
    (differentiableAt_const _).mul (differentiableAt_id.pow a)
  have hconj : DifferentiableAt ℝ (conj : ℂ → ℂ) z := by
    have hfun : (conj : ℂ → ℂ) = (conjCLE : ℂ → ℂ) := by
      funext w
      exact (conjCLE_apply w).symm
    rw [hfun]
    exact conjCLE.differentiableAt
  have hc : DifferentiableAt ℝ (fun w : ℂ ↦ (conj w) ^ (b + 1)) z :=
    hconj.pow (b + 1)
  have hb : (b + 1 : ℂ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero b
  unfold primitive
  rw [conjWirtingerDeriv_fun_mul (hh.restrictScalars ℝ) hc,
    hh.conjWirtingerDeriv_eq_zero,
    conjWirtingerDeriv_fun_pow hconj (b + 1)]
  simp only [add_apply, smul_apply,
    zero_apply, smul_eq_mul, mul_zero, add_zero,
    conjWirtingerDeriv_conj_apply_one, mul_one, Nat.add_sub_cancel]
  push_cast
  field_simp

theorem correction_conjWirtingerDeriv (k : ℤ) (c : ℂ) (a b : ℕ) (z : ℂ) :
    conjWirtingerDeriv (correction k c a b) z = 0 := by
  apply DifferentiableAt.conjWirtingerDeriv_eq_zero
  unfold correction
  split_ifs <;> exact (differentiableAt_const _).mul (differentiableAt_id.pow _)

/-- The construction solves the equation with the standard `∂̄` normalization. -/
theorem solution_conjWirtingerDeriv (k : ℤ) (c : ℂ) (a b : ℕ) (z : ℂ) :
    conjWirtingerDeriv (solution k c a b) z 1 = c * z ^ a * (conj z) ^ b := by
  have hp := (primitive_contDiff c a b).differentiable (by simp) |>.differentiableAt (x := z)
  have hc := (correction_contDiff k c a b).differentiable (by simp) |>.differentiableAt (x := z)
  change conjWirtingerDeriv (primitive c a b + correction k c a b) z 1 = _
  rw [conjWirtingerDeriv_add hp hc, correction_conjWirtingerDeriv]
  simpa only [add_zero] using primitive_conjWirtingerDeriv c a b z

private theorem norm_one_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h
  simp [h] at hz

private theorem conj_zpow_norm_one {z : ℂ} (hz : ‖z‖ = 1) (n : ℤ) :
    conj (z ^ n) = z ^ (-n) := by
  rw [map_zpow₀, ← Complex.inv_eq_conj hz, inv_zpow']

private theorem primitive_on_circle (c : ℂ) (a b : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    primitive c a b z = (c / (b + 1 : ℂ)) * z ^ boundaryExponent a b := by
  rw [boundaryExponent, zpow_natCast_sub_natCast₀ (norm_one_ne_zero hz)]
  simp only [primitive, ← Complex.inv_eq_conj hz, inv_pow, div_eq_mul_inv]
  ring

private theorem paired_modes_boundary (k n : ℤ) (d : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    d * z ^ n + conj d * z ^ (k - n) =
      z ^ k * conj (d * z ^ n + conj d * z ^ (k - n)) := by
  have hz0 := norm_one_ne_zero hz
  simp only [map_add, map_mul, conj_conj, conj_zpow_norm_one hz]
  rw [mul_add]
  calc
    d * z ^ n + conj d * z ^ (k - n) =
        conj d * (z ^ k * z ^ (-n)) + d * (z ^ k * z ^ (-(k - n))) := by
      rw [← zpow_add₀ hz0, ← zpow_add₀ hz0]
      have h₁ : k + -n = k - n := by omega
      have h₂ : k + -(k - n) = n := by omega
      rw [h₁, h₂]
      ring
    _ = _ := by ring

/-- The rotating real boundary condition is exact, including the twist `-1`. -/
theorem solution_boundary (k : ℤ) (hk : -1 ≤ k) (c : ℂ) (a b : ℕ)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    solution k c a b z = z ^ k * conj (solution k c a b z) := by
  have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  unfold solution correction
  rw [primitive_on_circle c a b hz']
  split_ifs with hn
  · rw [← zpow_natCast z (boundaryExponent a b).toNat,
      Int.toNat_of_nonneg hn]
    simp
  · have hm : 0 ≤ k - boundaryExponent a b := by omega
    rw [← zpow_natCast z (k - boundaryExponent a b).toNat,
      Int.toNat_of_nonneg hm]
    exact paired_modes_boundary k (boundaryExponent a b) (c / (b + 1 : ℂ)) hz'

/-- Every scalar conjugate monomial has a global smooth solution with the prescribed trace. -/
theorem exists_monomial_solution (k : ℤ) (hk : -1 ≤ k) (c : ℂ) (a b : ℕ) :
    ∃ ξ : ℂ → ℂ, ContDiff ℝ ∞ ξ ∧
      (∀ z, conjWirtingerDeriv ξ z 1 = c * z ^ a * (conj z) ^ b) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ξ z = z ^ k * conj (ξ z)) :=
  ⟨solution k c a b, solution_contDiff k c a b,
    solution_conjWirtingerDeriv k c a b, fun _ hz ↦ solution_boundary k hk c a b hz⟩

/-- Finite polynomial right-hand sides admit smooth solutions in the same rotating line. -/
theorem exists_finite_sum_solution {ι : Type*} (s : Finset ι) (k : ℤ) (hk : -1 ≤ k)
    (c : ι → ℂ) (a b : ι → ℕ) :
    ∃ ξ : ℂ → ℂ, ContDiff ℝ ∞ ξ ∧
      (∀ z, conjWirtingerDeriv ξ z 1 = ∑ i ∈ s, c i * z ^ a i * (conj z) ^ b i) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ξ z = z ^ k * conj (ξ z)) := by
  let ξ : ℂ → ℂ := fun z ↦ ∑ i ∈ s, solution k (c i) (a i) (b i) z
  have hξ : ContDiff ℝ ∞ ξ := ContDiff.sum fun i _ ↦ solution_contDiff k (c i) (a i) (b i)
  refine ⟨ξ, hξ, ?_, ?_⟩
  · intro z
    have hd : ∀ i ∈ s, DifferentiableAt ℝ (solution k (c i) (a i) (b i)) z :=
      fun i _ ↦ (solution_contDiff k (c i) (a i) (b i)).differentiable (by simp)
        |>.differentiableAt
    change conjWirtingerDeriv (fun z ↦ ∑ i ∈ s, solution k (c i) (a i) (b i) z) z 1 = _
    rw [conjWirtingerDeriv_fun_sum hd]
    simp only [sum_apply, solution_conjWirtingerDeriv]
  · intro z hz
    change (∑ i ∈ s, solution k (c i) (a i) (b i) z) =
      z ^ k * conj (∑ i ∈ s, solution k (c i) (a i) (b i) z)
    simp only [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ solution_boundary k hk (c i) (a i) (b i) hz

end JainFirst.Native.CompactDiscPolynomial
