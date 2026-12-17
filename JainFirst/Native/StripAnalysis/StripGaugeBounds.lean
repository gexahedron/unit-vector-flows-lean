module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import JainFirst.Floer.Strip
import all JainFirst.Floer.Strip

/-! A smooth frame which is constant on both strip ends has a bounded first
jet and exponentially bounded first derivative in the closed strip. -/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Pt" => (ℝ × ℝ)

/-- A smooth field with a fixed value on both ends has uniform first-jet bounds
on the strip, and its first derivative has genuine compact longitudinal support. -/
theorem exists_strip_exp_derivative_of_plateau
    (A : Pt → V) (hA : ContDiff ℝ ∞ A) (a : V) {R : ℝ}
    (hEnd : ∀ z, R ≤ |z.1| → A z = a) :
    ∃ M ≥ (0 : ℝ), (∀ z ∈ Floer.closedStrip, ‖A z‖ + ‖fderiv ℝ A z‖ ≤ M) ∧
      ∀ κ ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
        ‖fderiv ℝ A z‖ ≤ (M * Real.exp (κ * R)) * Real.exp (-κ * |z.1|) := by
  let K : Set Pt := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hD : Continuous (fderiv ℝ A) := hA.continuous_fderiv (by simp)
  have hCont : Continuous (fun z ↦ ‖A z‖ + ‖fderiv ℝ A z‖) :=
    hA.continuous.norm.add hD.norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hCont.continuousOn
  let N := max M ‖a‖
  have hN : 0 ≤ N := (norm_nonneg a).trans (le_max_right _ _)
  have hTail (z : Pt) (hz : R < |z.1|) : fderiv ℝ A z = 0 := by
    have hEq : A =ᶠ[𝓝 z] fun _ ↦ a := by
      filter_upwards [((continuous_abs.comp continuous_fst).tendsto z).eventually
        (Ioi_mem_nhds hz)] with w hw
      exact hEnd w (le_of_lt hw)
    exact ((hasFDerivAt_const a z).congr_of_eventuallyEq hEq).fderiv
  have hBound (z : Pt) (hz : z ∈ Floer.closedStrip) : ‖A z‖ + ‖fderiv ℝ A z‖ ≤ N := by
    by_cases hs : |z.1| ≤ R
    · have h : z ∈ K := ⟨abs_le.mp hs, hz⟩
      exact (Real.le_norm_self _).trans ((hM z h).trans (le_max_left _ _))
    · have hs' := lt_of_not_ge hs
      rw [hEnd z hs'.le, hTail z hs', norm_zero, add_zero]
      exact le_max_right _ _
  refine ⟨N, hN, hBound, fun κ hκ z hz ↦ ?_⟩
  by_cases hs : |z.1| ≤ R
  · refine ((le_add_of_nonneg_left (norm_nonneg _)).trans (hBound z hz)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hN (Real.one_le_exp_iff.mpr (by nlinarith [mul_nonneg hκ (sub_nonneg.mpr hs)]))
  · rw [hTail z (lt_of_not_ge hs), norm_zero]
    positivity

end JainFirst.Native.StripAnalysis

