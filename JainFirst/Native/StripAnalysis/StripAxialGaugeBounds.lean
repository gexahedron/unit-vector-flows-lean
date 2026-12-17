module

public import JainFirst.Native.StripAnalysis.StripGaugeBounds
import all JainFirst.Floer.Strip

/-! Uniform first-jet bounds for strip gauges with different constant end values. -/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Pt" => (ℝ × ℝ)

/-- A smooth field constant past each longitudinal cutoff has a bounded first jet.
Its derivative obeys an exponential bound for every nonnegative rate. -/
theorem exists_strip_exp_derivative_of_two_plateaux
    (A : Pt → V) (hA : ContDiff ℝ ∞ A) (aₗ aᵣ : V) {R : ℝ}
    (hL : ∀ z : Pt, z.1 ≤ -R → A z = aₗ)
    (hR : ∀ z : Pt, R ≤ z.1 → A z = aᵣ) :
    ∃ M ≥ (0 : ℝ), (∀ z ∈ Floer.closedStrip, ‖A z‖ + ‖fderiv ℝ A z‖ ≤ M) ∧
      ∀ κ ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
        ‖fderiv ℝ A z‖ ≤ (M * Real.exp (κ * R)) * Real.exp (-κ * |z.1|) := by
  let K : Set Pt := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hD : Continuous (fderiv ℝ A) := hA.continuous_fderiv (by simp)
  have hCont : Continuous (fun z ↦ ‖A z‖ + ‖fderiv ℝ A z‖) :=
    hA.continuous.norm.add hD.norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hCont.continuousOn
  let N := max M (max ‖aₗ‖ ‖aᵣ‖)
  have hN : 0 ≤ N := (norm_nonneg aₗ).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hLT (z : Pt) (hz : z.1 < -R) : fderiv ℝ A z = 0 := by
    have hEq : A =ᶠ[𝓝 z] fun _ ↦ aₗ := by
      filter_upwards [(continuous_fst.tendsto z).eventually (Iio_mem_nhds hz)] with w hw
      exact hL w (mem_Iio.mp hw).le
    exact ((hasFDerivAt_const aₗ z).congr_of_eventuallyEq hEq).fderiv
  have hRT (z : Pt) (hz : R < z.1) : fderiv ℝ A z = 0 := by
    have hEq : A =ᶠ[𝓝 z] fun _ ↦ aᵣ := by
      filter_upwards [(continuous_fst.tendsto z).eventually (Ioi_mem_nhds hz)] with w hw
      exact hR w (mem_Ioi.mp hw).le
    exact ((hasFDerivAt_const aᵣ z).congr_of_eventuallyEq hEq).fderiv
  have hTail (z : Pt) (hz : R < |z.1|) :
      ‖A z‖ ≤ max ‖aₗ‖ ‖aᵣ‖ ∧ fderiv ℝ A z = 0 := by
    by_cases hz₀ : z.1 ≤ 0
    · rw [abs_of_nonpos hz₀] at hz
      have hs : z.1 < -R := by linarith only [hz]
      exact ⟨(congrArg norm (hL z hs.le)).le.trans (le_max_left _ _), hLT z hs⟩
    · rw [abs_of_nonneg (le_of_not_ge hz₀)] at hz
      exact ⟨(congrArg norm (hR z hz.le)).le.trans (le_max_right _ _), hRT z hz⟩
  have hBound (z : Pt) (hz : z ∈ Floer.closedStrip) : ‖A z‖ + ‖fderiv ℝ A z‖ ≤ N := by
    by_cases hs : |z.1| ≤ R
    · have h : z ∈ K := ⟨abs_le.mp hs, hz⟩
      exact (Real.le_norm_self _).trans ((hM z h).trans (le_max_left _ _))
    · obtain ⟨hb, hd⟩ := hTail z (lt_of_not_ge hs)
      rw [hd, norm_zero, add_zero]
      exact hb.trans (le_max_right _ _)
  refine ⟨N, hN, hBound, fun κ hκ z hz ↦ ?_⟩
  by_cases hs : |z.1| ≤ R
  · refine ((le_add_of_nonneg_left (norm_nonneg _)).trans (hBound z hz)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hN (Real.one_le_exp_iff.mpr
      (by nlinarith [mul_nonneg hκ (sub_nonneg.mpr hs)]))
  · rw [(hTail z (lt_of_not_ge hs)).2, norm_zero]
    positivity

end JainFirst.Native.StripAnalysis

