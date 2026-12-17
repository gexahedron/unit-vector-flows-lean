module

public import TauCeti.Analysis.Distribution.DuBoisReymond
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Weak real trajectory equations and their integrating factors. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- The distributional equation with smooth integrating factor has the same
one-dimensional solution space as the classical scalar ODE. -/
theorem exists_ae_eq_scalarTrajectory_of_weak (u B b : ℝ → ℝ)
    (hu : LocallyIntegrable u) (hB : ContDiff ℝ ∞ B)
    (hB' : ∀ s, HasDerivAt B (b s) s)
    (hWeak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ s, (deriv φ s - b s * φ s) * u s = 0) :
    ∃ c : ℝ, u =ᵐ[volume] fun s ↦ Real.exp (-B s) * c := by
  let w (s : ℝ) := Real.exp (B s) * u s
  have hw : LocallyIntegrable w := hu.continuous_mul hB.exp.continuous
  have hTest (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψC : HasCompactSupport ψ) :
    ∫ s, (deriv ψ s + 0 * ψ s) • w s = 0 := by
    let φ (s : ℝ) := Real.exp (B s) * ψ s
    have hφ : ContDiff ℝ ∞ φ := hB.exp.mul hψ
    have hφC : HasCompactSupport φ := hψC.mul_left
    have hD (s : ℝ) : deriv φ s - b s * φ s = Real.exp (B s) * deriv ψ s := by
      have h := ((hB' s).exp.mul ((hψ.differentiable (by simp) s).hasDerivAt)).deriv
      rw [show deriv φ s = _ from h]
      dsimp only [φ]
      ring
    have he : (fun s : ℝ ↦ (deriv ψ s + 0 * ψ s) • w s) =
        fun s ↦ (deriv φ s - b s * φ s) * u s := by
      funext s
      rw [hD]
      dsimp only [w, smul_eq_mul]
      ring
    rw [he]
    exact hWeak φ hφ hφC
  obtain ⟨c, hc⟩ := hw.exists_ae_eq_exp_smul_of_integral_deriv_add_mul_smul_eq_zero 0 hTest
  refine ⟨c, ?_⟩
  filter_upwards [hc] with s hs
  change Real.exp (B s) * u s = Real.exp (0 * s) • c at hs
  rw [zero_mul, Real.exp_zero, one_smul] at hs
  calc
    u s = Real.exp (-B s) * (Real.exp (B s) * u s) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-B s) * c := congrArg (Real.exp (-B s) * ·) hs

/-- A bounded solution cannot have a nonzero scalar coefficient on an end
where the integrating factor of the homogeneous equation grows. -/
theorem scalarTrajectory_coefficient_eq_zero_of_bounded {l : Filter ℝ} [l.NeBot]
    {u B : ℝ → ℝ} {c M : ℝ} (hB : Continuous B) (hEnd : Tendsto B l atBot)
    (hEq : u =ᵐ[volume] fun s ↦ Real.exp (-B s) * c)
    (hBound : ∀ᵐ s ∂volume, ‖u s‖ ≤ M) : c = 0 := by
  let g (s : ℝ) := Real.exp (-B s) * c
  have hg : Continuous g := hB.neg.rexp.mul continuous_const
  have hMg : ∀ s, ‖g s‖ ≤ M := by
    let H (s : ℝ) := max (‖g s‖ - M) 0
    have hH : Continuous H := (hg.norm.sub continuous_const).max continuous_const
    have hH0 : H =ᵐ[(volume : Measure ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hEq, hBound] with s hs hm
      change u s = g s at hs
      dsimp only [H]
      rw [← hs, max_eq_right (sub_nonpos.mpr hm)]
    have hh := Measure.eq_of_ae_eq hH0 hH continuous_const
    intro s
    have h := le_max_left (‖g s‖ - M) 0
    change ‖g s‖ - M ≤ H s at h
    rw [hh] at h
    linarith
  by_contra hn
  have hExp : Tendsto (fun s ↦ Real.exp (-B s)) l atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp hEnd)
  have ht := hExp.const_mul_atTop (norm_pos_iff.mpr hn)
  obtain ⟨s, hs⟩ := ((tendsto_atTop.1 ht) (M + 1)).exists
  have h := hMg s
  rw [show g s = Real.exp (-B s) * c from rfl, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  linarith [mul_comm (Real.exp (-B s)) ‖c‖]

end JainFirst.Native.StripAnalysis

