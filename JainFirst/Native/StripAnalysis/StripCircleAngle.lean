module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Topology.Circle.Degree

/-!
# Smooth angle lifts on the longitudinal axis

A smooth circle-valued function lifts to a smooth real angle. Prescribing plateaux in the
circle also gives exact real plateaux, with the original angles modulo full turns.
-/

public noncomputable section

open Filter Function Set
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Native.StripAnalysis

/-- A continuous lift of a smooth circle-valued curve is smooth. -/
theorem contDiff_of_circle_exp_eq
    (d : C(ℝ, Circle)) (hd : ContDiff ℝ ∞ (fun s : ℝ ↦ (d s : ℂ)))
    (θ : C(ℝ, ℝ)) (hθ : ∀ s, Circle.exp (θ s) = d s) :
    ContDiff ℝ ∞ θ := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  let a (s : ℝ) : ℂ := (d s : ℂ) / (d s₀ : ℂ)
  have ha : ContDiff ℝ ∞ a := by
    have hmul : ContDiff ℝ ∞ (fun s : ℝ ↦ (↑(d s₀) : ℂ)⁻¹ • (d s : ℂ)) :=
      hd.const_smul _
    simpa only [a, div_eq_inv_mul, smul_eq_mul] using hmul
  have hExp (s) : a s = Complex.exp ((↑(θ s - θ s₀) : ℂ) * Complex.I) := by
    rw [← Circle.coe_exp, Circle.exp_sub, hθ s, hθ s₀]
    rfl
  have ha₀ : a s₀ = 1 := div_self (Circle.coe_ne_zero _)
  have hre : ContDiff ℝ ∞ (fun s ↦ (a s).re) := Complex.reCLM.contDiff.comp ha
  have him : ContDiff ℝ ∞ (fun s ↦ (a s).im) := Complex.imCLM.contDiff.comp ha
  have hne : (a s₀).re ≠ 0 := by rw [ha₀]; simp
  have hsmooth : ContDiffAt ℝ ∞ (fun s ↦ θ s₀ + Real.arctan ((a s).im / (a s).re)) s₀ :=
    contDiffAt_const.add ((him.contDiffAt.div hre.contDiffAt hne).arctan)
  apply hsmooth.congr_of_eventuallyEq
  have hrange : ∀ᶠ s in 𝓝 s₀, θ s - θ s₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    (θ.continuous.continuousAt.sub continuousAt_const).preimage_mem_nhds
      (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) :
        Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 (θ s₀ - θ s₀))
  filter_upwards [hrange] with s hs
  rw [hExp s, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    ← Real.tan_eq_sin_div_cos, Real.arctan_tan hs.1 hs.2]
  ring

/-- A smooth circle-valued curve on the real line has a smooth angle lift. -/
theorem exists_contDiff_circle_angle
    (d : C(ℝ, Circle)) (hd : ContDiff ℝ ∞ (fun s : ℝ ↦ (d s : ℂ))) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ s, Circle.exp (θ s) = d s := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (d 0)
  obtain ⟨θ, -, hΘ⟩ :=
    (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts d 0 e₀ he₀).exists
  have hθ (s) : Circle.exp (θ s) = d s := congrFun hΘ s
  exact ⟨θ, contDiff_of_circle_exp_eq d hd θ hθ, hθ⟩

/-- On either closed ray with a fixed phase, a continuous lift has a single real plateau. -/
theorem exists_circle_angle_plateau
    {θ : ℝ → ℝ} (hθ : Continuous θ) (positive : Bool) (R q : ℝ)
    (h : ∀ s : ℝ, (if positive then R ≤ s else s ≤ -R) →
      Circle.exp (θ s) = Circle.exp q) :
    ∃ m : ℤ, ∀ s : ℝ, (if positive then R ≤ s else s ≤ -R) →
      θ s = q + m * (2 * Real.pi) := by
  cases positive
  · have hpre : IsPreconnected (Iic (-R)) := isPreconnected_Iic
    let := isPreconnected_iff_preconnectedSpace.mp hpre
    obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
      (G := fun s : Iic (-R) ↦ θ s) (G' := fun _ ↦ q)
      (hθ.comp continuous_subtype_val) continuous_const (fun s ↦ h s s.property)
    exact ⟨m, fun s hs ↦ hm ⟨s, hs⟩⟩
  · have hpre : IsPreconnected (Ici R) := isPreconnected_Ici
    let := isPreconnected_iff_preconnectedSpace.mp hpre
    obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
      (G := fun s : Ici R ↦ θ s) (G' := fun _ ↦ q)
      (hθ.comp continuous_subtype_val) continuous_const (fun s ↦ h s s.property)
    exact ⟨m, fun s hs ↦ hm ⟨s, hs⟩⟩

/-- A smooth circle curve with prescribed tail phases has a bounded smooth angle with real
   plateaux differing from the prescribed angles by integer full turns. -/
theorem exists_bounded_contDiff_circle_angle_of_plateau
    (d : C(ℝ, Circle)) (hd : ContDiff ℝ ∞ (fun s : ℝ ↦ (d s : ℂ)))
    (R l r : ℝ)
    (hl : ∀ s ≤ -R, d s = Circle.exp l) (hr : ∀ s ≥ R, d s = Circle.exp r) :
    ∃ (θ : ℝ →ᵇ ℝ) (m n : ℤ), ContDiff ℝ ∞ θ ∧
      (∀ s, Circle.exp (θ s) = d s) ∧
      (∀ s ≤ -R, θ s = l + m * (2 * Real.pi)) ∧
      (∀ s ≥ R, θ s = r + n * (2 * Real.pi)) := by
  obtain ⟨θ, hθ, hExp⟩ := exists_contDiff_circle_angle d hd
  obtain ⟨m, hm⟩ := exists_circle_angle_plateau hθ.continuous false R l
    (fun s hs ↦ (hExp s).trans (hl s hs))
  obtain ⟨n, hn⟩ := exists_circle_angle_plateau hθ.continuous true R r
    (fun s hs ↦ (hExp s).trans (hr s hs))
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := -R) (b := R)).image hθ.continuous).isBounded.exists_norm_le
  let C := max B (max ‖l + (m : ℝ) * (2 * Real.pi)‖ ‖r + (n : ℝ) * (2 * Real.pi)‖)
  have hnorm (s : ℝ) : ‖θ s‖ ≤ C := by
    by_cases hₗ : s ≤ -R
    · rw [hm s hₗ]
      exact (le_max_left _ _).trans (le_max_right _ _)
    by_cases hᵣ : R ≤ s
    · rw [hn s hᵣ]
      exact (le_max_right _ _).trans (le_max_right _ _)
    exact (hB (θ s) ⟨s, ⟨le_of_not_ge hₗ, le_of_not_ge hᵣ⟩, rfl⟩).trans (le_max_left _ _)
  let Θ : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup θ hθ.continuous C hnorm
  exact ⟨Θ, m, n, hθ, hExp, hm, hn⟩

end JainFirst.Native.StripAnalysis

