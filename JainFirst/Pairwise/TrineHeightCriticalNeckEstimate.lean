module

public import JainFirst.Pairwise.TrineHeightCriticalNeckPointwise
public import JainFirst.Pairwise.TrineHeightCriticalNeckOscillation
public import JainFirst.BubbleHalfAnnulusEnergy
import all JainFirst.CompactnessG3cBoundaryRemoval
import all TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck

/-!
# Uniform image control for closed finite boundary necks

The actual finite-half-annulus energy estimate and the uniform mean-value
threshold control the image of the entire closed middle neck. The bound
is independent of its logarithmic length and includes both real rays.
No extension across the missing half-disc is assumed.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped OnePoint InnerProductSpace

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem halfAnnulus_norm_le_of_pointwise
    {Q : ℂ →L[ℝ] V} {J : V →L[ℝ] V} {ρ α β γ C E M : ℝ}
    (hρ : 0 < ρ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hCR : Q I = J (Q 1)) (hJ : ‖J‖ ≤ M)
    (h : π * ρ ^ 2 * ‖Q 1‖ ^ 2 ≤ C * (max α β ^ (2 * γ) * E)) :
    ‖Q‖ ≤ (1 + M) * √(C * E / π) * (α ^ γ + β ^ γ) / ρ := by
  have hm : 0 ≤ max α β := le_max_of_le_left hα
  have hM : 0 ≤ M := (norm_nonneg _).trans hJ
  rw [show 2 * γ = γ * 2 by ring, Real.rpow_mul hm, Real.rpow_two] at h
  have h1 : ρ * ‖Q 1‖ ≤ √(C * E / π) * max α β ^ γ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,
      mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith only [h]
  have h2 : max α β ^ γ ≤ α ^ γ + β ^ γ := by
    have hα' : 0 ≤ α ^ γ := Real.rpow_nonneg hα _
    have hβ' : 0 ≤ β ^ γ := Real.rpow_nonneg hβ _
    rcases max_choice α β with hm' | hm' <;> rw [hm'] <;> linarith
  have h3 : ‖Q 1‖ ≤ √(C * E / π) * (α ^ γ + β ^ γ) / ρ := by
    rw [le_div_iff₀ hρ, mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  calc
    ‖Q‖ ≤ (1 + M) * (√(C * E / π) * (α ^ γ + β ^ γ) / ρ) :=
      Q.norm_le_of_apply_I_eq hCR hJ h3
    _ = _ := by ring

/-- One compact-family threshold controls the image of every closed
middle half-annulus, including both real boundary rays. -/
theorem exists_uniform_halfAnnulus_oscillation_of_tendstoContDiffAt
    {J : OnePoint ℕ → V → V →L[ℝ] V} {W K : Set V} {L : Submodule ℝ V}
    (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (hconv : ∀ x ∈ K, TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ J n) (J ∞) atTop x)
    (hJsq : ∀ p, ∀ x ∈ K, ∀ v, J p x (J p x v) = -v)
    (hJL : ∀ p, ∀ x ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p x w⟫_ℝ = 0) :
    ∃ δ > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃ω : SymplecticForm V⦄
      ⦃O : Set ℂ⦄ ⦃z₀ : ℂ⦄ ⦃a b c M : ℝ⦄,
      0 < a → 0 < c → z₀.im = 0 → IsOpen O →
      {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} ⊆ O →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ O) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderivWithin ℝ u boundaryHalfPlane z I =
          J p (u z) (fderivWithin ℝ u boundaryHalfPlane z 1)) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
        c * ‖v‖ ^ 2 ≤ ω v (J p (u z) v)) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        ‖J p (u z)‖ ≤ M) →
      (∀ v ∈ L, ∀ w ∈ L, ω v w = 0) →
      (∀ z ∈ O, z.im = 0 → u z ∈ L) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, u z ∈ K) →
      (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) < δ →
      ∀ ⦃r₁ r₂ : ℝ⦄, 2 * a ≤ r₁ → 3 * r₂ ≤ 2 * b →
      ∀ w₁ ∈ {z : ℂ | 0 ≤ z.im ∧ r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂},
      ∀ w₂ ∈ {z : ℂ | 0 ≤ z.im ∧ r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂},
        ‖u w₁ - u w₂‖ ≤
          (1 + M) * (π + 1 / (c / boundaryPunctureEnergyConstant ω M)) *
            √(2048 * (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
              ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) / π) *
            ((2 * a / r₁) ^ (c / boundaryPunctureEnergyConstant ω M) +
              (3 * r₂ / (2 * b)) ^ (c / boundaryPunctureEnergyConstant ω M)) := by
  obtain ⟨δ, hδ, hpt⟩ := exists_uniform_halfAnnulus_pointwise
    hW hJ hK hKW hconv hJsq hJL
  refine ⟨δ, hδ, ?_⟩
  intro p u ω O z₀ a b c M ha hc hz₀ hO hSO hu hCR htame hJM hLω huL huK hE
    r₁ r₂ h₁ h₂ w₁ hw₁ w₂ hw₂
  have hr₁ : 0 < r₁ := by linarith
  have hb : 0 < b := by linarith [hw₁.2.1, hw₁.2.2]
  have hmem {z : ℂ} (hz : 0 ≤ z.im) (hz₁ : r₁ ≤ ‖z - z₀‖) (hz₂ : ‖z - z₀‖ ≤ r₂) :
      z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} :=
    ⟨hz, by linarith, by linarith⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hJM w₁ (hmem hw₁.1 hw₁.2.1 hw₁.2.2))
  let γ := c / boundaryPunctureEnergyConstant ω M
  have hγ : 0 < γ := div_pos hc (boundaryPunctureEnergyConstant_pos hM)
  let E := ∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
    ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2
  have hEn : 0 ≤ E := by dsimp [E]; positivity
  have h := halfAnnulus_norm_sub_le_of_weighted_derivative_bound
    (u := u) (K := (1 + M) * √(2048 * E / π))
    (α := 2 * a) (β := 3 / (2 * b)) (γ := γ)
    (by positivity) (by positivity) (by positivity) hγ hr₁ hz₀
    (fun z hz hz₁ hz₂ ↦
      (differentiableWithinAt_inter (hO.mem_nhds (hSO (hmem hz hz₁ hz₂)))).1
        ((hu.differentiableOn (by norm_num)) z ⟨hz, hSO (hmem hz hz₁ hz₂)⟩))
    (fun z hz hz₁ hz₂ ↦ by
      have hρ : 0 < ‖z - z₀‖ := hr₁.trans_le hz₁
      have hp := hpt (p := p) ha hc hz₀ hO hSO hu hCR htame hJM hLω huL huK hE
        z hz (h₁.trans hz₁) (by linarith)
      have hExp : 2 * c / boundaryPunctureEnergyConstant ω M = 2 * γ := by dsimp [γ]; ring
      rw [hExp] at hp
      have hn := halfAnnulus_norm_le_of_pointwise hρ
        (by positivity : 0 ≤ 2 * a / ‖z - z₀‖)
        (by positivity : 0 ≤ 3 * ‖z - z₀‖ / (2 * b)) hEn (by norm_num : (0 : ℝ) ≤ 2048)
        (hCR z (hmem hz hz₁ hz₂)) (hJM z (hmem hz hz₁ hz₂)) hp
      simpa only [show ‖z - z₀‖ * (3 / (2 * b)) = 3 * ‖z - z₀‖ / (2 * b) by ring] using hn)
    hw₁ hw₂
  refine h.trans_eq ?_
  dsimp only [E, γ]
  rw [show r₂ * (3 / (2 * b)) = 3 * r₂ / (2 * b) by ring]
  ring

end JainFirst.StripCompactness
