module

public import JainFirst.Pairwise.TrineHeightCriticalNeckGraph
import all JainFirst.CompactnessG3cBoundaryRemoval

/-!
# Small image from the original graph energy

For fixed taming and operator bounds, every closed middle half-annulus
has image diameter bounded by one constant times the square root of the
original graph energy. The constant and threshold are independent of
the radii, their ratio, the map and the member of the converging family.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped OnePoint InnerProductSpace

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Source graph energy controls every pair of points in the closed
middle neck, uniformly in its length and in the converging family. -/
theorem exists_uniform_sourceDependent_halfAnnulus_smallImage
    {J : OnePoint ℕ → ℂ × V → V →L[ℝ] V}
    {W : Set (ℂ × V)} {D : Set ℂ} {K : Set V} {L : Submodule ℝ V}
    (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hconv : ∀ q ∈ D ×ˢ K,
      TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ J n) (J ∞) atTop q)
    (hJsq : ∀ p, ∀ q ∈ D ×ˢ K, ∀ v, J p q (J p q v) = -v)
    (hJL : ∀ p, ∀ q ∈ W, q.1.im = 0 → q.2 ∈ L →
      ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p q w⟫_ℝ = 0)
    {ω : SymplecticForm V} {c M : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hM : 1 ≤ M) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄
      ⦃O : Set ℂ⦄ ⦃z₀ : ℂ⦄ ⦃a b : ℝ⦄,
      0 < a → z₀.im = 0 → IsOpen O →
      {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} ⊆ O →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ O) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderivWithin ℝ u boundaryHalfPlane z I =
          J p (z, u z) (fderivWithin ℝ u boundaryHalfPlane z 1)) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
        c * ‖v‖ ^ 2 ≤ ω v (J p (z, u z) v)) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        ‖J p (z, u z)‖ ≤ M) →
      (∀ v ∈ L, ∀ w ∈ L, ω v w = 0) →
      (∀ z ∈ O, z.im = 0 → u z ∈ L) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, z ∈ D ∧ u z ∈ K) →
      (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        (1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2)) < δ →
      ∀ w₁ ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * a ≤ ‖z - z₀‖ ∧ 3 * ‖z - z₀‖ ≤ 2 * b},
      ∀ w₂ ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * a ≤ ‖z - z₀‖ ∧ 3 * ‖z - z₀‖ ≤ 2 * b},
        ‖u w₁ - u w₂‖ ≤ C * √(∫ z in
          {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
            (1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2)) := by
  obtain ⟨δ, hδ, hneck⟩ := exists_uniform_sourceDependent_halfAnnulus_oscillation
    hW hJ hD hK hDKW hconv hJsq hJL
  let γ := c / boundaryPunctureEnergyConstant (bubbleGraphForm ω) M
  have hγ : 0 < γ := div_pos hc (boundaryPunctureEnergyConstant_pos (zero_le_one.trans hM))
  let C := 2 * (1 + M) * (π + 1 / γ) * √(2048 / π)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro p u O z₀ a b ha hz₀ hO hSO hu hCR htame hJM hLω huL huK hE w₁ hw₁ w₂ hw₂
  have hb : 0 < b := by linarith [hw₁.2.1, hw₁.2.2]
  have h := hneck (p := p) (u := u) ha hc hc1 hM hz₀ hO hSO hu hCR htame hJM hLω huL huK hE
    (r₁ := 2 * a) (r₂ := 2 * b / 3) le_rfl (by linarith)
    w₁ ⟨hw₁.1, hw₁.2.1, by linarith [hw₁.2.2]⟩
    w₂ ⟨hw₂.1, hw₂.2.1, by linarith [hw₂.2.2]⟩
  have ha' : 2 * a / (2 * a) = 1 := div_self (by positivity)
  have hb' : 3 * (2 * b / 3) / (2 * b) = 1 := by field_simp
  rw [ha', hb', Real.one_rpow, one_add_one_eq_two] at h
  let E := ∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
    (1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2)
  have hsqrt : √(2048 * E / π) = √(2048 / π) * √E := by
    rw [show 2048 * E / π = (2048 / π) * E by ring, Real.sqrt_mul (by positivity)]
  refine h.trans_eq ?_
  change (1 + M) * (π + 1 / γ) * √(2048 * E / π) * 2 = C * √E
  rw [hsqrt]
  dsimp only [C]
  ring

end JainFirst.StripCompactness
