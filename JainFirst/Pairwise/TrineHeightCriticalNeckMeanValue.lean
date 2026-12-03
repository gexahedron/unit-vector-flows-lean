module

public import JainFirst.Unconditional.Extraction.SmallEnergy.EuclideanFamily
public import JainFirst.LagrangianBoundaryEnergy
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.BoundaryMeanValue
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.BoundaryPuncture

/-!
# One boundary mean-value threshold for a converging family

Compact-image convergence in `C²` gives a common threshold for the
boundary mean-value inequality. The derivative is taken within the
closed half-plane, including points on its real boundary. The threshold
precedes both the member of the family and the map being estimated.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped OnePoint InnerProductSpace

namespace JainFirst.StripCompactness

open JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Compact-image `C²` convergence and an adapted fixed linear boundary
give one mean-value threshold for every member, on the closed half-plane. -/
theorem exists_uniform_boundary_meanValue_of_tendstoContDiffAt
    {J : OnePoint ℕ → V → V →L[ℝ] V} {W K : Set V} {L : Submodule ℝ V}
    (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (hconv : ∀ x ∈ K, TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ J n) (J ∞) atTop x)
    (hJsq : ∀ p, ∀ x ∈ K, ∀ v, J p x (J p x v) = -v)
    (hL : IsClosed (L : Set V))
    (hJL : ∀ p, ∀ x ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p x w⟫_ℝ = 0) :
    ∃ δ > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃x z : ℂ⦄ ⦃r ρ : ℝ⦄,
      x.im = 0 → 0 ≤ z.im → 0 ≤ ρ → ball z ρ ⊆ ball x r →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ ball x r) →
      ContinuousOn (fun y ↦ fderivWithin ℝ u boundaryHalfPlane y 1)
        (boundaryHalfPlane ∩ closedBall x r) →
      (∀ y ∈ boundaryHalfPlane ∩ ball x r,
        fderivWithin ℝ u boundaryHalfPlane y I =
          J p (u y) (fderivWithin ℝ u boundaryHalfPlane y 1)) →
      (∀ y ∈ ball x r, y.im = 0 → u y ∈ L) →
      MapsTo u (boundaryHalfPlane ∩ ball x r) K →
      (∫ y in boundaryHalfPlane ∩ ball x r,
        ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) < δ →
      π * ρ ^ 2 * ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2 ≤
        16 * ∫ y in boundaryHalfPlane ∩ ball x r,
          ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 := by
  have hcd (p : OnePoint ℕ) (x : V) (hx : x ∈ K) : ContDiffAt ℝ 2 (J p) x :=
    (hJ p).contDiffAt (hW.mem_nhds (hKW hx))
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_onePoint hK hcd hconv
  let A := 4 * C * C + 2 * C ^ 2 + 8 * C ^ 2 * C ^ 2
  refine ⟨π / (16 * (A + 1)), by dsimp [A]; positivity, ?_⟩
  intro p u x z r ρ hx hz hρ hballs hu hdc hCR huL huK hE
  have hI : 0 ≤ ∫ y in boundaryHalfPlane ∩ ball x r,
      ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 := by positivity
  have hAdapted (y : ℂ) (hy : y ∈ ball x r) (hy0 : y.im = 0) :
      ∀ᶠ q in 𝓝[(L : Set V)] (u y), ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p q w⟫_ℝ = 0 := by
    have hyK := huK ⟨hy0.ge, hy⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hW.mem_nhds (hKW hyK))]
      with q hqL hqW
    exact hJL p q ⟨hqL, hqW⟩
  apply pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball
    hx hz hρ hballs hL hu hdc hCR huL hAdapted
    (fun y hy ↦ hcd p _ (huK hy))
    (fun y hy ↦ hJsq p _ (huK hy))
    (fun y hy ↦ by simpa using hC p _ (huK hy) 0 (by norm_num))
    (fun y hy ↦ by simpa [norm_iteratedFDeriv_one] using hC p _ (huK hy) 1 (by norm_num))
    (fun y hy ↦ hC p _ (huK hy) 2 le_rfl)
  rw [lt_div_iff₀ (by dsimp [A]; positivity)] at hE
  dsimp only [A] at hE
  simp only [boundaryHalfPlane] at hE hI ⊢
  nlinarith

end JainFirst.StripCompactness
