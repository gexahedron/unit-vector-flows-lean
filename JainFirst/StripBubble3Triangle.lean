module

public import JainFirst.StripBubble3Sphere
public import JainFirst.J0TriangleSphereArea

/-!
# The native product-sphere threshold without a supplied C¹ limit

Actual interior derivative blow-up constructs a sphere. At a product attaching
time the checked product-sphere area bound forces a native energy budget of `4π`.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {D : StripData trineProductForm} {L₀ L₁ : Set TrineProduct}
  {input output : HamiltonianChord D L₀ L₁}

/-- Product-time interior derivative blow-up costs at least `4π` in the hybrid
zero-Hamiltonian model. No rescaled limiting map or convergence is assumed. -/
theorem four_pi_le_native_budget_of_interior_derivative_blowup
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : TrineProduct → W} (he : IsEmbedding e)
    (he' : IsImmersion triangleModel 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ StripCompactness.complexStrip)
    (hz₀ : z₀.im ∈ Ioo (0 : ℝ) 1) (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦ ‖fderivWithin ℝ (e ∘ (u n).complexMap)
      StripCompactness.complexStrip (z n)‖) atTop atTop)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hJ : D.complexStructure.freezeSmooth z₀.im = triangleProductStructure) :
    4 * Real.pi ≤ A := by
  have hex := StripCompactness.exists_sphere_of_native_interior_derivative_blowup
    isSymplectic_trineProductForm he he' u hH hz hz₀ hlim hblow hA
  rw [hJ] at hex
  obtain ⟨s, hs, harea⟩ := hex
  exact (triangleProduct_four_pi_le_sphere_area s hs).trans harea

end JainFirst.Floer
