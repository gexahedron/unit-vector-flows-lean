module

public import JainFirst.StripBubble2Limits
public import JainFirst.J0TriangleSphereArea

/-!
# The product-sphere threshold for native strip rescalings

The actual sphere supplied by a native normalized C¹ rescaled limit has area
at least `4π` when its attaching-time structure is the product structure. This
uses J0R4's integral sphere-area comparison and the native energy bound, and
allows arbitrary Hamiltonians on the original strips.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {D : StripData trineProductForm} {L₀ L₁ : Set TrineProduct}
  {input output : HamiltonianChord D L₀ L₁}

/-- A normalized native interior limit frozen at the product structure requires
at least `4π` of the original energy budget. Existence and C¹ convergence of
the rescaled limit are the displayed analytic premises. -/
theorem four_pi_le_native_interior_bubble_budget
    (u : ℕ → Strip D input output) {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ}
    {z₀ : ℝ × ℝ} {v : ℝ × ℝ → TrineProduct}
    (hz₀ : z₀ ∈ openStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : Tendsto ε atTop (𝓝 0)) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hJ : D.complexStructure.freezeSmooth z₀.2 = triangleProductStructure)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) triangleModel 1 v)
    (hC1 : ∀ w a, Tendsto (fun n ↦
      (⟨stripMap (u n).map (c n + ε n • w),
        mfderiv 𝓘(ℝ, ℝ × ℝ) triangleModel
          (fun q ↦ stripMap (u n).map (c n + ε n • q)) w a⟩ :
            TangentBundle triangleModel TrineProduct))
      atTop (𝓝 ⟨v w, mfderiv 𝓘(ℝ, ℝ × ℝ) triangleModel v w a⟩))
    (hnorm : ∀ᶠ n in atTop, ε n ^ 2 * stripDensity D (u n).map (c n) = 1) :
    4 * Real.pi ≤ A := by
  have hex := StripCompactness.exists_sphere_of_native_rescaled_limit
    isSymplectic_trineProductForm hz₀ hc hε hA hv hC1 hnorm
  rw [hJ] at hex
  obtain ⟨s, hs, -, harea⟩ := hex
  exact (triangleProduct_four_pi_le_sphere_area s hs).trans harea

end JainFirst.Floer
