module

public import JainFirst.StripBubble4Rescaling
public import JainFirst.J0TriangleDiscCompactness
import all JainFirst.TrineLagrangian

/-!
# The native triangle boundary threshold

The finite-distance boundary branch constructs a genuine product-holomorphic
triangle disc. Its checked minimal area therefore costs at least `2π` from the
native strip energy budget, without a supplied limiting curve.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {D : StripData trineProductForm} {L₀ L₁ : Set TrineProduct}
  {input output : HamiltonianChord D L₀ L₁}

/-- A finite-distance native bubble on a triangle boundary costs at least `2π`.
The only geometric structure equality is the actual boundary-slice equality. -/
theorem two_pi_le_native_budget_of_finite_boundary_distance
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : TrineProduct → W} (he : IsEmbedding e)
    (he' : IsImmersion triangleModel 𝓘(ℝ, W) ∞ e)
    (upper : Bool) (hlabel : (if upper then L₁ else L₀) = triangle)
    (hJ : D.complexStructure.freezeSmooth (if upper then 1 else 0) =
      triangleProductStructure)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hc : ∀ n, c n ∈ StripCompactness.complexStrip)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop) {b : ℝ} (hb : 0 ≤ b)
    (hgap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
      atTop (𝓝 b))
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) StripCompactness.complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ StripCompactness.complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) StripCompactness.complexStrip y‖ ≤ 2)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) : 2 * Real.pi ≤ A := by
  let : ChartedSpace (Fin 3 → ℝ) TrineLevel := trineLevelChartedSpace
  let : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ TrineLevel := trineLevelIsManifold
  let : CompactSpace TrineLevel := trineLevelCompactSpace
  have hrange : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext x
    simp [triangle]
  have hex := StripCompactness.exists_disc_of_native_finite_boundary_distance
    isSymplectic_trineProductForm he he' isLagrangianEmbedding_trineLevel upper
    (hlabel.trans hrange.symm) hJ u hH hc hε hε₀ hR hb hgap hscale hA
  rw [hrange] at hex
  obtain ⟨d, hd, ha, -⟩ := hex
  exact (triangleProduct_two_pi_le_disc_area d hd).trans ha

end JainFirst.Floer
