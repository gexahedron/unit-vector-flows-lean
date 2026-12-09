module

public import JainFirst.Native.BlockF2Branes
public import JainFirst.LagrangianBoundaryChart

/-!
# Finite adapted boundary charts for both actual block labels

The compact native presentations supplied by SLF2 give finite covers by genuine
adapted charts. At every prescribed finite derivative order the actual pushed
forward product structure has one common bound on the retained chart balls.
These are the geometric chart inputs for the boundary estimates, not a claim
of stable extraction or a global mean-value estimate in an ambient embedding.
-/

public noncomputable section

open Function Metric Module Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open JainFirst.TiltedTorus
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Native.Slice.Block

/-- A finite adapted cover of the literal tilted-torus boundary, with uniform spatial jets. -/
theorem lower_finite_boundary_charts (t : ℝ) (k : ℕ) :
    let n := finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1))
    ∃ (s : Finset (Fin 3 → Circle))
      (ψ : (Fin 3 → Circle) → PartialDiffeomorph (sphereProductModel (Fin 3))
        𝓘(ℝ, BoundaryCoordinates n) (Fin 3 → UnitSphere) (BoundaryCoordinates n) ∞)
      (r : (Fin 3 → Circle) → ℝ) (C : ℝ), 0 ≤ C ∧
      vertexTorus t ⊆ ⋃ p ∈ s, ((ψ p).source ∩ (ψ p) ⁻¹' ball 0 (r p)) ∧
      ∀ p ∈ s, lowerParam t p ∈ (ψ p).source ∧ ψ p (lowerParam t p) = 0 ∧ 0 < r p ∧
        closedBall 0 (r p) ⊆ (ψ p).target ∧
        (ψ p).toOpenPartialHomeomorph.IsImage (vertexTorus t) (boundaryPlane n) ∧
        (∀ z ∈ (ψ p).target ∩ (boundaryPlane n : Set _),
          (potentialProductStructure (Fin 3)).chartPushforward
            (ψ p).toOpenPartialHomeomorph z = boundaryStandardComplex n) ∧
        ∀ j ≤ k, ∀ z ∈ closedBall 0 (r p),
          ‖iteratedFDeriv ℝ j ((potentialProductStructure (Fin 3)).chartPushforward
            (ψ p).toOpenPartialHomeomorph) z‖ ≤ C := by
  simpa only [range_lowerParam] using exists_finite_lagrangianBoundaryCharts
    blockNondegenerate (productStructure_compatible (Fin 3)).tames (lowerParam_lagrangian t) k

/-- A finite adapted cover of the literal indexed-trine boundary, with uniform spatial jets. -/
theorem upper_finite_boundary_charts (k : ℕ) :
    let n := finrank ℝ (Fin 3 → ℝ)
    ∃ (s : Finset TrineLevel)
      (ψ : TrineLevel → PartialDiffeomorph (sphereProductModel (Fin 3))
        𝓘(ℝ, BoundaryCoordinates n) (Fin 3 → UnitSphere) (BoundaryCoordinates n) ∞)
      (r : TrineLevel → ℝ) (C : ℝ), 0 ≤ C ∧
      trine ⊆ ⋃ p ∈ s, ((ψ p).source ∩ (ψ p) ⁻¹' ball 0 (r p)) ∧
      ∀ p ∈ s, upperParam p ∈ (ψ p).source ∧ ψ p (upperParam p) = 0 ∧ 0 < r p ∧
        closedBall 0 (r p) ⊆ (ψ p).target ∧
        (ψ p).toOpenPartialHomeomorph.IsImage trine (boundaryPlane n) ∧
        (∀ z ∈ (ψ p).target ∩ (boundaryPlane n : Set _),
          (potentialProductStructure (Fin 3)).chartPushforward
            (ψ p).toOpenPartialHomeomorph z = boundaryStandardComplex n) ∧
        ∀ j ≤ k, ∀ z ∈ closedBall 0 (r p),
          ‖iteratedFDeriv ℝ j ((potentialProductStructure (Fin 3)).chartPushforward
            (ψ p).toOpenPartialHomeomorph) z‖ ≤ C := by
  simpa only [range_upperParam] using exists_finite_lagrangianBoundaryCharts
    blockNondegenerate (productStructure_compatible (Fin 3)).tames upperParam_lagrangian k

end JainFirst.Native.Slice.Block
