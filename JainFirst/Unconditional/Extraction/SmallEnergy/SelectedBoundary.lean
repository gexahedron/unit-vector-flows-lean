module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartFree
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedInterior

/-!
# Small energy, boundary derivative clause on the literal selected target

The chart-free boundary estimate `exists_uniform_sq_mul_norm_fderivWithin_comp_le_boundary`
(McDuff–Salamon Lemma 4.3.1 (ii), §8.1, Remark 4.3.2; Frauenfelder–Zehmisch §2.2) for the target
of the selected geometry: the product of unit spheres `D → UnitSphere` with its product form
`sphereProductForm D` and the ambient inclusion `sphereProductInclusion D`, for any compact
smooth Lagrangian embedding `i` (for the literal labels: the graph branes
`JainFirst.NativeInterface.V2.graphBranes`, whose Lagrangian property is the separate obligation
`JainFirst.NativeInterface.V2.GraphLagrangianObligation`) and any tame boundary structure `J₀`
(for the literal data: `V4.potentialProductStructure`).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped Manifold OnePoint Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

open JainFirst.Floer JainFirst.Floer.V4

/-- **Boundary derivative clause on the selected target.** -/
theorem selected_smallEnergy_boundary_derivative (D : Type) [Fintype D]
    {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' (⊤ : ℕ∞) N] [CompactSpace N]
    {i : N → D → UnitSphere}
    (hL : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I' i)
    {J₀ : SmoothAlmostComplexStructure (sphereProductModel D) (D → UnitSphere)}
    (hJ₀ : (sphereProductForm D).Tames J₀)
    {J : OnePoint ℕ → ℝ × ℝ → (x : D → UnitSphere) →
      AlmostComplexStructure (TangentSpace (sphereProductModel D) x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → (D → UnitSphere) → ℝ} {U W : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hW : IsCompact W) (hWU : W ⊆ U) (hWH : W ⊆ upperHalf)
    (hdata : HalfChartDataConverge (sphereProductForm D) J Ks Kt U)
    (hJt : ∀ p, ∀ z ∈ W, ∀ x,
      ((sphereProductForm_isSymplectic D).isNondegenerate.symplecticFormAt x).Tames (J p z x))
    (hJb : ∀ p, ∀ z ∈ U, z.2 = 0 → ∀ x, J p z x = J₀.almostComplexStructureAt x)
    (hKb : ∀ p, ∀ z ∈ U, z.2 = 0 → ∀ x, Ks p z x = 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ ⦃u : ℝ × ℝ → D → UnitSphere⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 < r → z₀ ∈ upperHalf →
      ball z₀ r ∩ upperHalf ⊆ W →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel D) 3 u (ball z₀ r ∩ upperHalf) →
      (∀ y ∈ ball z₀ r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J p y (u y)) ((sphereProductForm D).perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ y ∈ ball z₀ r, y.2 = 0 → u y ∈ range i) →
      IntegrableOn ((sphereProductForm D).floerEnergyDensity (Ks p) (Kt p) u)
        (ball z₀ r ∩ upperHalf) →
      r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf,
        (sphereProductForm D).floerEnergyDensity (Ks p) (Kt p) u y < δ →
      r ^ 2 * ‖fderivWithin ℝ (sphereProductInclusion D ∘ u) upperHalf z₀‖ ^ 2 ≤
        C * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf,
          (sphereProductForm D).floerEnergyDensity (Ks p) (Kt p) u y) :=
  exists_uniform_sq_mul_norm_fderivWithin_comp_le_boundary
    (sphereProductForm_isSymplectic D).isNondegenerate
    ((sphereProductInclusion_contMDiff D).of_le (by simp)) (sphereProductInclusion_isEmbedding D)
    hJ₀ hL hU hW hWU hWH hdata hJt hJb hKb

end JainFirst.Unconditional.Extraction.SmallEnergy
