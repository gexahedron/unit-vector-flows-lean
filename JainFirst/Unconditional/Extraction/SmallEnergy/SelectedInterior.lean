module

public import JainFirst.Unconditional.Extraction.SmallEnergy.ChartFreeDensity
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Small energy, clause SE-I on the literal selected target

The interior small-energy estimate `exists_uniform_smallEnergy_interior` (McDuff–Salamon
Lemma 4.3.1 (i), §8.1, Remark 4.3.2) for the target of the selected geometry: the product of unit
spheres `D → UnitSphere` (`D = Dart E` for the selected graph), its equal-area product form
`sphereProductForm D`, and the ambient inclusion `sphereProductInclusion D` into `D → ℝ³`
(`selected_smallEnergy_interior`). Data are arbitrary domain-dependent structures tamed by the
product form and Hamiltonian perturbations converging in `C²` in every chart.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

open JainFirst.Floer JainFirst.Floer.V4

/-- The ambient inclusion of the sphere product is a topological embedding. -/
theorem sphereProductInclusion_isEmbedding (D : Type) [Fintype D] :
    Topology.IsEmbedding (sphereProductInclusion D) := by
  refine ((sphereProductInclusion_contMDiff D).continuous.isClosedEmbedding ?_).isEmbedding
  intro p q h
  funext i
  have h' := congrFun h i
  unfold sphereProductInclusion at h'
  exact Subtype.ext h'

/-- **Clause SE-I on the selected target.** Chart-free interior small-energy estimate for the
derivative through the ambient inclusion and for the Floer energy density, uniformly along data
converging in `C²` in every chart. -/
theorem selected_smallEnergy_interior (D : Type) [Fintype D]
    {J : OnePoint ℕ → ℝ × ℝ → (x : D → UnitSphere) →
      AlmostComplexStructure (TangentSpace (sphereProductModel D) x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → (D → UnitSphere) → ℝ} {U W : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hW : IsCompact W) (hWU : W ⊆ U)
    (hdata : ChartDataConverge (sphereProductForm D) J Ks Kt U W)
    (hJt : ∀ p, ∀ z ∈ W, ∀ x,
      ((sphereProductForm_isSymplectic D).isNondegenerate.symplecticFormAt x).Tames (J p z x)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → D → UnitSphere⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄,
      0 < r → ball z₀ r ⊆ W → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel D) 3 u (ball z₀ r) →
      (∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        ((sphereProductForm D).perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      IntegrableOn ((sphereProductForm D).floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r) →
      r ^ 2 + ∫ y in ball z₀ r, (sphereProductForm D).floerEnergyDensity (Ks p) (Kt p) u y < δ →
      r ^ 2 * ‖fderiv ℝ (sphereProductInclusion D ∘ u) z₀‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z₀ r,
            (sphereProductForm D).floerEnergyDensity (Ks p) (Kt p) u y) ∧
        r ^ 2 * (sphereProductForm D).floerEnergyDensity (Ks p) (Kt p) u z₀ ≤
          C * (r ^ 2 + ∫ y in ball z₀ r,
            (sphereProductForm D).floerEnergyDensity (Ks p) (Kt p) u y) :=
  exists_uniform_smallEnergy_interior (sphereProductForm_isSymplectic D).isNondegenerate
    ((sphereProductInclusion_contMDiff D).of_le (by simp)) (sphereProductInclusion_isEmbedding D)
    hU hW hWU hdata hJt

end JainFirst.Unconditional.Extraction.SmallEnergy
