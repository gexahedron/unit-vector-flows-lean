module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartFreeDensity
public import JainFirst.Unconditional.Extraction.SmallEnergy.HalfChartReflect
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedBoundary

/-!
# Small energy, boundary: clause SE-B for one-sided data

Clause SE-B of the node `small-energy` (McDuff–Salamon, *J-holomorphic curves*, 2nd ed.,
Lemma 4.3.1 (ii), §8.1, Remark 4.3.2; Frauenfelder–Zehmisch, arXiv 1403.6139v2, §2.2) for data
given only up to the edge: in every chart the structures and Hamiltonian vector fields are
`C²`/`C³` within `(U ∩ H) × target` and converge there up to the edge
(`HalfChartDataConvergeWithin`). The reflection extension (`halfChartDataConverge_reflectDomain`)
supplies the chart representatives on the open window `reflectDomain U`, whose part in `H` is
`U ∩ H`, so `exists_uniform_smallEnergy_boundary` applies.

* `exists_uniform_smallEnergy_boundary_oneSided`: both clauses (derivative and density within `H`)
  for one-sided data on any compact target.
* `selected_smallEnergy_boundary`: the same on the literal selected target `D → UnitSphere`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped Manifold OnePoint Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section General

variable {E H M F H' N Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' (⊤ : ℕ∞) N] [CompactSpace N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ω : SmoothTwoForm I M}

/-- **Clause SE-B for one-sided data**: the chart-free boundary small-energy estimate for the
derivative and the density within `H`, for data that are `C²`/`C³` only up to the edge and
converge up to the edge in every chart. -/
theorem exists_uniform_smallEnergy_boundary_oneSided (hω : ω.IsNondegenerate) {ι : M → Y}
    (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι) (hιe : Topology.IsEmbedding ι)
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    {i : N → M} (hL : hω.IsLagrangianEmbedding I' i)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hD : IsCompact D) (hDU : D ⊆ U) (hDH : D ⊆ upperHalf)
    (hdata : HalfChartDataConvergeWithin ω J Ks Kt U)
    (hJt : ∀ p, ∀ z ∈ D, ∀ x : M, (hω.symplecticFormAt x).Tames (J p z x))
    (hJb : ∀ p, ∀ z ∈ U, z.2 = 0 → ∀ x, J p z x = J₀.almostComplexStructureAt x)
    (hKb : ∀ p, ∀ z ∈ U, z.2 = 0 → ∀ x, Ks p z x = 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 < r → z₀ ∈ upperHalf →
      ball z₀ r ∩ upperHalf ⊆ D →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ r ∩ upperHalf) →
      (∀ y ∈ ball z₀ r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J p y (u y)) (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ y ∈ ball z₀ r, y.2 = 0 → u y ∈ range i) →
      IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r ∩ upperHalf) →
      r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf z₀‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y) ∧
        r ^ 2 * floerEnergyDensityWithin ω (Ks p) (Kt p) u upperHalf z₀ ≤
          C * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  have hedge : ∀ z ∈ reflectDomain U, z.2 = 0 → z ∈ U := fun z hz hz0 ↦
    (mem_reflectDomain_iff_of_nonneg hz0.ge).1 hz
  exact exists_uniform_smallEnergy_boundary hω hι hιe hJ₀ hL (isOpen_reflectDomain hU) hD
    (fun z hz ↦ inter_upperHalf_subset_reflectDomain U ⟨hDU hz, hDH hz⟩) hDH
    (halfChartDataConverge_reflectDomain hU hdata) hJt
    (fun p z hz hz0 ↦ hJb p z (hedge z hz hz0) hz0) (fun p z hz hz0 ↦ hKb p z (hedge z hz hz0) hz0)

end General

open JainFirst.Floer JainFirst.Floer.V4

/-- **Clause SE-B on the selected target, for one-sided data**: the boundary small-energy
estimate (derivative and density within `H`) on the literal target `D → UnitSphere` with
`sphereProductForm D` and `sphereProductInclusion D`, for any compact Lagrangian embedding (for
the literal labels: the graph branes, given `GraphLagrangianObligation`) and any tame boundary
structure `J₀` (for the literal data: `V4.potentialProductStructure`). -/
theorem selected_smallEnergy_boundary (D : Type) [Fintype D]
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
    (hdata : HalfChartDataConvergeWithin (sphereProductForm D) J Ks Kt U)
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
            (sphereProductForm D).floerEnergyDensity (Ks p) (Kt p) u y) ∧
        r ^ 2 * floerEnergyDensityWithin (sphereProductForm D) (Ks p) (Kt p) u upperHalf z₀ ≤
          C * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf,
            (sphereProductForm D).floerEnergyDensity (Ks p) (Kt p) u y) :=
  exists_uniform_smallEnergy_boundary_oneSided
    (sphereProductForm_isSymplectic D).isNondegenerate
    ((sphereProductInclusion_contMDiff D).of_le (by simp)) (sphereProductInclusion_isEmbedding D)
    hJ₀ hL hU hW hWU hWH hdata hJt hJb hKb

end JainFirst.Unconditional.Extraction.SmallEnergy
