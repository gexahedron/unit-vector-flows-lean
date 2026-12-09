module

public import JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V4.Coherence

/-!
With a common constant target structure, the structure part of the stable
component limit is exact in every target chart and at every derivative order.
-/

public noncomputable section

open Complex Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Common constant target structures satisfy the target-structure clause in stable
component consistency for any actual component rescalings. -/
theorem componentStructure_consistency_of_constant (D : FloerGeometry (form := form) L)
    (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (l : ℕ) (Z : Fin (l + 2) → O) (q : PolygonDomain (l + 1)) (w : ℂ),
      (D.polygonData (l + 1) Z q).complexStructure w = J)
    {n m : ℕ} (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (x₀ : M) (K : Set (ℂ × E)) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
      (componentStructure D X (ds k) (φ k) x₀)
      (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r
        (componentStructure D Y d DiscAutomorphism.refl x₀)
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  have heq (k : ℕ) : componentStructure D X (ds k) (φ k) x₀ =
      componentStructure D Y d DiscAutomorphism.refl x₀ := by
    funext p
    simp only [componentStructure, hJ]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine Eventually.of_forall fun k p _ ↦ ?_
  rw [heq k, dist_self]
  exact hε

end JainFirst.Floer.V4
