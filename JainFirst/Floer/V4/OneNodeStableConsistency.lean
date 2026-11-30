module

public import JainFirst.Floer.V4.OneNodeHamiltonianConsistency
public import JainFirst.NativeInterface.V2.OneNodeClusterLabels
import all JainFirst.Floer.V4.Coherence

/-!
# Stable component consistency along the first-input sewing family

An arbitrary stable component limit determines its own arity, cluster map,
and labels. The selected data descend from the same prepared triangles to
the actual limiting marked disc.
-/

public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The selected first-input family satisfies every stable V4 clause for any
actual stable component limit along its positive parameters tending to the
node. The component classification determines the limiting label tuple and
the cluster map. -/
theorem oneNodeStableConsistency_of_selected_data {m : ℕ} (hm : 1 ≤ m)
    (D : FloerGeometry (form := form) L) (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (seq : ℕ → SewingParameters 1 0) (hu : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0)))
    (hParent : ∀ᶠ k in atTop,
      D.polygonData 3 (oneNodeParentLabels X Y) (oneNodeParentDomain (seq k)) =
        oneNodeParentPolygonData P (oneNodeParentLabels X Y) J hJ (seq k) (hu k))
    (hComponents : ∀ (i : Fin 2) (e : PolygonDomain 2),
      D.polygonData 2 (![X, Y] i) e = oneNodePreparedTriangleData P (![X, Y] i) J hJ e)
    (Z : Fin (m + 2) → O) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin (m + 2))
    (hφ : ComponentLimit (oneNodeParentLabels X Y) Z
      (fun k ↦ oneNodeParentDomain (seq k)) d φ π) :
    InheritedEndConsistency D (oneNodeParentLabels X Y) Z
      (fun k ↦ oneNodeParentDomain (seq k)) d φ π ∧
    ∀ (x₀ : M) (K : Set (ℂ × E)), IsCompact K →
      K ⊆ d.surface ×ˢ (extChartAt I x₀).target → ∀ r : ℕ,
      (∀ v ∈ ({1, Complex.I} : Set ℂ),
        TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
          (fun p : ℂ × E ↦ componentHamiltonian D (oneNodeParentLabels X Y)
            (oneNodeParentDomain (seq k)) (φ k) v p.1 ((extChartAt I x₀).symm p.2))
          (d.surface ×ˢ (extChartAt I x₀).target))
          (iteratedFDerivWithin ℝ r
            (fun p : ℂ × E ↦ componentHamiltonian D Z d DiscAutomorphism.refl v p.1
              ((extChartAt I x₀).symm p.2))
            (d.surface ×ˢ (extChartAt I x₀).target)) atTop K) ∧
      TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
        (componentStructure D (oneNodeParentLabels X Y) (oneNodeParentDomain (seq k)) (φ k) x₀)
        (d.surface ×ˢ (extChartAt I x₀).target))
        (iteratedFDerivWithin ℝ r
          (componentStructure D Z d DiscAutomorphism.refl x₀)
          (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  have hArity := oneNodeComponentLimit_arity_eq_triangle hm X Y Z seq hu hzero d φ π hφ
  subst m
  obtain ⟨i, rfl, rfl⟩ := oneNodeTriangleComponentLimit_recovers
    X Y Z hleft hright seq hu hzero d φ π hφ
  exact oneNodeStableConsistency_of_selected_component_data
    D P X Y hleft hright J hJ i seq hu hzero hParent d (hComponents i d) φ hφ

end JainFirst.Floer.V4
