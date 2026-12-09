module

public import JainFirst.Floer.TwoInputSmoothDomainDependence
public import JainFirst.Floer.V4.QuadrilateralInteriorConsistency
public import JainFirst.Floer.V4.TriangleInteriorConsistency
import all JainFirst.Floer.QuadrilateralBlendedSmooth
import all JainFirst.Floer.V4.Coherence

/-! The unary, triangle and quadrilateral V4 clauses hold for one literal
geometry with the actual smooth interior interpolation. -/

open Filter Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

set_option backward.isDefEq.respectTransparency false

/-- The literal strip-germ clause and all stable component-limit clauses with
at most four marked points on the parent hold for the same geometry. -/
theorem smoothTwoInputFloerGeometry_lowAritySeidelConsistency
    (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2) :
    let D := smoothTwoInputFloerGeometry P J hJ degree
    StripEndGermEquivariance D ∧
      ∀ n m, 1 ≤ n → n ≤ 2 → 1 ≤ m →
        ∀ (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
          (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
          (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2)),
        ComponentLimit X Y ds d φ π → StableComponentConvergence D X Y ds d φ π := by
  dsimp only
  constructor
  · unfold smoothTwoInputFloerGeometry
    exact twoInputFloerGeometry_stripEndGermEquivariance P J hJ degree _
  · intro n m hn hn' hm X Y ds d φ π hφ
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · have hcard : m + 2 ≤ 3 := by simpa using Fintype.card_le_of_surjective π hφ.1
      have he : m = 1 := by omega
      subst m
      unfold smoothTwoInputFloerGeometry
      exact twoInputFloerGeometry_triangleInteriorConsistency P J hJ degree _ X Y ds d φ π hφ
    · have hD := smoothTwoInputFloerGeometry_quadrilateralSmoothDomainDependence P X J hJ degree
      unfold smoothTwoInputFloerGeometry at hD ⊢
      exact twoInputFloerGeometry_quadrilateralConsistency hm P J hJ degree _ X Y hD ds d φ π hφ

end JainFirst.Floer.V4
