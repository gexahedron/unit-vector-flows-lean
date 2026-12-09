module

public import JainFirst.Native.SliceTriangleCounts
public import JainFirst.PaperFaithful.Pearl.SourceStatements
import all JainFirst.Native.SliceTriangleCounts
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.Disc

/-!
# A source assertion whose native map domain is already defined

LI01 is Lazzarini, *Relative frames on J-holomorphic curves*, Theorem A,
printed pages 213--214 (the local PDF's pages 1--2). Its assertion is on actual
smooth holomorphic discs, rather than an arbitrary finite configuration table.
The decomposition, image equality and distinct-class intersection condition are
retained. Tameness and the proved Lagrangian embedding give the source's totally
real boundary hypothesis in the intended application.

This proposition is an open hypothesis, not an installed theorem. It is not a
complete `CitedAssertions`: the source models of the Smith and pearl comparison
maps still need definitions and native/source identifications. The latter are not
manufactured by universally asserting source theorems for arbitrary linear maps.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- LI01, OPEN applied source assertion: the actual trine discs admit Lazzarini's
finite simple-disc decomposition. The source's image and distinct-class intersection
claims are included. Taking the single component to be the original disc would still
require the unproved simplicity claim, so this is not a tautological decomposition. -/
def TrineLazzariniStatement : Prop :=
  ∀ J : SmoothAlmostComplexStructure triangleModel TrineProduct,
    trineProductForm.Tames J →
    ∀ u : HolomorphicDisc triangleModel triangle J, u.val.Nonconstant →
      ∃ (n : ℕ) (v : Fin n → HolomorphicDisc triangleModel triangle J) (m : Fin n → ℕ),
        (∀ i, (v i).val.Simple) ∧
        u.val.relClass = ∑ i, m i • (v i).val.relClass ∧
        (⋃ i, (v i).val '' closedDisc) = u.val '' closedDisc ∧
        ∀ i j, i < j → (v i).val.relClass ≠ (v j).val.relClass →
          DiscreteTopology {p : ℂ × ℂ // p.1 ∈ openDisc ∧ p.2 ∈ openDisc ∧
            (v i).val p.1 = (v j).val p.2}

/-- DS08/LI01: the source assertion's native disc domain is inhabited independently
of every analytic construction, source assertion, CO map and PSS acceptance. The
actual fixed-product trine fibre supplies a nonconstant Maslov-two disc. -/
theorem exists_trineLazzarini_input :
    ∃ (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
      (u : HolomorphicDisc triangleModel triangle J),
      trineProductForm.Tames J ∧ u.val.Nonconstant ∧
        trineRelativeMaslov u.val.relClass = 2 := by
  obtain ⟨a⟩ := Native.Slice.Block.nonempty_triangleClassFiber 0 j0R5_explicitBoundaryPoint
  obtain ⟨u, _⟩ := Quotient.exists_rep a.val
  have hμ : trineRelativeMaslov u.map.val.relClass = 2 := by
    rw [u.class_eq, trineRelativeMaslov_diagonalBasis]
  refine ⟨triangleProductStructure, u.map, triangleProductStructure_tames, ?_, hμ⟩
  by_contra h
  have hz := V4.disc_relClass_eq_zero_of_not_nonconstant u.map.val h
  rw [hz, map_zero] at hμ
  norm_num at hμ

end JainFirst.PaperFaithful
