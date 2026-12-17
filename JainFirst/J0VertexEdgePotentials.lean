module

public import JainFirst.J0TriangleMarkedIsolation
public import JainFirst.Floer.V4.Cards.PotentialArea

/-!
# Vertex-edge product potentials with triangle finiteness discharged

The unconditional class-fibre finiteness theorem supplies the last triangle
input to the existing vertex-product equivalence and potential calculation.
Only the original brane, boundary-structure and weight data remain.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual global vertex-product evaluation fibres are finite. -/
theorem j0R5_finite_vertexProductEvaluationFiber (p : G.vertexConstraint) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p) :=
  finite_vertexProductEvaluationFiber G φ j0R5_finite_triangleProduct_classEvaluationFiber p

/-- The product vertex-edge potentials vanish with no triangle finiteness premise. -/
theorem j0R5_vertexEdgePotentialsZero_product
    (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hJV : BoundaryStructureAt D (some .vertex) (potentialProductStructure (Dart E)))
    (hJE : BoundaryStructureAt D (some .edge) (potentialProductStructure (Dart E)))
    (hq : ∀ v, ∑ i : Fin 3, ((q (φ v i).val : K)⁻¹) = 0) :
    VertexEdgePotentialsZero G q βV βE D φ :=
  vertexEdgePotentialsZero_product G φ q βV βE D hJV hJE hq
    j0R5_finite_triangleProduct_classEvaluationFiber

end JainFirst.Floer.V4
