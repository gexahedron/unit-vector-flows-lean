module

public import JainFirst.Floer.V5.Coefficients
public import JainFirst.J0VertexEdgePotentials
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V4.Cards.PotentialVertex
import all JainFirst.Floer.V4.Cards.PotentialArea
import all JainFirst.J0TriangleEvaluation

/-!
# The checked global vertex potential in the hybrid interface

J0R's latest product theorem supplies the actual global evaluation equivalence and all
triangle finiteness inputs. The vertex and edge supports are unchanged by tilting the torus.
Consequently only the placed critical-torus potential remains in the hybrid source card.
No comparison with a chord or PSS model is used.
-/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual global vertex potential vanishes for the prescribed lift and vertex weights.
The explicitly supplied finite witnesses can be the shared witnesses in the hybrid root. -/
theorem vertex_discPotential_eq_zero_product
    (q : Dart E → Kˣ) (βV : Lift G.vertexBranePair (twistingClass q))
    (hq : ∀ v, ∑ i : Fin 3, ((q (φ v i).val : K)⁻¹) = 0)
    (fV : ∀ p : G.vertexConstraint, Finite (MaslovTwoEvaluationFiber
      (V4.potentialProductStructure (Dart E)) (V4.vertexMaslov G φ) p)) :
    letI := fV
    ∀ p, discPotential (V4.potentialProductStructure (Dart E)) βV
      (V4.vertexMaslov G φ) p = 0 := by
  classical
  let (p : triangle) (i : Fin 3) := j0R5_finite_triangleProduct_classEvaluationFiber i p
  let (p : triangle) := finite_triangleProduct_maslovTwoEvaluationFiber p
  intro p
  let := fV p
  have hex (v : V) : Nonempty (BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ))
      (trineSphereBackground (fun i ↦ q (φ v i).val))) := by
    obtain ⟨_, _, β, _⟩ := exists_trineBackgroundBrane (fun i ↦ q (φ v i).val) (hq v)
    exact ⟨β⟩
  let βv v := Classical.choice (hex v)
  rw [V4.vertex_discPotential_productFormula G φ βV βv p
    (V4.vertexProductEvaluationEquiv G φ p) (V4.vertexProductEvaluationEquiv_class G φ p)]
  apply Finset.sum_eq_zero
  intro v _
  exact triangle_discPotential_product_eq_zero _ (βv v) (hq v)

/-- With the vertex weight equations, the placed critical-torus zero potential is the
only remaining hypothesis of the actual hybrid source-potential card. -/
theorem sourcePotentialsZero_of_torus (g : TorusPlacement E)
    (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (βT : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (placedLabels G g .torus)) (twistingClass q))
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (fV : ∀ p : G.vertexConstraint, Finite (MaslovTwoEvaluationFiber
      (V4.potentialProductStructure (Dart E)) (V4.vertexMaslov G φ) p))
    (fT : ∀ p : placedLabels G g .torus, Finite (MaslovTwoEvaluationFiber
      (V4.potentialProductStructure (Dart E)) (torusMaslov G g e he) p))
    (hq : ∀ v, ∑ i : Fin 3, ((q (φ v i).val : K)⁻¹) = 0)
    (hT : letI := fT
      ∀ p, discPotential (V4.potentialProductStructure (Dart E)) βT
        (torusMaslov G g e he) p = 0) :
    SourcePotentialsZero G g q βV βE βT φ e he fV fT :=
  sourcePotentialsZero_of_vertex_torus G g q βV βE βT φ e he fV fT
    (vertex_discPotential_eq_zero_product G φ q βV hq fV) hT

end JainFirst.Floer.V5
