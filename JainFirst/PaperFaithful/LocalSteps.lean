module

public import JainFirst.J0VertexEdgePotentials
public import JainFirst.Floer.V2.TriangleSweep
import all JainFirst.J0TriangleMarkedIsolation
import all JainFirst.TrineFloerWeights
import all JainFirst.Floer.V2.TriangleSweep
import all JainFirst.Floer.V4.DiscPotentials

/-!
# Checked local steps of the paper-faithfulness audit

The first theorem cancels the boundary sum of the actual product-complex disc fibres.
It does not identify that sum with a differential of a Hamiltonian-chord complex.
That identification is part of the still-open geometric pearl comparison.

The second theorem applies the integrated product-potential computation directly to
the compatible-weight condition in `WeightedSphereIntersection`. The only additional
conditions are the stated boundary complex structures of the actual chord datum.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful

/-- The weighted boundary sweep through an actual triangle point is zero. The degrees
and sweep classes are the existing geometric counts, rather than freely chosen families. -/
theorem triangle_boundarySum_eq_zero
    {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ))
      (trineSphereBackground q))
    (hq : ∑ i, ((q i : k)⁻¹) = 0) (p : triangle)
    (a : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1) (ha : a ≠ 0) :
    ∑ i, ZMod.castHom (dvd_refl 2) k
      ((TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 a
        (V2.triangleSweepClass triangleProductStructure p i)) * trineDiscWeight β i = 0 :=
  trine_weightedFirstDifferentialCoefficient_eq_zero _ (trineDiscWeight_sum_eq_zero hq β)
    (triangleEvaluationCount triangleProductStructure p)
    (j0R5_triangleEvaluationDegreesEqual_product p) a ha
    (V2.triangleSweepClass triangleProductStructure p)
    (V2.triangleSweepClass_eq triangleProductStructure p)

/-- The precise graph-compatible inverse-weight condition discharges the local weight
premise of the integrated vertex-edge product-potential theorem. -/
theorem graph_vertexEdgePotentials_zero
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hJV : V4.BoundaryStructureAt D (some .vertex)
      (V4.potentialProductStructure (Dart E)))
    (hJE : V4.BoundaryStructureAt D (some .edge)
      (V4.potentialProductStructure (Dart E)))
    (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) :
    V4.VertexEdgePotentialsZero G q βV βE D φ := by
  apply V4.j0R5_vertexEdgePotentialsZero_product G φ q βV βE D hJV hJE
  intro v
  let := Fintype.ofFinite (G.Incident v)
  calc
    ∑ i : Fin 3, ((q (φ v i).val : K)⁻¹) =
        ∑ d : G.Incident v, ((q d.val : K)⁻¹) :=
      Fintype.sum_equiv (φ v) _ _ (fun _ ↦ rfl)
    _ = 0 := hq v

end JainFirst.PaperFaithful
