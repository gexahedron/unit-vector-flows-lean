module

public import JainFirst.Floer.V4.Cards.PotentialVertexModuli
public import JainFirst.J0MonotoneDiscPositivity
public import JainFirst.J0TriangleTameness
import all JainFirst.TrineLagrangian
import all JainFirst.Floer.DiscPotential

/-!
# Vertex potentials from the actual relative-area comparison

The integral-to-relative-period comparison is explicit. Tameness and the proved area
gap then force zero-index triangle discs to be constant. The actual marked product
fibre and its insertion-class equation discharge both geometric splitting premises
of POT. Triangle class-fibre finiteness remains the independent J0R input.
-/

public noncomputable section

open CategoryTheory Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The actual area comparison, together with tameness, identifies zero index with
constancy. The comparison is an explicit hypothesis, not a consequence of the
already proved formula for the homological area pairing. -/
theorem triangleProduct_maslov_zero_iff_constant_of_integral_comparison
    (harea : ∀ u : HolomorphicDisc triangleModel triangle triangleProductStructure,
      u.val.area trineProductForm = trineRelativeArea u.val.relClass)
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) :
    trineRelativeMaslov u.val.relClass = 0 ↔ ¬ u.val.Nonconstant := by
  constructor
  · intro hμ hnc
    obtain ⟨ε, hε, hgap⟩ := exists_pos_disc_area_gap
      triangleProductStructure_tames isLagrangianEmbedding_trineLevel
    have hb : MapsTo u.val discBoundary
        (range (Subtype.val : TrineLevel → TrineProduct)) := by
      intro z hz
      exact ⟨⟨u.val z, u.val.boundary hz⟩, rfl⟩
    have hn : ¬ ∃ x, EqOn u.val (fun _ ↦ x) closedDisc := by
      rintro ⟨x, hx⟩
      obtain ⟨z, w, hzw⟩ := hnc
      exact hzw ((hx z.property).trans (hx w.property).symm)
    have hg := hgap (u.val.smooth.of_le (by simp)) u.property hb hn
    have ha : u.val.area trineProductForm = 0 := by
      rw [harea u, trineRelativeArea_eq_pi_mul_maslov, hμ]
      simp
    change ε ≤ u.val.area trineProductForm at hg
    linarith
  · intro h
    rw [disc_relClass_eq_zero_of_not_nonconstant _ h, map_zero]

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual product evaluation equivalence from the actual disc-area comparison. -/
def vertexProductEvaluationEquiv_of_integral_comparison
    (harea : ∀ u : HolomorphicDisc triangleModel triangle triangleProductStructure,
      u.val.area trineProductForm = trineRelativeArea u.val.relClass)
    (p : G.vertexConstraint) :
    (Σ v, MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v)) ≃
        MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (vertexMaslov G φ) p :=
  vertexProductEvaluationEquiv_of_zero_constancy G φ
    (fun u ↦ (triangleProduct_maslov_zero_iff_constant_of_integral_comparison harea u).1) p

/-- The actual product equivalence inserts the given factor class, with no class ambiguity. -/
theorem vertexProductEvaluationEquiv_of_integral_comparison_class
    (harea : ∀ u : HolomorphicDisc triangleModel triangle triangleProductStructure,
      u.val.area trineProductForm = trineRelativeArea u.val.relClass)
    (p : G.vertexConstraint) (v : V)
    (u : MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v)) :
    (vertexProductEvaluationEquiv_of_integral_comparison G φ harea p ⟨v, u⟩).1.val =
      TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) (ModuleCat.of ℤ ℤ) 2
        u.1.val :=
  vertexProductEvaluationEquiv_of_zero_constancy_class G φ _ p v u

/-- J0R's finite class fibres and the actual product equivalence give finite global fibres. -/
theorem finite_vertexProductEvaluationFiber_of_integral_comparison
    (harea : ∀ u : HolomorphicDisc triangleModel triangle triangleProductStructure,
      u.val.area trineProductForm = trineRelativeArea u.val.relClass)
    (j0R_finite_triangleProduct_evaluationFiber : ∀ (i : Fin 3) (p : triangle),
      Finite (DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) p)) (p : G.vertexConstraint) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p) := by
  let (p : triangle) (i : Fin 3) := j0R_finite_triangleProduct_evaluationFiber i p
  let (p : triangle) := finite_triangleProduct_maslovTwoEvaluationFiber p
  exact Finite.of_equiv _ (vertexProductEvaluationEquiv_of_integral_comparison G φ harea p)

/-- The source-potential card with both splitting premises discharged. The integral-to-period
comparison and the independent J0R finiteness result remain explicit hypotheses. -/
theorem vertexEdgePotentialsZero_product_of_integral_comparison
    (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hJV : BoundaryStructureAt D (some .vertex) (potentialProductStructure (Dart E)))
    (hJE : BoundaryStructureAt D (some .edge) (potentialProductStructure (Dart E)))
    (hq : ∀ v, ∑ i : Fin 3, ((q (φ v i).val : K)⁻¹) = 0)
    (harea : ∀ u : HolomorphicDisc triangleModel triangle triangleProductStructure,
      u.val.area trineProductForm = trineRelativeArea u.val.relClass)
    (j0R_finite_triangleProduct_evaluationFiber : ∀ (i : Fin 3) (p : triangle),
      Finite (DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) p)) :
    VertexEdgePotentialsZero G q βV βE D φ :=
  vertexEdgePotentialsZero_product_of_classEquiv G φ q βV βE D hJV hJE hq
    j0R_finite_triangleProduct_evaluationFiber
    (vertexProductEvaluationEquiv_of_integral_comparison G φ harea)
    (vertexProductEvaluationEquiv_of_integral_comparison_class G φ harea)

end JainFirst.Floer.V4
