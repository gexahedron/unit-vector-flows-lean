module

public import JainFirst.Floer.V4.Cards.PotentialCounts
public import JainFirst.Floer.V4.Cards.PotentialGeometry
public import JainFirst.Floer.V4.DiscPotentials
public import JainFirst.Floer.V4.Cards.PotentialSupport
import all JainFirst.TrineLagrangian
import all JainFirst.Floer.DiscPotential

/-!
# Vertex potentials at the fixed product structure

The weighted product identity is class-refined: the inserted factor class must equal
the class of the actual global disc. The theorem below exposes the remaining product
moduli equivalence, and the finiteness input expected from J0R. Support and point
independence at the triangle product structure are already proved and are reused.
-/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JainFirst.Floer.V4

private theorem triangleProduct_admissible_invariance :
    TriangleEvaluationDegreeInvariance (fun J _ ↦ J = triangleProductStructure) := by
  intro i J J' p p' hJ hJ'
  subst J
  subst J'
  exact congrArg (fun n : ℕ ↦ (n : ZMod 2))
    (card_triangleProduct_evaluationFiber_eq (trineDiagonalBasis i) p p')

private theorem triangleProduct_admissible_rotationStable :
    TriangleAdmissibleRotationStable (fun J _ ↦ J = triangleProductStructure) := by
  intro J p hJ
  subst J
  exact pullback_triangleRotate_triangleProductStructure

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The boundary value of the three coordinates at a specified vertex. -/
def vertexEvaluationPoint (p : G.vertexConstraint) (v : V) : triangle := by
  refine ⟨(p.val (φ v 0).val, p.val (φ v 1).val, p.val (φ v 2).val), ?_⟩
  apply (trineMomentCoordinates_eq_zero_iff_mem_trine _).2
  convert (G.mem_vertexConstraint_iff_trine φ p.val).1 p.property v using 1
  funext i
  fin_cases i <;> rfl

/-- A class-preserving equivalence with the factor fibres gives the exact product formula
for every prescribed global lift and every compatible local lift. -/
theorem vertex_discPotential_productFormula
    {q : Dart E → Kˣ} (βV : Lift G.vertexBranePair (twistingClass q))
    (βv : ∀ v, BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ))
      (trineSphereBackground (fun i ↦ q (φ v i).val)))
    (p : G.vertexConstraint)
    [Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p)]
    [∀ v, Finite (MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v))]
    (split : (Σ v, MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v)) ≃
        MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (vertexMaslov G φ) p)
    (split_class : ∀ v u, (split ⟨v, u⟩).1.val =
      TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) (ModuleCat.of ℤ ℤ) 2
        u.1.val) :
    discPotential (potentialProductStructure (Dart E)) βV (vertexMaslov G φ) p =
      ∑ v, discPotential (L := triangle) triangleProductStructure (βv v)
        (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v) := by
  apply discPotential_eq_sum_of_productEquiv
    (potentialProductStructure (Dart E)) (vertexMaslov G φ) p split βV
    (fun v u ↦ (Additive.toMul ((βv v).evaluate u.1.val) : Kˣ).val)
  intro v u
  exact congrArg (fun a : Additive Kˣ ↦ (Additive.toMul a).val)
    ((congrArg βV.evaluate (split_class v u)).trans
      (G.evaluate_vertexBraneFactor φ v p q βV (βv v) u.1.val))

/-- The exact V4 source-potential card follows from the actual product equivalence and
J0R's finite triangle evaluation fibres. No almost-complex-structure cobordism is used. -/
theorem vertexEdgePotentialsZero_product_of_classEquiv
    (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hJV : BoundaryStructureAt D (some .vertex) (potentialProductStructure (Dart E)))
    (hJE : BoundaryStructureAt D (some .edge) (potentialProductStructure (Dart E)))
    (hq : ∀ v, ∑ i : Fin 3, ((q (φ v i).val : K)⁻¹) = 0)
    (j0R_finite_triangleProduct_evaluationFiber : ∀ (i : Fin 3) (p : triangle),
      Finite (DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) p))
    (split : ∀ p : G.vertexConstraint,
      (Σ v, MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
        (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v)) ≃
          MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (vertexMaslov G φ) p)
    (split_class : ∀ (p : G.vertexConstraint) v u, (split p ⟨v, u⟩).1.val =
      TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) (ModuleCat.of ℤ ℤ) 2
        u.1.val) :
    VertexEdgePotentialsZero G q βV βE D φ := by
  classical
  let (p : triangle) (i : Fin 3) := j0R_finite_triangleProduct_evaluationFiber i p
  let (p : triangle) := finite_triangleProduct_maslovTwoEvaluationFiber p
  let fV (p : G.vertexConstraint) :
      Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
        (vertexMaslov G φ) p) := Finite.of_equiv _ (split p)
  apply vertexEdgePotentialsZero_of_vertex G q βV βE D φ
    (potentialProductStructure (Dart E)) (potentialProductStructure (Dart E)) hJV hJE fV
  intro p
  have hex (v : V) : Nonempty (BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ))
      (trineSphereBackground (fun i ↦ q (φ v i).val))) := by
    obtain ⟨_, _, β, _⟩ := exists_trineBackgroundBrane (fun i ↦ q (φ v i).val) (hq v)
    exact ⟨β⟩
  let βv v := Classical.choice (hex v)
  exact vertex_discPotential_eq_zero_of_local_symmetry G βV φ
    (potentialProductStructure (Dart E)) p (fun _ ↦ triangleProductStructure)
    (vertexEvaluationPoint G φ p) (fun v i ↦ q (φ v i).val) βv hq
    (fun _ ↦ triangle_product_maslovTwo_support)
    (fun _ J _ ↦ J = triangleProductStructure)
    (fun _ ↦ triangleProduct_admissible_invariance)
    (fun _ ↦ triangleProduct_admissible_rotationStable) (fun _ ↦ rfl)
    (vertex_discPotential_productFormula G φ βV βv p (split p) (split_class p))

end JainFirst.Floer.V4
