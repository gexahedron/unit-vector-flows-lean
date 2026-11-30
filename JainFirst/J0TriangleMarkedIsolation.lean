module

public import JainFirst.J0TriangleComparisonConstruction
public import JainFirst.J0TriangleProjectiveIsolation
public import JainFirst.J0MarkedSourceSlice
public import JainFirst.J0TriangleFiniteness
import all JainFirst.J0MarkedSourceSlice
import all JainFirst.Floer.Triangle
import all JainFirst.Floer.Disc

/-!
# Marked triangle isolation and unconditional evaluation-fibre finiteness

Normalizing the collision and boundary mark produces a projective comparison
with the explicit disc. Its holomorphic conjugation coefficients force it to be
constant, and the fixed boundary evaluation forces the identity. Thus the
normalized fibre is unique. In particular J0R4's marked isolation premise holds,
so its compactness theorem supplies unconditional finite evaluation fibres.
-/

public noncomputable section

open CategoryTheory Complex Filter Function Matrix Metric Set TauCeti
open scoped BigOperators Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The boundary evaluation of the explicit triangle disc at the source mark one. -/
def j0R5_explicitBoundaryPoint : triangle :=
  ⟨roundTrineDisc 1, trineDisc_boundary 1 (by simp)⟩

/-- A normalized actual class-zero disc through the explicit boundary point
agrees with the explicit disc on the entire closed source. -/
theorem j0R5_normalized_triangleDisc_eqOn_explicit
    (u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0))
    (hu : TriangleMarkedNormalized 0 u)
    (hp : u.map.val.eval (u.mark 0) = j0R5_explicitBoundaryPoint) :
    EqOn u.map.val roundTrineDisc closedDisc := by
  obtain ⟨v, hv⟩ := eqOn_round u.map.val u.map.property
  have hpair : v.pairMap = u.map.val.pairMap := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext (fun z ↦ hv (TrineHolomorphicDisc.diskComplexParameter_mem z))
  have hB : v.relClass = trineDiagonalBasis 0 := by
    have he : v.relClass = u.map.val.relClass := by
      rw [TrineHolomorphicDisc.relClass, hpair, Disc.relClass,
        complexOrientedDiskClass_eq_neg_standard, map_neg]
      rfl
    exact he.trans u.class_eq
  have hn : v.diagonalPoints 0 = {0} :=
    (triangleDiagonalPoints_eq_complex u.map v hv 0).symm.trans hu.2
  obtain ⟨g, hmap, hg⟩ := v.exists_holomorphic_comparison_of_basis_normalized hB hn
  have heval : v 1 = TrineHolomorphicDisc.explicit 1 := by
    apply riemannTrineToRound.injective
    change v.round 1 = roundTrineDisc 1
    rw [hv (by simp)]
    have he := congrArg Subtype.val hp
    change u.map.val (u.mark 0) = roundTrineDisc 1 at he
    rwa [hu.1] at he
  have he := v.eqOn_explicit_of_holomorphic_comparison g hmap hg heval
  intro z hz
  exact (hv hz).symm.trans (congrArg riemannTrineToRound (he hz))

/-- The actual one-marked class-zero fibre through the explicit boundary point
contains only one reparametrization orbit. No convergence hypothesis is needed. -/
theorem j0R5_marked_reparametrized_of_evaluation_eq
    (u v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0))
    (hu : u.map.val.eval (u.mark 0) = j0R5_explicitBoundaryPoint)
    (hv : v.map.val.eval (v.mark 0) = j0R5_explicitBoundaryPoint) :
    u.Reparametrized v := by
  obtain ⟨u', hu', huu'⟩ := exists_normalized_triangleMarkedDisc 0 u
  obtain ⟨v', hv', hvv'⟩ := exists_normalized_triangleMarkedDisc 0 v
  have hevu : u'.map.val.eval (u'.mark 0) = j0R5_explicitBoundaryPoint := by
    change DiscModuli.eval 0 (Quotient.mk _ u') = j0R5_explicitBoundaryPoint
    rw [← Quotient.sound huu']
    exact hu
  have hevv : v'.map.val.eval (v'.mark 0) = j0R5_explicitBoundaryPoint := by
    change DiscModuli.eval 0 (Quotient.mk _ v') = j0R5_explicitBoundaryPoint
    rw [← Quotient.sound hvv']
    exact hv
  have heu := j0R5_normalized_triangleDisc_eqOn_explicit u' hu' hevu
  have hev := j0R5_normalized_triangleDisc_eqOn_explicit v' hv' hevv
  have heq : u'.Reparametrized v' :=
    (reparametrized_triangleNormalized_iff 0 u' v' hu' hv').2
      (fun z hz ↦ (heu hz).trans (hev hz).symm)
  have hqu : (Quotient.mk _ u : DiscModuli (L := triangle) triangleProductStructure 1
      (trineDiagonalBasis 0)) = Quotient.mk _ u' := Quotient.sound huu'
  have hqv : (Quotient.mk _ v : DiscModuli (L := triangle) triangleProductStructure 1
      (trineDiagonalBasis 0)) = Quotient.mk _ v' := Quotient.sound hvv'
  have hqn : (Quotient.mk _ u' : DiscModuli (L := triangle) triangleProductStructure 1
      (trineDiagonalBasis 0)) = Quotient.mk _ v' := Quotient.sound heq
  exact Quotient.exact (hqu.trans (hqn.trans hqv.symm))

/-- The precise marked local isolation input required by J0R4, now without any
additional analytic premise. The stronger orbit-uniqueness theorem applies at every index. -/
theorem j0R5_marked_triangle_isolation
    (u : ℕ → MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0))
    (v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0))
    (hu : ∀ n, (u n).map.val.eval ((u n).mark 0) = j0R5_explicitBoundaryPoint)
    (hv : v.map.val.eval (v.mark 0) = j0R5_explicitBoundaryPoint)
    (_hconv : MarkedDiscConvergesWithoutBubbles u v) :
    ∀ᶠ n in atTop, (u n).Reparametrized v :=
  Eventually.of_forall fun n ↦ j0R5_marked_reparametrized_of_evaluation_eq (u n) v (hu n) hv

/-- Every actual Maslov-two product triangle evaluation fibre is finite. -/
theorem j0R5_finite_triangleProduct_evaluationFiber (q : triangle) :
    Finite (MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) q) :=
  j0R4_finite_triangleProduct_evaluationFiber_of_isolation j0R5_explicitBoundaryPoint
    j0R5_marked_triangle_isolation q

/-- Every actual diagonal-class product triangle evaluation fibre is finite.
This is the exact finiteness premise of the vertex-edge product potential theorem. -/
theorem j0R5_finite_triangleProduct_classEvaluationFiber (i : Fin 3) (q : triangle) :
    Finite (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis i) q) :=
  j0R4_finite_triangleProduct_classEvaluationFiber_of_isolation j0R5_explicitBoundaryPoint
    j0R5_marked_triangle_isolation i q

/-- The product triangle Maslov-two counts have unconditional finite fibres. -/
instance triangleProduct_maslovTwoEvaluationFiber_finite (q : triangle) :
    Finite (MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) q) :=
  j0R5_finite_triangleProduct_evaluationFiber q

/-- The diagonal-class product triangle counts have unconditional finite fibres. -/
instance triangleProduct_classEvaluationFiber_finite (i : Fin 3) (q : triangle) :
    Finite (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis i) q) :=
  j0R5_finite_triangleProduct_classEvaluationFiber i q

/-- The three actual product triangle evaluation degrees are equal. -/
theorem j0R5_triangleEvaluationDegreesEqual_product (q : triangle) :
    TriangleEvaluationDegreesEqual triangleProductStructure q :=
  triangleEvaluationDegreesEqual_product q

/-- The product triangle disc potential vanishes for compatible weights, with
no finiteness or marked-isolation hypothesis. -/
theorem j0R5_triangle_discPotential_product_eq_zero
    (q : triangle) {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {w : Fin 3 → kˣ}
    (lift : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground w))
    (hw : ∑ i, ((w i : k)⁻¹) = 0) :
    discPotential (L := triangle) triangleProductStructure lift
      (fun B ↦ trineRelativeMaslov B) q = 0 :=
  triangle_discPotential_product_eq_zero q lift hw

end JainFirst.Floer
