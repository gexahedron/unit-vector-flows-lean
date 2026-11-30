module

public import JainFirst.J0TriangleDiscCompactness
public import JainFirst.J0TriangleFiniteReduction

/-!
# Triangle fibre finiteness reduces to marked isolation alone

The fixed-area compactness and diagonal-class area inputs are supplied by the
native disc and sphere integration comparisons. The remaining hypothesis is the
geometric marked isolation assertion at one point in class `B₀`. It is stated in
full and is not inferred from the local determinant calculation or from regularity
of the explicit model discs. Thus these are conditional finiteness and potential
theorems; unconditional finiteness is not asserted in this module.
-/

public noncomputable section

open CategoryTheory Filter Function Metric Set TauCeti
open scoped BigOperators Manifold Topology

namespace JainFirst.Floer

/-- With the actual area and compactness inputs discharged, geometric marked isolation
in class zero at one point implies finiteness of every actual Maslov-two evaluation fibre. -/
theorem j0R4_finite_triangleProduct_evaluationFiber_of_isolation (p : triangle)
    (hisolate : ∀ (u : ℕ → MarkedDisc (L := triangle) triangleProductStructure 1
        (trineDiagonalBasis 0))
      (v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0)),
      (∀ n, (u n).map.val.eval ((u n).mark 0) = p) →
      v.map.val.eval (v.mark 0) = p → MarkedDiscConvergesWithoutBubbles u v →
        ∀ᶠ n in atTop, (u n).Reparametrized v)
    (q : triangle) :
    Finite (MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) q) :=
  j0R_finite_triangleProduct_evaluationFiber_of_fixedCompactness_and_isolation p
    triangleProduct_fixedDiscSequentialCompactness
    (fun v hB ↦ j0R4_triangleDisc_area_of_diagonalClass 0 v.val hB) hisolate q

/-- The same one-point marked isolation assertion gives finiteness in every diagonal
class at every boundary evaluation point. No classwise finiteness premise remains. -/
theorem j0R4_finite_triangleProduct_classEvaluationFiber_of_isolation (p : triangle)
    (hisolate : ∀ (u : ℕ → MarkedDisc (L := triangle) triangleProductStructure 1
        (trineDiagonalBasis 0))
      (v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0)),
      (∀ n, (u n).map.val.eval ((u n).mark 0) = p) →
      v.map.val.eval (v.mark 0) = p → MarkedDiscConvergesWithoutBubbles u v →
        ∀ᶠ n in atTop, (u n).Reparametrized v)
    (i : Fin 3) (q : triangle) :
    Finite (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis i) q) := by
  have hc := (finite_triangleProduct_evaluationFiber_iff_classZero p p).1
    (j0R4_finite_triangleProduct_evaluationFiber_of_isolation p hisolate p)
  let := hc
  exact Finite.of_equiv _ (triangleProductClassZeroEvaluationFiberEquiv i p q)

/-- Marked isolation is the only open analytic input in the equality of the three
product-structure triangle evaluation degrees. -/
theorem j0R4_triangleEvaluationDegreesEqual_product_of_isolation (p : triangle)
    (hisolate : ∀ (u : ℕ → MarkedDisc (L := triangle) triangleProductStructure 1
        (trineDiagonalBasis 0))
      (v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0)),
      (∀ n, (u n).map.val.eval ((u n).mark 0) = p) →
      v.map.val.eval (v.mark 0) = p → MarkedDiscConvergesWithoutBubbles u v →
        ∀ᶠ n in atTop, (u n).Reparametrized v)
    (q : triangle) :
    let := j0R4_finite_triangleProduct_evaluationFiber_of_isolation p hisolate q
    TriangleEvaluationDegreesEqual triangleProductStructure q := by
  let := j0R4_finite_triangleProduct_evaluationFiber_of_isolation p hisolate q
  exact triangleEvaluationDegreesEqual_product q

/-- For compatible weights the actual product triangle potential vanishes, conditional
only on the displayed geometric marked isolation assertion at one boundary point. -/
theorem j0R4_triangle_discPotential_product_eq_zero_of_isolation (p : triangle)
    (hisolate : ∀ (u : ℕ → MarkedDisc (L := triangle) triangleProductStructure 1
        (trineDiagonalBasis 0))
      (v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0)),
      (∀ n, (u n).map.val.eval ((u n).mark 0) = p) →
      v.map.val.eval (v.mark 0) = p → MarkedDiscConvergesWithoutBubbles u v →
        ∀ᶠ n in atTop, (u n).Reparametrized v)
    (q : triangle) {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {w : Fin 3 → kˣ}
    (lift : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground w))
    (hw : ∑ i, ((w i : k)⁻¹) = 0) :
    let := j0R4_finite_triangleProduct_evaluationFiber_of_isolation p hisolate q
    discPotential (L := triangle) triangleProductStructure lift
      (fun B ↦ trineRelativeMaslov B) q = 0 := by
  let := j0R4_finite_triangleProduct_evaluationFiber_of_isolation p hisolate q
  exact triangle_discPotential_product_eq_zero q lift hw

end JainFirst.Floer
