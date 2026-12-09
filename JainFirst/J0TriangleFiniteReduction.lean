module

public import JainFirst.J0MarkedCompactness
public import JainFirst.J0TriangleEvaluation

/-!
# Finiteness reduces to one triangle class at one boundary point

Cyclic factor permutation and physical rotation identify every classwise evaluation
fibre at the product structure with the class-zero fibre at a single chosen point.
The full Maslov-two fibre is therefore three copies of that actual fibre.

For a direct finiteness proof, fixed-structure extraction, the class-zero area
identity, and local marked isolation at that one point suffice. These three
analytic inputs are explicit; this module does not assert they are discharged.
-/

public noncomputable section

open Function Metric Set TauCeti
open scoped Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The actual evaluation fibres in consecutive diagonal classes at the same point
are equivalent at `J₀`. This uses cyclic factor permutation and physical rotation. -/
def triangleProductEvaluationFiberRotateEquiv (i : Fin 3) (p : triangle) :
    DiscEvaluationFiber (L := triangle) triangleProductStructure (trineDiagonalBasis i) p ≃
      DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis (i + 1)) p := by
  have e := discEvaluationFiberEquiv triangleRotate mapsTo_triangleRotate
    mapsTo_triangleRotate_symm triangleProductStructure
    (diffeoClassMap_triangleRotate_diagonalBasis i) (triangleRotateInvPoint p) p
    (triangleRotate.apply_symm_apply p.val).symm
  rw [pullback_triangleRotate_triangleProductStructure] at e
  exact (triangleProductEvaluationFiberEquiv (trineDiagonalBasis i) p
    (triangleRotateInvPoint p)).trans e

/-- One chosen class-zero evaluation fibre is equivalent to each classwise fibre
at every boundary point, without finiteness, compactness or regularity assumptions. -/
def triangleProductClassZeroEvaluationFiberEquiv (i : Fin 3) (p q : triangle) :
    DiscEvaluationFiber (L := triangle) triangleProductStructure (trineDiagonalBasis 0) p ≃
      DiscEvaluationFiber (L := triangle) triangleProductStructure (trineDiagonalBasis i) q := by
  have e0 := triangleProductEvaluationFiberRotateEquiv 0 p
  have e1 := triangleProductEvaluationFiberRotateEquiv 1 p
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j))) i
  · exact triangleProductEvaluationFiberEquiv (trineDiagonalBasis 0) p q
  · exact e0.trans (triangleProductEvaluationFiberEquiv (trineDiagonalBasis 1) p q)
  · exact (e0.trans e1).trans
      (triangleProductEvaluationFiberEquiv (trineDiagonalBasis 2) p q)

/-- The actual full Maslov-two evaluation fibre consists of three copies of the
class-zero fibre at any one chosen boundary point. -/
def triangleProductMaslovTwoEvaluationFiberEquiv (p q : triangle) :
    MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) q ≃
        Fin 3 × DiscEvaluationFiber (L := triangle) triangleProductStructure
          (trineDiagonalBasis 0) p :=
  (triangleEvaluationPartition triangle_product_maslovTwo_support).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun i ↦
      (triangleProductClassZeroEvaluationFiberEquiv i p q).symm)

/-- Finiteness of one class-zero fibre is exactly the missing finiteness premise
for the full Maslov-two fibre, at every evaluation point. -/
theorem finite_triangleProduct_evaluationFiber_iff_classZero (p q : triangle) :
    Finite (MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) q) ↔
        Finite (DiscEvaluationFiber (L := triangle) triangleProductStructure
          (trineDiagonalBasis 0) p) := by
  let e := triangleProductMaslovTwoEvaluationFiberEquiv p q
  constructor
  · intro h
    let := h
    apply Finite.of_injective (fun x ↦ e.symm (0, x))
    intro x y hxy
    have he := congrArg e hxy
    simpa only [Equiv.apply_symm_apply, Prod.mk.injEq, true_and] using he
  · intro h
    let := h
    exact Finite.of_equiv _ e.symm

/-- A direct route to the finiteness premise of the product triangle potential.
Only class zero at the chosen point `p` needs an area identity and marked isolation.
The fixed-structure extraction and these two analytic inputs remain explicit. -/
theorem j0R_finite_triangleProduct_evaluationFiber_of_fixedCompactness_and_isolation
    (p : triangle)
    (hcompact : FixedDiscSequentialCompactness trineProductForm triangle
      triangleProductStructure (2 * Real.pi))
    (harea : ∀ v : HolomorphicDisc triangleModel triangle triangleProductStructure,
      v.val.relClass = trineDiagonalBasis 0 → v.val.area trineProductForm = 2 * Real.pi)
    (hisolate : ∀ (u : ℕ → MarkedDisc (L := triangle) triangleProductStructure 1
        (trineDiagonalBasis 0))
      (v : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0)),
      (∀ n, (u n).map.val.eval ((u n).mark 0) = p) →
      v.map.val.eval (v.mark 0) = p → MarkedDiscConvergesWithoutBubbles u v →
        ∀ᶠ n in Filter.atTop, (u n).Reparametrized v)
    (q : triangle) :
    Finite (MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) q) := by
  apply (finite_triangleProduct_evaluationFiber_iff_classZero p q).2
  exact finite_discEvaluationFiber_of_fixedCompactness_and_isolation hcompact harea p hisolate

end JainFirst.Floer
