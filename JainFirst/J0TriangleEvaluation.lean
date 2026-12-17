module

public import JainFirst.TriangleFactorSymmetryComplex
public import JainFirst.J0EquivariantEvaluation
public import JainFirst.J0TriangleRotations
import all JainFirst.Floer.TriangleDiscCounts

/-!
# Triangle counts at the single product complex structure

Factor rotation fixes `J₀`, so point independence at this one structure suffices
for equal class counts and zero potential. No comparison of different complex
structures or rotation-stability regularity hypothesis occurs.

Physical rotations identify the actual classwise marked evaluation fibres at
every pair of points. Thus point independence is proved at `J₀`. Finiteness of
the actual fibres remains an explicit input to their mod-two counts.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

/-- At `J₀`, finiteness of the three class fibres implies finiteness of the full
Maslov-two fibre; the support statement is already proved at this structure. -/
theorem finite_triangleProduct_maslovTwoEvaluationFiber (p : triangle)
    [∀ i : Fin 3, Finite (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis i) p)] :
    Finite (MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) p) := by
  let e := triangleEvaluationPartition (J := triangleProductStructure) (p := p)
    triangle_product_maslovTwo_support
  exact Finite.of_equiv _ e

/-- Physical holomorphic rotations identify the actual evaluation fibres at any two
triangle points, in every relative class, with no moduli regularity premise. -/
def triangleProductEvaluationFiberEquiv (B : DiscClass triangle) (p q : triangle) :
    DiscEvaluationFiber (L := triangle) triangleProductStructure B p ≃
      DiscEvaluationFiber (L := triangle) triangleProductStructure B q := by
  classical
  let g := (exists_triangleProjectiveRotationPoint_eq p q).choose
  have hg := (exists_triangleProjectiveRotationPoint_eq p q).choose_spec
  have hq : q.val = triangleProjectiveRotation g p.val :=
    (congrArg Subtype.val hg).symm
  have e := discEvaluationFiberEquiv (triangleProjectiveRotation g)
    (mapsTo_triangleProjectiveRotation g) (mapsTo_triangleProjectiveRotation_symm g)
    triangleProductStructure (diffeoClassMap_triangleProjectiveRotation g B) p q hq
  rw [pullback_triangleProjectiveRotation_triangleProductStructure] at e
  exact e

/-- At the fixed product structure, every classwise evaluation cardinality is
independent of the point, even before any finiteness or regularity assumption. -/
theorem card_triangleProduct_evaluationFiber_eq (B : DiscClass triangle) (p q : triangle) :
    Nat.card (DiscEvaluationFiber (L := triangle) triangleProductStructure B p) =
      Nat.card (DiscEvaluationFiber (L := triangle) triangleProductStructure B q) :=
  Nat.card_congr (triangleProductEvaluationFiberEquiv B p q)

variable (p : triangle)
  [Finite (MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
    (fun B ↦ trineRelativeMaslov B) p)]

/-- Fixed-structure point independence and the holomorphic cyclic symmetry imply
equality of the three counts. The only invariance premise concerns boundary points
at `J₀`; there is no almost-complex-structure cobordism premise. -/
theorem triangleEvaluationDegreesEqual_product_of_point_independence
    (hpoint : ∀ (i : Fin 3) (x y : triangle),
      (Nat.card (DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) x) : ZMod 2) =
      Nat.card (DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) y)) :
    TriangleEvaluationDegreesEqual triangleProductStructure p := by
  have hstep (i : Fin 3) :
      triangleEvaluationCount triangleProductStructure p (i + 1) =
        triangleEvaluationCount triangleProductStructure p i := by
    change (Nat.card (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis (i + 1)) p) : ZMod 2) = _
    have h := card_triangleEvaluationFiber_rotate triangleProductStructure p i
    rw [pullback_triangleRotate_triangleProductStructure] at h
    rw [← h]
    exact hpoint i (triangleRotateInvPoint p) p
  intro i
  fin_cases i
  · rfl
  · exact hstep 0
  · exact (hstep 1).trans (hstep 0)

/-- A transitive equivariant action on the actual classwise marked moduli discharges
the fixed-structure point-independence premise. No topology is needed for this step. -/
theorem triangleEvaluationDegreesEqual_product_of_equivariant
    {G : Type*} [Group G] [MulAction G triangle]
    [∀ i : Fin 3, MulAction G
      (DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))]
    (htrans : ∀ x y : triangle, ∃ g : G, g • x = y)
    (heval : ∀ (i : Fin 3) (g : G)
      (u : DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)),
      DiscModuli.eval 0 (g • u) = g • DiscModuli.eval 0 u) :
    TriangleEvaluationDegreesEqual triangleProductStructure p := by
  apply triangleEvaluationDegreesEqual_product_of_point_independence p
  intro i x y
  exact congrArg (fun n : ℕ ↦ (n : ZMod 2))
    (card_equivariantEvaluationFiber_eq (DiscModuli.eval (J := triangleProductStructure)
      (B := trineDiagonalBasis i) (0 : Fin 1)) (heval i) htrans x y)

/-- The three actual triangle evaluation counts at `J₀` coincide. Finiteness is the
only remaining moduli input; point independence is proved by physical rotations. -/
theorem triangleEvaluationDegreesEqual_product :
    TriangleEvaluationDegreesEqual triangleProductStructure p := by
  apply triangleEvaluationDegreesEqual_product_of_point_independence p
  intro i x y
  exact congrArg (fun n : ℕ ↦ (n : ZMod 2))
    (card_triangleProduct_evaluationFiber_eq (trineDiagonalBasis i) x y)

/-- The product-structure triangle potential vanishes once fixed-structure point
independence is supplied. Positivity supplies the support premise unconditionally. -/
theorem triangle_discPotential_product_eq_zero_of_point_independence
    {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
    (lift : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))
    (hq : ∑ i, ((q i : k)⁻¹) = 0)
    (hpoint : ∀ (i : Fin 3) (x y : triangle),
      (Nat.card (DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) x) : ZMod 2) =
      Nat.card (DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) y)) :
    discPotential (L := triangle) triangleProductStructure lift
      (fun B ↦ trineRelativeMaslov B) p = 0 :=
  triangle_discPotential_eq_zero triangleProductStructure p lift hq
    triangle_product_maslovTwo_support
    (triangleEvaluationDegreesEqual_product_of_point_independence p hpoint)

/-- The actual product-structure triangle potential is zero for the compatible
weights. The support and equal-degree premises are both discharged at `J₀`. -/
theorem triangle_discPotential_product_eq_zero
    {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {q : Fin 3 → kˣ}
    (lift : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))
    (hq : ∑ i, ((q i : k)⁻¹) = 0) :
    discPotential (L := triangle) triangleProductStructure lift
      (fun B ↦ trineRelativeMaslov B) p = 0 :=
  triangle_discPotential_eq_zero triangleProductStructure p lift hq
    triangle_product_maslovTwo_support (triangleEvaluationDegreesEqual_product p)

end JainFirst.Floer
