module

public import JainFirst.Floer.TriangleDiscCounts
public import JainFirst.Floer.LocalPearlReduction
import all JainFirst.Floer.TriangleDiscCounts
import all JainFirst.TrineFloerWeights

/-!
# The sweep of actual triangle discs

The cycle is the sum of the homological boundaries of the discs in the actual one-marked
evaluation fibre. It is not a free family of homology classes. No regularity is needed for
the homological identity once the evaluation fibres are finite. Identifying this sum with
a fundamental-cycle pushforward of a smooth two-marked moduli space is a separate analytic
comparison; that comparison is not asserted here.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.Floer.V2

private def triangleHomologyReduction :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.symm).app
      (TopCat.of TrineLevel)).hom ≫
    (TopCat.of TrineLevel).singularHomologyReductionModTwo 1 ≫
      ((TopCat.of TrineLevel).singularHomologyModTwoIso 1).hom ≫
        ((ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).mapIso
          (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).mapIso
            (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).toModuleIso).app
              (TopCat.of TrineLevel))).hom

/-- The mod-two homological boundary of an actual parametrized triangle disc. -/
def triangleDiscBoundary (u : Disc triangleModel triangle) : TrineModTwoH₁ :=
  triangleHomologyReduction
    ((trinePair.singularHomologyδ (ModuleCat.of ℤ ℤ) 2 1).hom u.relClass)

/-- A disc in the positive diagonal class has its prescribed mod-two boundary. -/
theorem triangleDiscBoundary_eq {i : Fin 3} (u : Disc triangleModel triangle)
    (hu : u.relClass = trineDiagonalBasis i) :
    triangleDiscBoundary u = trineDiscBoundaryModTwo i := by
  unfold triangleDiscBoundary
  rw [hu]
  rfl

variable (J : SmoothAlmostComplexStructure triangleModel TrineProduct) (p : triangle)
  [Finite (MaslovTwoEvaluationFiber (L := triangle) J (fun B ↦ trineRelativeMaslov B) p)]

private theorem fibreFinite (i : Fin 3) :
    Finite (DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p) := by
  let f : DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p →
      MaslovTwoEvaluationFiber (L := triangle) J (fun B ↦ trineRelativeMaslov B) p :=
    fun u ↦ ⟨⟨trineDiagonalBasis i, trineRelativeMaslov_diagonalBasis i⟩, u⟩
  exact Finite.of_injective f (fun _ _ h ↦ (Sigma.mk.inj h).2.eq)

/-- Sum the boundaries of the actual discs through `p`, retaining their integral class.
Choosing a representative does not affect the summand: its relative class is fixed. -/
def triangleSweepClass (i : Fin 3) : TrineModTwoH₁ :=
  letI := fibreFinite J p i
  letI := Fintype.ofFinite (DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p)
  ∑ u : DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p,
    triangleDiscBoundary (Quotient.out u.val).map.val

/-- The corrected two-marked homological count identity, for actual finite evaluation fibres.
Every summand is the boundary of its actual disc, and the scalar is its evaluation count. -/
theorem triangleSweepClass_eq (i : Fin 3) :
    triangleSweepClass J p i = triangleEvaluationCount J p i • trineDiscBoundaryModTwo i := by
  classical
  let := fibreFinite J p i
  let := Fintype.ofFinite (DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p)
  have hb (u : DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p) :
      triangleDiscBoundary (Quotient.out u.val).map.val = trineDiscBoundaryModTwo i :=
    triangleDiscBoundary_eq _ (Quotient.out u.val).class_eq
  simp only [triangleSweepClass, hb, Finset.sum_const, Finset.card_univ,
    triangleEvaluationCount, discEvaluationCount, Nat.card_eq_fintype_card,
    Nat.cast_smul_eq_nsmul]

/-- The former free-variable predicate now receives the actual geometric families. -/
theorem triangleTwoMarkedCycles :
    TriangleTwoMarkedCycles (triangleEvaluationCount J p) (triangleSweepClass J p) :=
  triangleSweepClass_eq J p

end JainFirst.Floer.V2
