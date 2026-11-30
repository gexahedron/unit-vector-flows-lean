module

public import JainFirst.Floer.V5.Cards.AlgebraCountEvaluation
import all JainFirst.Floer.V5.Cards.AlgebraCountEvaluation
import all JainFirst.Floer.V4.Cards.AlgebraFunctorMatrices
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.MatrixFactorizationDG
import all JainFirst.MatrixFactorization
import all JainFirst.ParityDGCategory
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity
import all Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import all Mathlib.Data.Fin.Tuple.Basic

/-!
# Differentials of hybrid-compatible count matrices

Adapted from `JainFirst.Floer.V4.Cards.Algebra2CountDifferential`.

This adapts the V4 count algebra to an arbitrary finite generator basis. No
Hamiltonian-generator geometry or unit identity is used. The generic V4 positive-equation
constructor and matrix evaluation theorems are reused.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open JainFirst.Floer.V4.AlgebraFunctor

namespace JainFirst.Floer.V5.AlgebraFunctor

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom
  mixedFactorization MatrixFactorization.toModuleDuplex
  ParityLinearQuiver.restrictScalars CurvedDuplexDG.quiver ModuleCat.restrictScalars

variable {O P : Type} (H : O → O → Type)
  (degree : ∀ X Y, H X Y → ZMod 2) [∀ X Y, Fintype (H X Y)]
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (counts : FloerCountData R O H) (T : O) (j : P → O)
  (potential : R) (hsquare : ∀ X, MixedScalarSquare H degree counts T (j X) potential)


/-- The honest mixed unary operation on the specified free generator module. -/
def honestMixedDifferential (Y : O) :
    (H T Y →₀ R) →ₗ[R] (H T Y →₀ R) :=
  (counts.operations degree).differential T Y

omit [CharP R 2] in
private theorem unary_entry (Y : O) (a z : H T Y) :
    (counts.operations degree).differential T Y
      (Finsupp.single a 1) z = mixedUnaryCoefficient H counts T Y a z := by
  let x : ∀ i : Fin 1, H ((![T, Y]) i.castSucc) ((![T, Y]) i.succ) :=
    Fin.snoc (fun i ↦ i.elim0) a
  erw [ParityLinearQuiver.Operations.differential, MultilinearMap.curryRight_apply]
  have he : (Fin.snoc (fun i : Fin 0 ↦ i.elim0) (Finsupp.single a (1 : R))) =
      fun i : Fin 1 ↦ Finsupp.single (x i) 1 := by
    funext i
    fin_cases i
    rfl
  erw [he, FloerCountData.operations_on_generators, FloerCountData.generatorValue_apply]
  rfl

omit [CharP R 2] in
private theorem mixedDifferential_entry (Y : O) (p q : ZMod 2)
    (a : MixedGenerator H degree T Y p) (z : MixedGenerator H degree T Y q) :
    mixedDifferential H degree counts T Y p q (Finsupp.single a 1) z =
      mixedUnaryCoefficient H counts T Y a.val z.val := by
  simp [mixedDifferential, Finsupp.linearCombination_single, Finset.sum_apply',
    Finsupp.single_apply]

omit [∀ X Y, Fintype (H X Y)] [CharP R 2] in
private theorem unary_degree (hdegree : counts.RespectsParity degree) (Y : O)
    (a z : H T Y) (h : mixedUnaryCoefficient H counts T Y a z ≠ 0) :
    degree T Y z = degree T Y a + 1 := by
  let x : ∀ i : Fin 1, H ((![T, Y]) i.castSucc) ((![T, Y]) i.succ) :=
    Fin.snoc (fun i ↦ i.elim0) a
  have hd := hdegree 1 ![T, Y] x z h
  have hs : (∑ i : Fin 1, degree _ _ (x i)) = degree T Y a := by
    rw [Fin.sum_univ_one]
    rfl
  rw [hs] at hd
  exact hd

omit [CharP R 2] in
/-- The total matrix-factorization differential is the honest mixed unary count. -/
private theorem mixedParityEquiv_differential (hdegree : counts.RespectsParity degree) (X : P)
    (a : H T (j X) →₀ R) :
    mixedParityEquiv H degree T (j X)
        ((counts.operations degree).differential T (j X) a) =
      totalDifferential (ownMixedObjects H degree counts T j potential hsquare) X
        (mixedParityEquiv H degree T (j X) a) := by
  have he : (mixedParityEquiv H degree T (j X)).toLinearMap ∘ₗ
      (counts.operations degree).differential T (j X) =
      totalDifferential (ownMixedObjects H degree counts T j potential hsquare) X ∘ₗ
        (mixedParityEquiv H degree T (j X)).toLinearMap := by
    apply Finsupp.basisSingleOne.ext
    intro b
    change mixedParityEquiv H degree T (j X)
      ((counts.operations degree).differential T (j X)
        (Finsupp.single b 1)) =
      totalDifferential (ownMixedObjects H degree counts T j potential hsquare) X
        (mixedParityEquiv H degree T (j X) (Finsupp.single b 1))
    rcases parity_cases (degree T (j X) b) with hb | hb
    · rw [mixedParityEquiv_single_zero H degree T _ ⟨b, hb⟩, totalDifferential_apply]
      refine Prod.ext ?_ ?_ <;> ext z
      · change ((counts.operations degree).differential
          T (j X) (Finsupp.single b 1)) z.val = 0
        rw [unary_entry]
        by_contra h
        have hz := unary_degree H degree counts T hdegree (j X) b z.val h
        rw [hb, z.property, zero_add] at hz
        exact zero_ne_one hz
      · change ((counts.operations degree).differential
          T (j X) (Finsupp.single b 1)) z.val =
            mixedDifferential H degree counts T (j X) 0 1 (Finsupp.single ⟨b, hb⟩ 1) z
        rw [unary_entry, mixedDifferential_entry]
    · rw [mixedParityEquiv_single_one H degree T _ ⟨b, hb⟩, totalDifferential_apply]
      refine Prod.ext ?_ ?_ <;> ext z
      · change ((counts.operations degree).differential
          T (j X) (Finsupp.single b 1)) z.val =
            mixedDifferential H degree counts T (j X) 1 0 (Finsupp.single ⟨b, hb⟩ 1) z
        rw [unary_entry, mixedDifferential_entry]
      · change ((counts.operations degree).differential
          T (j X) (Finsupp.single b 1)) z.val = 0
        rw [unary_entry]
        by_contra h
        have hz := unary_degree H degree counts T hdegree (j X) b z.val h
        rw [hb, z.property, show (1 + 1 : ZMod 2) = 0 by decide] at hz
        exact one_ne_zero hz
  exact LinearMap.congr_fun he a

omit [CharP k 2] [CharP R 2] in
/-- Ground-field evaluation still detects all four matrix blocks. -/
theorem mixedEvaluateOver_injective (X Y : P) :
    Function.Injective (mixedEvaluateOver (k := k) H degree counts T j potential hsquare X Y) := by
  intro c c' h
  exact mixedEvaluate_injective H degree counts T j potential hsquare X Y h

/-- Target composition is composition of the evaluated mixed maps. -/
theorem mixedEvaluateOver_composition (X Y Z : P)
    (c : ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (ownMixedObjects H degree counts T j potential hsquare X)
      (ownMixedObjects H degree counts T j potential hsquare Y))
    (c' : ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (ownMixedObjects H degree counts T j potential hsquare Y)
      (ownMixedObjects H degree counts T j potential hsquare Z))
    (a : H T (j X) →₀ R) :
    mixedEvaluateOver H degree counts T j potential hsquare X Z
        ((MatrixFactorization.dgCategoryOver (K := k) potential).comp _ _ _ c c') a =
      mixedEvaluateOver H degree counts T j potential hsquare Y Z c'
        (mixedEvaluateOver H degree counts T j potential hsquare X Y c a) := by
  let A := ownMixedObjects H degree counts T j potential hsquare
  change (mixedParityEquiv H degree T (j Z)).symm
      (matrixCochainEquiv A X Z ((MatrixFactorization.dgCategory potential).comp _ _ _ c c')
        (mixedParityEquiv H degree T (j X) a)) =
    (mixedParityEquiv H degree T (j Z)).symm
      (matrixCochainEquiv A Y Z c' (mixedParityEquiv H degree T (j Y)
        ((mixedParityEquiv H degree T (j Y)).symm
          (matrixCochainEquiv A X Y c (mixedParityEquiv H degree T (j X) a)))))
  rw [LinearEquiv.apply_symm_apply, matrixCochainEquiv_composition, LinearMap.comp_apply]

/-- The target DG differential evaluates to the two end insertions of the mixed unary map. -/
theorem mixedEvaluateOver_differential (hdegree : counts.RespectsParity degree) (X Y : P)
    (c : ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (ownMixedObjects H degree counts T j potential hsquare X)
      (ownMixedObjects H degree counts T j potential hsquare Y))
    (a : H T (j X) →₀ R) :
    mixedEvaluateOver H degree counts T j potential hsquare X Y
        ((MatrixFactorization.dgCategoryOver (K := k) potential).d _ _ c) a =
      honestMixedDifferential H degree counts T (j Y)
          (mixedEvaluateOver H degree counts T j potential hsquare X Y c a) +
        mixedEvaluateOver H degree counts T j potential hsquare X Y c
          (honestMixedDifferential H degree counts T (j X) a) := by
  let A := ownMixedObjects H degree counts T j potential hsquare
  let cR : (MatrixFactorization.dgQuiver potential).hom (A X) (A Y) := c
  change (mixedParityEquiv H degree T (j Y)).symm
      (matrixCochainEquiv A X Y ((MatrixFactorization.dgCategory potential).d _ _ cR)
        (mixedParityEquiv H degree T (j X) a)) =
    honestMixedDifferential H degree counts T (j Y)
      ((mixedParityEquiv H degree T (j Y)).symm
        (matrixCochainEquiv A X Y cR (mixedParityEquiv H degree T (j X) a))) +
    (mixedParityEquiv H degree T (j Y)).symm
      (matrixCochainEquiv A X Y cR
        (mixedParityEquiv H degree T (j X) (honestMixedDifferential H degree counts T (j X) a)))
  apply (mixedParityEquiv H degree T (j Y)).injective
  rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    honestMixedDifferential,
    mixedParityEquiv_differential H degree counts T j potential hsquare hdegree,
    LinearEquiv.apply_symm_apply, honestMixedDifferential,
    mixedParityEquiv_differential H degree counts T j potential hsquare hdegree,
    matrixCochainEquiv_differential, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]

end JainFirst.Floer.V5.AlgebraFunctor
