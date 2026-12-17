module

public import JainFirst.Floer.V4.Cards.Algebra2CountEvaluation
import all JainFirst.Floer.V4.Cards.Algebra2CountEvaluation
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
# Differential and composition of the actual count matrices

Count parity identifies the total differential of the constructed matrix factorization
with the honest mixed unary operation. Matrix evaluation then identifies the target
DG differential and product with the two types of initial mixed insertions.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V4.AlgebraFunctor

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom
  V3.mixedFactorization MatrixFactorization.toModuleDuplex
  ParityLinearQuiver.restrictScalars CurvedDuplexDG.quiver ModuleCat.restrictScalars

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)] (fR : V3.PositiveRigidFiniteness D)
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T : O) (j : P → O)
  (potential : R) (hsquare : ∀ X, V3.MixedScalarSquare D fR w T (j X) potential)

/-- The honest mixed unary operation on the specified free chord module. -/
def honestMixedDifferential (Y : O) :
    (D.Generators T Y →₀ R) →ₗ[R] (D.Generators T Y →₀ R) :=
  ((V3.ringMonotoneCounts D fR w).operations D.degree).differential T Y

private theorem unary_entry (Y : O) (a z : D.Generators T Y) :
    ((V3.ringMonotoneCounts D fR w).operations D.degree).differential T Y
      (Finsupp.single a 1) z = V3.mixedUnaryCoefficient D fR w T Y a z := by
  let x : ∀ i : Fin 1, D.Generators ((![T, Y]) i.castSucc) ((![T, Y]) i.succ) :=
    Fin.snoc (fun i ↦ i.elim0) a
  erw [ParityLinearQuiver.Operations.differential, MultilinearMap.curryRight_apply]
  have he : (Fin.snoc (fun i : Fin 0 ↦ i.elim0) (Finsupp.single a (1 : R))) =
      fun i : Fin 1 ↦ Finsupp.single (x i) 1 := by
    funext i
    fin_cases i
    rfl
  erw [he, FloerCountData.operations_on_generators, FloerCountData.generatorValue_apply]
  rfl

private theorem mixedDifferential_entry (Y : O) (p q : ZMod 2)
    (a : V3.MixedGenerator D T Y p) (z : V3.MixedGenerator D T Y q) :
    V3.mixedDifferential D fR w T Y p q (Finsupp.single a 1) z =
      V3.mixedUnaryCoefficient D fR w T Y a.val z.val := by
  simp [V3.mixedDifferential, Finsupp.linearCombination_single, Finset.sum_apply',
    Finsupp.single_apply]

omit [∀ X Y, Fintype (D.Generators X Y)] in
private theorem unary_degree (hdegree : V3.CountParity D fR) (Y : O)
    (a z : D.Generators T Y) (h : V3.mixedUnaryCoefficient D fR w T Y a z ≠ 0) :
    D.degree T Y z = D.degree T Y a + 1 := by
  let x : ∀ i : Fin 1, D.Generators ((![T, Y]) i.castSucc) ((![T, Y]) i.succ) :=
    Fin.snoc (fun i ↦ i.elim0) a
  have hd := FloerCountData.respectsParity_map (V3.positiveClassCounts D fR)
    (V3.ringWeightSpecialization w) hdegree 1 ![T, Y] x z h
  have hs : (∑ i : Fin 1, D.degree _ _ (x i)) = D.degree T Y a := by
    rw [Fin.sum_univ_one]
    rfl
  rw [hs] at hd
  exact hd

/-- The total matrix-factorization differential is the honest mixed unary count. -/
private theorem mixedParityEquiv_differential (hdegree : V3.CountParity D fR) (X : P)
    (a : D.Generators T (j X) →₀ R) :
    mixedParityEquiv D T (j X)
        (((V3.ringMonotoneCounts D fR w).operations D.degree).differential T (j X) a) =
      totalDifferential (V3.ownMixedObjects D fR w T j potential hsquare) X
        (mixedParityEquiv D T (j X) a) := by
  have he : (mixedParityEquiv D T (j X)).toLinearMap ∘ₗ
      ((V3.ringMonotoneCounts D fR w).operations D.degree).differential T (j X) =
      totalDifferential (V3.ownMixedObjects D fR w T j potential hsquare) X ∘ₗ
        (mixedParityEquiv D T (j X)).toLinearMap := by
    apply Finsupp.basisSingleOne.ext
    intro b
    change mixedParityEquiv D T (j X)
      (((V3.ringMonotoneCounts D fR w).operations D.degree).differential T (j X)
        (Finsupp.single b 1)) =
      totalDifferential (V3.ownMixedObjects D fR w T j potential hsquare) X
        (mixedParityEquiv D T (j X) (Finsupp.single b 1))
    rcases parity_cases (D.degree T (j X) b) with hb | hb
    · rw [mixedParityEquiv_single_zero D T _ ⟨b, hb⟩, totalDifferential_apply]
      refine Prod.ext ?_ ?_ <;> ext z
      · change (((V3.ringMonotoneCounts D fR w).operations D.degree).differential
          T (j X) (Finsupp.single b 1)) z.val = 0
        rw [unary_entry]
        by_contra h
        have hz := unary_degree D fR w T hdegree (j X) b z.val h
        rw [hb, z.property, zero_add] at hz
        exact zero_ne_one hz
      · change (((V3.ringMonotoneCounts D fR w).operations D.degree).differential
          T (j X) (Finsupp.single b 1)) z.val =
            V3.mixedDifferential D fR w T (j X) 0 1 (Finsupp.single ⟨b, hb⟩ 1) z
        rw [unary_entry, mixedDifferential_entry]
    · rw [mixedParityEquiv_single_one D T _ ⟨b, hb⟩, totalDifferential_apply]
      refine Prod.ext ?_ ?_ <;> ext z
      · change (((V3.ringMonotoneCounts D fR w).operations D.degree).differential
          T (j X) (Finsupp.single b 1)) z.val =
            V3.mixedDifferential D fR w T (j X) 1 0 (Finsupp.single ⟨b, hb⟩ 1) z
        rw [unary_entry, mixedDifferential_entry]
      · change (((V3.ringMonotoneCounts D fR w).operations D.degree).differential
          T (j X) (Finsupp.single b 1)) z.val = 0
        rw [unary_entry]
        by_contra h
        have hz := unary_degree D fR w T hdegree (j X) b z.val h
        rw [hb, z.property, show (1 + 1 : ZMod 2) = 0 by decide] at hz
        exact one_ne_zero hz
  exact LinearMap.congr_fun he a

omit [CharP k 2] in
/-- Ground-field evaluation still detects all four matrix blocks. -/
theorem mixedEvaluateOver_injective (X Y : P) :
    Function.Injective (mixedEvaluateOver (k := k) D fR w T j potential hsquare X Y) := by
  intro c c' h
  exact mixedEvaluate_injective D fR w T j potential hsquare X Y h

/-- Target composition is composition of the evaluated mixed maps. -/
theorem mixedEvaluateOver_composition (X Y Z : P)
    (c : ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (V3.ownMixedObjects D fR w T j potential hsquare X)
      (V3.ownMixedObjects D fR w T j potential hsquare Y))
    (c' : ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (V3.ownMixedObjects D fR w T j potential hsquare Y)
      (V3.ownMixedObjects D fR w T j potential hsquare Z))
    (a : D.Generators T (j X) →₀ R) :
    mixedEvaluateOver D fR w T j potential hsquare X Z
        ((MatrixFactorization.dgCategoryOver (K := k) potential).comp _ _ _ c c') a =
      mixedEvaluateOver D fR w T j potential hsquare Y Z c'
        (mixedEvaluateOver D fR w T j potential hsquare X Y c a) := by
  let A := V3.ownMixedObjects D fR w T j potential hsquare
  change (mixedParityEquiv D T (j Z)).symm
      (matrixCochainEquiv A X Z ((MatrixFactorization.dgCategory potential).comp _ _ _ c c')
        (mixedParityEquiv D T (j X) a)) =
    (mixedParityEquiv D T (j Z)).symm
      (matrixCochainEquiv A Y Z c' (mixedParityEquiv D T (j Y)
        ((mixedParityEquiv D T (j Y)).symm
          (matrixCochainEquiv A X Y c (mixedParityEquiv D T (j X) a)))))
  rw [LinearEquiv.apply_symm_apply, matrixCochainEquiv_composition, LinearMap.comp_apply]

/-- The target DG differential evaluates to the two end insertions of the mixed unary map. -/
theorem mixedEvaluateOver_differential (hdegree : V3.CountParity D fR) (X Y : P)
    (c : ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (V3.ownMixedObjects D fR w T j potential hsquare X)
      (V3.ownMixedObjects D fR w T j potential hsquare Y))
    (a : D.Generators T (j X) →₀ R) :
    mixedEvaluateOver D fR w T j potential hsquare X Y
        ((MatrixFactorization.dgCategoryOver (K := k) potential).d _ _ c) a =
      honestMixedDifferential D fR w T (j Y)
          (mixedEvaluateOver D fR w T j potential hsquare X Y c a) +
        mixedEvaluateOver D fR w T j potential hsquare X Y c
          (honestMixedDifferential D fR w T (j X) a) := by
  let A := V3.ownMixedObjects D fR w T j potential hsquare
  let cR : (MatrixFactorization.dgQuiver potential).hom (A X) (A Y) := c
  change (mixedParityEquiv D T (j Y)).symm
      (matrixCochainEquiv A X Y ((MatrixFactorization.dgCategory potential).d _ _ cR)
        (mixedParityEquiv D T (j X) a)) =
    honestMixedDifferential D fR w T (j Y)
      ((mixedParityEquiv D T (j Y)).symm
        (matrixCochainEquiv A X Y cR (mixedParityEquiv D T (j X) a))) +
    (mixedParityEquiv D T (j Y)).symm
      (matrixCochainEquiv A X Y cR
        (mixedParityEquiv D T (j X) (honestMixedDifferential D fR w T (j X) a)))
  apply (mixedParityEquiv D T (j Y)).injective
  rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    honestMixedDifferential,
    mixedParityEquiv_differential D fR w T j potential hsquare hdegree,
    LinearEquiv.apply_symm_apply, honestMixedDifferential,
    mixedParityEquiv_differential D fR w T j potential hsquare hdegree,
    matrixCochainEquiv_differential, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]

end JainFirst.Floer.V4.AlgebraFunctor
