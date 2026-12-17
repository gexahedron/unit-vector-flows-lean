module

public import JainFirst.Floer.V4.Cards.AlgebraFunctorCounts
public import JainFirst.Floer.V4.Cards.AlgebraFunctorMatrices
public import JainFirst.Floer.V4.Cards.AlgebraFunctorHonest
import all JainFirst.Floer.V4.Cards.AlgebraFunctorCounts
import all JainFirst.Floer.V4.Cards.AlgebraFunctorMatrices
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.FloerCountData
import all JainFirst.ParityDGCategory
import all JainFirst.CurvedAInfinity
import all JainFirst.MatrixFactorizationDG
import all JainFirst.MatrixFactorization
import all JainFirst.LocalizedMirrorObjects
import all Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import all Mathlib.Data.Finsupp.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Evaluating the actual count matrices on mixed cochains

The parity decomposition identifies the total module of each actual mixed matrix
factorization with the free module on all mixed chords. Under this identification the
constructed components are the honest operations with a mixed input prepended.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4.AlgebraFunctor

set_option allowUnsafeReducibility true in
attribute [local reducible] ParityLinearQuiver.restrictScalars CurvedDuplexDG.quiver
  MatrixFactorization.toModuleDuplex V3.mixedFactorization FloerCountData.cochainQuiver
  ParityLinearQuiver.ofHom ModuleCat.restrictScalars

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)] (fR : V3.PositiveRigidFiniteness D)
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T : O) (j : P → O)
  (potential : R) (hsquare : ∀ X, V3.MixedScalarSquare D fR w T (j X) potential)

/-- Separate a free mixed cochain into its two parity components. -/
def mixedParityEquiv (Y : O) : (D.Generators T Y →₀ R) ≃ₗ[R]
    (V3.MixedGenerator D T Y 0 →₀ R) × (V3.MixedGenerator D T Y 1 →₀ R) := by
  let f : (D.Generators T Y →₀ R) →ₗ[R]
      (V3.MixedGenerator D T Y 0 →₀ R) × (V3.MixedGenerator D T Y 1 →₀ R) :=
    (Finsupp.lsubtypeDomain {a | D.degree T Y a = 0}).prod
      (Finsupp.lsubtypeDomain {a | D.degree T Y a = 1})
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    ext z
    rcases parity_cases (D.degree T Y z) with hz | hz
    · exact congrArg (fun v ↦ v.1 ⟨z, hz⟩) h
    · exact congrArg (fun v ↦ v.2 ⟨z, hz⟩) h
  · intro a
    let b : D.Generators T Y →₀ R := Finsupp.equivFunOnFinite.symm fun z ↦
      if hz : D.degree T Y z = 0 then a.1 ⟨z, hz⟩
      else a.2 ⟨z, (parity_cases (D.degree T Y z)).resolve_left hz⟩
    refine ⟨b, Prod.ext ?_ ?_⟩ <;> ext z
    · change b z.val = a.1 z
      simp [b, z.property]
    · change b z.val = a.2 z
      simp [b, z.property, one_ne_zero]

omit [CharP R 2] in
private theorem mixedParityEquiv_apply_zero (Y : O) (a : D.Generators T Y →₀ R)
    (z : V3.MixedGenerator D T Y 0) : (mixedParityEquiv (R := R) D T Y a).1 z = a z := rfl

omit [CharP R 2] in
private theorem mixedParityEquiv_apply_one (Y : O) (a : D.Generators T Y →₀ R)
    (z : V3.MixedGenerator D T Y 1) : (mixedParityEquiv (R := R) D T Y a).2 z = a z := rfl

omit [CharP R 2] in
private theorem mixedParityEquiv_symm_zero (Y : O)
    (a : (V3.MixedGenerator D T Y 0 →₀ R) × (V3.MixedGenerator D T Y 1 →₀ R))
    (z : V3.MixedGenerator D T Y 0) : (mixedParityEquiv D T Y).symm a z = a.1 z := by
  exact congrArg (fun b ↦ b.1 z) ((mixedParityEquiv (R := R) D T Y).apply_symm_apply a)

omit [CharP R 2] in
private theorem mixedParityEquiv_symm_one (Y : O)
    (a : (V3.MixedGenerator D T Y 0 →₀ R) × (V3.MixedGenerator D T Y 1 →₀ R))
    (z : V3.MixedGenerator D T Y 1) : (mixedParityEquiv D T Y).symm a z = a.2 z := by
  exact congrArg (fun b ↦ b.2 z) ((mixedParityEquiv (R := R) D T Y).apply_symm_apply a)

/-- Evaluate a matrix cochain on the free module of all mixed chords. -/
def mixedEvaluate (X Y : P) :
    (MatrixFactorization.dgQuiver potential).hom
      (V3.ownMixedObjects D fR w T j potential hsquare X)
      (V3.ownMixedObjects D fR w T j potential hsquare Y) →ₗ[R]
        (D.Generators T (j X) →₀ R) →ₗ[R] (D.Generators T (j Y) →₀ R) where
  toFun c := (mixedParityEquiv D T (j Y)).symm.toLinearMap ∘ₗ
    evaluate (V3.ownMixedObjects D fR w T j potential hsquare) X Y c ∘ₗ
      (mixedParityEquiv D T (j X)).toLinearMap
  map_add' c c' := by simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' r c := by
    simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

private theorem mixedEvaluate_apply (X Y : P)
    (c : (MatrixFactorization.dgQuiver potential).hom
      (V3.ownMixedObjects D fR w T j potential hsquare X)
      (V3.ownMixedObjects D fR w T j potential hsquare Y))
    (a : D.Generators T (j X) →₀ R) :
    mixedEvaluate D fR w T j potential hsquare X Y c a =
      (mixedParityEquiv D T (j Y)).symm
        (evaluate (V3.ownMixedObjects D fR w T j potential hsquare) X Y c
          (mixedParityEquiv D T (j X) a)) := rfl

/-- Evaluate a scalar-restricted matrix cochain, linearly over the ground field. -/
def mixedEvaluateOver (X Y : P) :
    ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (V3.ownMixedObjects D fR w T j potential hsquare X)
      (V3.ownMixedObjects D fR w T j potential hsquare Y) →ₗ[k]
        (D.Generators T (j X) →₀ R) →ₗ[R] (D.Generators T (j Y) →₀ R) where
  toFun c := mixedEvaluate D fR w T j potential hsquare X Y c
  map_add' c c' := by
    exact map_add _ _ _
  map_smul' r c := by
    let cR : (MatrixFactorization.dgQuiver potential).hom
        (V3.ownMixedObjects D fR w T j potential hsquare X)
        (V3.ownMixedObjects D fR w T j potential hsquare Y) := c
    change mixedEvaluate D fR w T j potential hsquare X Y
      ((algebraMap k R r) • cR) = r • mixedEvaluate D fR w T j potential hsquare X Y cR
    rw [map_smul]
    exact IsScalarTower.algebraMap_smul R r _

/-- Evaluation on all mixed cochains detects every one of the four matrix blocks. -/
theorem mixedEvaluate_injective (X Y : P) :
    Function.Injective (mixedEvaluate D fR w T j potential hsquare X Y) := by
  intro c c' h
  apply (matrixCochainEquiv (V3.ownMixedObjects D fR w T j potential hsquare) X Y).injective
  apply LinearMap.ext
  intro a
  have he := LinearMap.congr_fun h ((mixedParityEquiv D T (j X)).symm a)
  change evaluate _ X Y c a = evaluate _ X Y c' a
  apply (mixedParityEquiv D T (j Y)).symm.injective
  change (mixedParityEquiv D T (j Y)).symm
      (evaluate _ X Y c (mixedParityEquiv D T (j X)
        ((mixedParityEquiv D T (j X)).symm a))) =
    (mixedParityEquiv D T (j Y)).symm
      (evaluate _ X Y c' (mixedParityEquiv D T (j X)
        ((mixedParityEquiv D T (j X)).symm a))) at he
  rw [LinearEquiv.apply_symm_apply] at he
  exact he

omit [CharP R 2] in
private theorem mixedParityEquiv_single_zero (Y : O) (a : V3.MixedGenerator D T Y 0) :
    mixedParityEquiv (R := R) D T Y (Finsupp.single a.val 1) =
      (Finsupp.single a 1, 0) := by
  refine Prod.ext ?_ ?_ <;> ext z
  · change Finsupp.single a.val (1 : R) z.val = Finsupp.single a 1 z
    simp only [Finsupp.single_apply, Subtype.ext_iff]
  · change Finsupp.single a.val (1 : R) z.val = 0
    have h : a.val ≠ z.val := by
      intro h
      have he := a.property
      rw [h, z.property] at he
      exact one_ne_zero he
    simp [h]

omit [CharP R 2] in
private theorem mixedParityEquiv_single_one (Y : O) (a : V3.MixedGenerator D T Y 1) :
    mixedParityEquiv (R := R) D T Y (Finsupp.single a.val 1) =
      (0, Finsupp.single a 1) := by
  refine Prod.ext ?_ ?_ <;> ext z
  · change Finsupp.single a.val (1 : R) z.val = 0
    have h : a.val ≠ z.val := by
      intro h
      have he := a.property
      rw [h, z.property] at he
      exact zero_ne_one he
    simp [h]
  · change Finsupp.single a.val (1 : R) z.val = Finsupp.single a 1 z
    simp only [Finsupp.single_apply, Subtype.ext_iff]

/-- Extend the ground-field coefficients of a chord cochain to the target ring. -/
def scalarLift {G : Type*} : (G →₀ k) →ₗ[k] (G →₀ R) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap k R)

omit [CharP k 2] [CharP R 2] in
private theorem scalarLift_single {G : Type*} (a : G) :
    scalarLift (k := k) (R := R) (Finsupp.single a 1) = Finsupp.single a 1 := by
  simp [scalarLift, Finsupp.mapRange.linearMap, Finsupp.mapRange_single]

private def mixedOperation {n : ℕ} (X : Fin (n + 1) → P) :
    MultilinearMap (RingHom.id k)
      (fun i : Fin n ↦ D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ k)
      ((D.Generators T (j (X 0)) →₀ R) →ₗ[R]
        (D.Generators T (j (X (Fin.last n))) →₀ R)) := by
  let Q := FloerCountData.cochainQuiver (R := R) D.degree
  let m := (V3.ringMonotoneCounts D fR w).operations D.degree
  let g : MultilinearMap (RingHom.id R)
      (fun i : Fin n ↦ D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ R)
      ((D.Generators T (j (X 0)) →₀ R) →ₗ[R]
        (D.Generators T (j (X (Fin.last n))) →₀ R)) :=
    (CurvedAInfinityCategory.restrictMixedMap (Q := Q) T (j (X 0))
    (j (X (Fin.last n)))).compMultilinearMap
      ((((m.extend (Fin.cons T (j ∘ X))).domDomCongr
        (finRotate (n + 1)).symm).curryRight).compLinearMap
          (fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ))))
  exact (g.restrictScalars k).compLinearMap fun _ ↦ scalarLift

omit [CharP k 2] in
private theorem mixedOperation_apply {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ k)
    (a : D.Generators T (j (X 0)) →₀ R) :
    mixedOperation (k := k) D fR w T j X x a =
      (V3.ringMonotoneCounts D fR w).operations D.degree (n + 1)
        (Fin.cons T (j ∘ X)) (Fin.cons a (fun i ↦ scalarLift (x i))) := by
  let Q := FloerCountData.cochainQuiver (R := R) D.degree
  let m := (V3.ringMonotoneCounts D fR w).operations D.degree
  change Q.π T (j (X (Fin.last n)))
    ((((m.extend (Fin.cons T (j ∘ X))).domDomCongr
      (finRotate (n + 1)).symm).curryRight)
        (fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (scalarLift (x i)))
        (Q.ι T (j (X 0)) a)) = _
  rw [MultilinearMap.curryRight_apply, MultilinearMap.domDomCongr_apply,
    Fin.snoc_eq_cons_rotate]
  simp only [Equiv.apply_symm_apply]
  rw [ParityLinearQuiver.Operations.extend_apply]
  change Q.π T (j (X (Fin.last n))) (Q.ι T (j (X (Fin.last n))) _) = _
  rw [Q.π_ι]
  congr 1
  funext i
  refine Fin.cases ?_ (fun t ↦ ?_) i <;> exact ParityLinearQuiver.π_ι _ _ _ _

omit [CharP k 2] in
private theorem generatorCochain_evaluate {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)))
    (a : D.Generators T (j (X 0))) :
    mixedEvaluateOver (k := k) D fR w T j potential hsquare (X 0) (X (Fin.last n))
        (generatorCochain (k := k) D fR w T j potential hsquare X x)
        (Finsupp.single a 1) =
      (V3.ringMonotoneCounts D fR w).generatorValue
        (Fin.cons T (j ∘ X)) (Fin.cons a x) := by
  ext z
  rcases parity_cases (D.degree T (j (X 0)) a) with ha | ha <;>
    rcases parity_cases (D.degree T (j (X (Fin.last n))) z) with hz | hz
  all_goals
    change (mixedParityEquiv D T (j (X (Fin.last n)))).symm
      (evaluate _ _ _ (generatorCochain (k := k) D fR w T j potential hsquare X x)
        (mixedParityEquiv D T (j (X 0)) (Finsupp.single a 1))) z = _
    first
    | rw [mixedParityEquiv_single_zero D T _ ⟨a, ha⟩]
    | rw [mixedParityEquiv_single_one D T _ ⟨a, ha⟩]
    first
    | rw [mixedParityEquiv_symm_zero D T _ _ ⟨z, hz⟩]
    | rw [mixedParityEquiv_symm_one D T _ _ ⟨z, hz⟩]
    simp only [generatorCochain, evaluate, LinearMap.mk₂_apply, map_zero, add_zero, zero_add,
      ModuleCat.hom_ofHom]
    erw [countBlock_entry, FloerCountData.generatorValue_apply]
    rfl

omit [CharP k 2] in
/-- Every constructed component is the honest mixed operation, on arbitrary cochains. -/
theorem countComponents_evaluate {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ k)
    (a : D.Generators T (j (X 0)) →₀ R) :
    mixedEvaluateOver (k := k) D fR w T j potential hsquare (X 0) (X (Fin.last n))
        (countComponents (k := k) D fR w T j potential hsquare n X x) a =
      (V3.ringMonotoneCounts D fR w).operations D.degree (n + 1)
        (Fin.cons T (j ∘ X)) (Fin.cons a (fun i ↦ scalarLift (x i))) := by
  let ev := mixedEvaluateOver (k := k) D fR w T j potential hsquare (X 0) (X (Fin.last n))
  have h : ev.compMultilinearMap
      (countComponents (k := k) D fR w T j potential hsquare n X) =
      mixedOperation (k := k) D fR w T j X := by
    apply Module.Basis.ext_multilinear (fun _ ↦ Finsupp.basisSingleOne)
    intro y
    simp only [LinearMap.compMultilinearMap_apply, Finsupp.coe_basisSingleOne]
    erw [countComponents_on_generators]
    apply Finsupp.basisSingleOne.ext
    intro b
    change mixedEvaluateOver D fR w T j potential hsquare (X 0) (X (Fin.last n))
      (generatorCochain (k := k) D fR w T j potential hsquare X y)
        (Finsupp.single b 1) = _
    erw [generatorCochain_evaluate, mixedOperation_apply]
    simp only [scalarLift_single, Finsupp.coe_basisSingleOne]
    let path : Fin (n + 2) → O := Fin.cons T (j ∘ X)
    let z : ∀ i : Fin (n + 1), D.Generators (path i.castSucc) (path i.succ) :=
      Fin.cons (α := fun i ↦ D.Generators (path i.castSucc) (path i.succ)) b y
    have he : (Fin.cons (Finsupp.single b (1 : R)) (fun i ↦ Finsupp.single (y i) 1)) =
        fun i : Fin (n + 1) ↦ Finsupp.single (z i) 1 := by
      funext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    change (V3.ringMonotoneCounts D fR w).generatorValue path z = _
    exact ((V3.ringMonotoneCounts D fR w).operations_on_generators D.degree path z).symm.trans
      (congrArg ((V3.ringMonotoneCounts D fR w).operations D.degree (n + 1) path) he.symm)
  exact (LinearMap.congr_fun (DFunLike.congr_fun h x) a).trans
    (mixedOperation_apply D fR w T j X x a)

end JainFirst.Floer.V4.AlgebraFunctor
