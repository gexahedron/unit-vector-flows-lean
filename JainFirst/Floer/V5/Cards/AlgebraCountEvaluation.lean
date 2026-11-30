module

public import JainFirst.Floer.V5.Cards.AlgebraCountComponents
import all JainFirst.Floer.V4.Cards.Algebra2CountEvaluation
import all JainFirst.Floer.V5.Cards.AlgebraCountComponents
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
# Evaluation of hybrid-compatible count components

Adapted from `JainFirst.Floer.V4.Cards.Algebra2CountEvaluation`.

This adapts the V4 count algebra to an arbitrary finite generator basis. No
Hamiltonian-generator geometry or unit identity is used. The generic V4 positive-equation
constructor and matrix evaluation theorems are reused.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open JainFirst.Floer.V4.AlgebraFunctor

namespace JainFirst.Floer.V5.AlgebraFunctor

set_option allowUnsafeReducibility true in
attribute [local reducible] ParityLinearQuiver.restrictScalars CurvedDuplexDG.quiver
  MatrixFactorization.toModuleDuplex mixedFactorization FloerCountData.cochainQuiver
  ParityLinearQuiver.ofHom ModuleCat.restrictScalars

variable {O P : Type} (H : O → O → Type)
  (degree : ∀ X Y, H X Y → ZMod 2) [∀ X Y, Fintype (H X Y)]
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (counts : FloerCountData R O H) (T : O) (j : P → O)
  (potential : R) (hsquare : ∀ X, MixedScalarSquare H degree counts T (j X) potential)


/-- Separate a free mixed cochain into its two parity components. -/
def mixedParityEquiv (Y : O) : (H T Y →₀ R) ≃ₗ[R]
    (MixedGenerator H degree T Y 0 →₀ R) × (MixedGenerator H degree T Y 1 →₀ R) := by
  let f : (H T Y →₀ R) →ₗ[R]
      (MixedGenerator H degree T Y 0 →₀ R) × (MixedGenerator H degree T Y 1 →₀ R) :=
    (Finsupp.lsubtypeDomain {a | degree T Y a = 0}).prod
      (Finsupp.lsubtypeDomain {a | degree T Y a = 1})
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    ext z
    rcases parity_cases (degree T Y z) with hz | hz
    · exact congrArg (fun v ↦ v.1 ⟨z, hz⟩) h
    · exact congrArg (fun v ↦ v.2 ⟨z, hz⟩) h
  · intro a
    let b : H T Y →₀ R := Finsupp.equivFunOnFinite.symm fun z ↦
      if hz : degree T Y z = 0 then a.1 ⟨z, hz⟩
      else a.2 ⟨z, (parity_cases (degree T Y z)).resolve_left hz⟩
    refine ⟨b, Prod.ext ?_ ?_⟩ <;> ext z
    · change b z.val = a.1 z
      simp [b, z.property]
    · change b z.val = a.2 z
      simp [b, z.property, one_ne_zero]

omit [CharP R 2] in
private theorem mixedParityEquiv_apply_zero (Y : O) (a : H T Y →₀ R)
    (z : MixedGenerator H degree T Y 0) : (mixedParityEquiv (R := R) H degree T Y a).1 z = a z :=
      rfl

omit [CharP R 2] in
private theorem mixedParityEquiv_apply_one (Y : O) (a : H T Y →₀ R)
    (z : MixedGenerator H degree T Y 1) : (mixedParityEquiv (R := R) H degree T Y a).2 z = a z :=
      rfl

omit [CharP R 2] in
private theorem mixedParityEquiv_symm_zero (Y : O)
    (a : (MixedGenerator H degree T Y 0 →₀ R) × (MixedGenerator H degree T Y 1 →₀ R))
    (z : MixedGenerator H degree T Y 0) : (mixedParityEquiv H degree T Y).symm a z = a.1 z := by
  exact congrArg (fun b ↦ b.1 z) ((mixedParityEquiv (R := R) H degree T Y).apply_symm_apply a)

omit [CharP R 2] in
private theorem mixedParityEquiv_symm_one (Y : O)
    (a : (MixedGenerator H degree T Y 0 →₀ R) × (MixedGenerator H degree T Y 1 →₀ R))
    (z : MixedGenerator H degree T Y 1) : (mixedParityEquiv H degree T Y).symm a z = a.2 z := by
  exact congrArg (fun b ↦ b.2 z) ((mixedParityEquiv (R := R) H degree T Y).apply_symm_apply a)

/-- Evaluate a matrix cochain on the free module of all mixed generators. -/
def mixedEvaluate (X Y : P) :
    (MatrixFactorization.dgQuiver potential).hom
      (ownMixedObjects H degree counts T j potential hsquare X)
      (ownMixedObjects H degree counts T j potential hsquare Y) →ₗ[R]
        (H T (j X) →₀ R) →ₗ[R] (H T (j Y) →₀ R) where
  toFun c := (mixedParityEquiv H degree T (j Y)).symm.toLinearMap ∘ₗ
    evaluate (ownMixedObjects H degree counts T j potential hsquare) X Y c ∘ₗ
      (mixedParityEquiv H degree T (j X)).toLinearMap
  map_add' c c' := by simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' r c := by
    simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

omit [CharP R 2] in
private theorem mixedEvaluate_apply (X Y : P)
    (c : (MatrixFactorization.dgQuiver potential).hom
      (ownMixedObjects H degree counts T j potential hsquare X)
      (ownMixedObjects H degree counts T j potential hsquare Y))
    (a : H T (j X) →₀ R) :
    mixedEvaluate H degree counts T j potential hsquare X Y c a =
      (mixedParityEquiv H degree T (j Y)).symm
        (evaluate (ownMixedObjects H degree counts T j potential hsquare) X Y c
          (mixedParityEquiv H degree T (j X) a)) := rfl

/-- Evaluate a scalar-restricted matrix cochain, linearly over the ground field. -/
def mixedEvaluateOver (X Y : P) :
    ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (ownMixedObjects H degree counts T j potential hsquare X)
      (ownMixedObjects H degree counts T j potential hsquare Y) →ₗ[k]
        (H T (j X) →₀ R) →ₗ[R] (H T (j Y) →₀ R) where
  toFun c := mixedEvaluate H degree counts T j potential hsquare X Y c
  map_add' c c' := by
    exact map_add _ _ _
  map_smul' r c := by
    let cR : (MatrixFactorization.dgQuiver potential).hom
        (ownMixedObjects H degree counts T j potential hsquare X)
        (ownMixedObjects H degree counts T j potential hsquare Y) := c
    change mixedEvaluate H degree counts T j potential hsquare X Y
      ((algebraMap k R r) • cR) = r • mixedEvaluate H degree counts T j potential hsquare X Y cR
    rw [map_smul]
    exact IsScalarTower.algebraMap_smul R r _

omit [CharP R 2] in
/-- Evaluation on all mixed cochains detects every one of the four matrix blocks. -/
theorem mixedEvaluate_injective (X Y : P) :
    Function.Injective (mixedEvaluate H degree counts T j potential hsquare X Y) := by
  intro c c' h
  apply (matrixCochainEquiv (ownMixedObjects H degree counts T j potential hsquare) X Y).injective
  apply LinearMap.ext
  intro a
  have he := LinearMap.congr_fun h ((mixedParityEquiv H degree T (j X)).symm a)
  change evaluate _ X Y c a = evaluate _ X Y c' a
  apply (mixedParityEquiv H degree T (j Y)).symm.injective
  change (mixedParityEquiv H degree T (j Y)).symm
      (evaluate _ X Y c (mixedParityEquiv H degree T (j X)
        ((mixedParityEquiv H degree T (j X)).symm a))) =
    (mixedParityEquiv H degree T (j Y)).symm
      (evaluate _ X Y c' (mixedParityEquiv H degree T (j X)
        ((mixedParityEquiv H degree T (j X)).symm a))) at he
  rw [LinearEquiv.apply_symm_apply] at he
  exact he

omit [CharP R 2] in
private theorem mixedParityEquiv_single_zero (Y : O) (a : MixedGenerator H degree T Y 0) :
    mixedParityEquiv (R := R) H degree T Y (Finsupp.single a.val 1) =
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
private theorem mixedParityEquiv_single_one (Y : O) (a : MixedGenerator H degree T Y 1) :
    mixedParityEquiv (R := R) H degree T Y (Finsupp.single a.val 1) =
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

private def mixedOperation {n : ℕ} (X : Fin (n + 1) → P) :
    MultilinearMap (RingHom.id k)
      (fun i : Fin n ↦ H (j (X i.castSucc)) (j (X i.succ)) →₀ k)
      ((H T (j (X 0)) →₀ R) →ₗ[R]
        (H T (j (X (Fin.last n))) →₀ R)) := by
  let Q := FloerCountData.cochainQuiver (R := R) degree
  let m := counts.operations degree
  let g : MultilinearMap (RingHom.id R)
      (fun i : Fin n ↦ H (j (X i.castSucc)) (j (X i.succ)) →₀ R)
      ((H T (j (X 0)) →₀ R) →ₗ[R]
        (H T (j (X (Fin.last n))) →₀ R)) :=
    (CurvedAInfinityCategory.restrictMixedMap (Q := Q) T (j (X 0))
    (j (X (Fin.last n)))).compMultilinearMap
      ((((m.extend (Fin.cons T (j ∘ X))).domDomCongr
        (finRotate (n + 1)).symm).curryRight).compLinearMap
          (fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ))))
  exact (g.restrictScalars k).compLinearMap fun _ ↦ scalarLift

omit [CharP k 2] [CharP R 2] in
private theorem mixedOperation_apply {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)) →₀ k)
    (a : H T (j (X 0)) →₀ R) :
    mixedOperation (k := k) H degree counts T j X x a =
      counts.operations degree (n + 1)
        (Fin.cons T (j ∘ X)) (Fin.cons a (fun i ↦ scalarLift (x i))) := by
  let Q := FloerCountData.cochainQuiver (R := R) degree
  let m := counts.operations degree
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

omit [CharP k 2] [CharP R 2] in
private theorem generatorCochain_evaluate {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)))
    (a : H T (j (X 0))) :
    mixedEvaluateOver (k := k) H degree counts T j potential hsquare (X 0) (X (Fin.last n))
        (generatorCochain (k := k) H degree counts T j potential hsquare X x)
        (Finsupp.single a 1) =
      counts.generatorValue
        (Fin.cons T (j ∘ X)) (Fin.cons a x) := by
  ext z
  rcases parity_cases (degree T (j (X 0)) a) with ha | ha <;>
    rcases parity_cases (degree T (j (X (Fin.last n))) z) with hz | hz
  all_goals
    change (mixedParityEquiv H degree T (j (X (Fin.last n)))).symm
      (evaluate _ _ _ (generatorCochain (k := k) H degree counts T j potential hsquare X x)
        (mixedParityEquiv H degree T (j (X 0)) (Finsupp.single a 1))) z = _
    first
    | rw [mixedParityEquiv_single_zero H degree T _ ⟨a, ha⟩]
    | rw [mixedParityEquiv_single_one H degree T _ ⟨a, ha⟩]
    first
    | rw [mixedParityEquiv_symm_zero H degree T _ _ ⟨z, hz⟩]
    | rw [mixedParityEquiv_symm_one H degree T _ _ ⟨z, hz⟩]
    simp only [generatorCochain, evaluate, LinearMap.mk₂_apply, map_zero, add_zero, zero_add,
      ModuleCat.hom_ofHom]
    erw [countBlock_entry, FloerCountData.generatorValue_apply]
    rfl

omit [CharP k 2] [CharP R 2] in
/-- Every constructed component is the honest mixed operation, on arbitrary cochains. -/
theorem countComponents_evaluate {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)) →₀ k)
    (a : H T (j (X 0)) →₀ R) :
    mixedEvaluateOver (k := k) H degree counts T j potential hsquare (X 0) (X (Fin.last n))
        (countComponents (k := k) H degree counts T j potential hsquare n X x) a =
      counts.operations degree (n + 1)
        (Fin.cons T (j ∘ X)) (Fin.cons a (fun i ↦ scalarLift (x i))) := by
  let ev := mixedEvaluateOver (k := k) H degree counts T j potential hsquare (X 0) (X (Fin.last n))
  have h : ev.compMultilinearMap
      (countComponents (k := k) H degree counts T j potential hsquare n X) =
      mixedOperation (k := k) H degree counts T j X := by
    apply Module.Basis.ext_multilinear (fun _ ↦ Finsupp.basisSingleOne)
    intro y
    simp only [LinearMap.compMultilinearMap_apply, Finsupp.coe_basisSingleOne]
    erw [countComponents_on_generators]
    apply Finsupp.basisSingleOne.ext
    intro b
    change mixedEvaluateOver H degree counts T j potential hsquare (X 0) (X (Fin.last n))
      (generatorCochain (k := k) H degree counts T j potential hsquare X y)
        (Finsupp.single b 1) = _
    erw [generatorCochain_evaluate, mixedOperation_apply]
    simp only [scalarLift_single, Finsupp.coe_basisSingleOne]
    let path : Fin (n + 2) → O := Fin.cons T (j ∘ X)
    let z : ∀ i : Fin (n + 1), H (path i.castSucc) (path i.succ) :=
      Fin.cons (α := fun i ↦ H (path i.castSucc) (path i.succ)) b y
    have he : (Fin.cons (Finsupp.single b (1 : R)) (fun i ↦ Finsupp.single (y i) 1)) =
        fun i : Fin (n + 1) ↦ Finsupp.single (z i) 1 := by
      funext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    change counts.generatorValue path z = _
    exact (counts.operations_on_generators degree path z).symm.trans
      (congrArg (counts.operations degree (n + 1) path) he.symm)
  exact (LinearMap.congr_fun (DFunLike.congr_fun h x) a).trans
    (mixedOperation_apply H degree counts T j X x a)

end JainFirst.Floer.V5.AlgebraFunctor
