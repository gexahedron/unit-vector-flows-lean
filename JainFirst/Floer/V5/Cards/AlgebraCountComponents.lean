module

public import JainFirst.Floer.V5.Cards.AlgebraCountBasis
import all JainFirst.Floer.V5.Cards.AlgebraCountBasis

import all JainFirst.Floer.V4.Cards.AlgebraFunctorEquations
import all JainFirst.Floer.V4.CountFunctor
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.MatrixFactorizationDG
import all JainFirst.MatrixFactorization
import all JainFirst.ParityDGCategory
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.FloerCountData

/-!
# Four count blocks on an arbitrary finite basis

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

variable {O P : Type} (H : O → O → Type)
  (degree : ∀ X Y, H X Y → ZMod 2) [∀ X Y, Fintype (H X Y)]
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (counts : FloerCountData R O H) (T : O) (j : P → O)
  (potential : R) (hsquare : ∀ X, MixedScalarSquare H degree counts T (j X) potential)


private def countBlock {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ))) (p q : ZMod 2) :
    (MixedGenerator H degree T (j (X 0)) p →₀ R) →ₗ[R]
      (MixedGenerator H degree T (j (X (Fin.last n))) q →₀ R) :=
  Finsupp.linearCombination R fun a ↦
    ∑ z : MixedGenerator H degree T (j (X (Fin.last n))) q,
      mixedPolygonCoefficient H counts T j X x a.val z.val • Finsupp.single z 1

omit [CharP R 2] in
private theorem countBlock_entry {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ))) (p q : ZMod 2)
    (a : MixedGenerator H degree T (j (X 0)) p)
    (z : MixedGenerator H degree T (j (X (Fin.last n))) q) :
    countBlock H degree counts T j X x p q (Finsupp.single a 1) z =
      mixedPolygonCoefficient H counts T j X x a.val z.val := by
  classical
  simp [countBlock, Finsupp.linearCombination_single, Finset.sum_apply', Finsupp.single_apply]

private def generatorCochain {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ))) :
    ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (ownMixedObjects H degree counts T j potential hsquare (X 0))
      (ownMixedObjects H degree counts T j potential hsquare (X (Fin.last n))) :=
  ((ModuleCat.ofHom (countBlock H degree counts T j X x 0 0),
      ModuleCat.ofHom (countBlock H degree counts T j X x 1 1)),
    (ModuleCat.ofHom (countBlock H degree counts T j X x 0 1),
      ModuleCat.ofHom (countBlock H degree counts T j X x 1 0)))

/-- The multilinear components whose four blocks are the actual mixed polygon counts.
The nullary component is unused by `ParityFunctor`. -/
def countComponents : FunctorComponents (Q := sourceQuiver H degree k j)
    (Q' := (MatrixFactorization.dgQuiver potential).restrictScalars (K := k))
    (ownMixedObjects H degree counts T j potential hsquare) :=
  fun n X ↦ ∑ x : (∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ))),
    ((LinearMap.id : k →ₗ[k] k).smulRight
      (generatorCochain (k := k) H degree counts T j potential hsquare X x)).compMultilinearMap
        ((MultilinearMap.mkPiRing k (Fin n) 1).compLinearMap fun i ↦ Finsupp.lapply (x i))

omit [CharP k 2] [CharP R 2] in
private theorem countComponents_apply {n : ℕ} (X : Fin (n + 1) → P)
    (a : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)) →₀ k) :
    countComponents (k := k) H degree counts T j potential hsquare n X a =
      ∑ x : (∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ))),
        (∏ i, a i (x i)) • generatorCochain (k := k) H degree counts T j potential hsquare X x := by
  rw [countComponents, sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ((∏ i, a i (x i)) * 1) •
    generatorCochain (k := k) H degree counts T j potential hsquare X x = _
  rw [mul_one]

omit [CharP k 2] [CharP R 2] in
private theorem countComponents_on_generators {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ))) :
    countComponents (k := k) H degree counts T j potential hsquare n X (fun i ↦ Finsupp.single (x
      i) 1) =
      generatorCochain (k := k) H degree counts T j potential hsquare X x := by
  classical
  rw [countComponents_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_smul]
  · simp

omit [∀ X Y, Fintype (H X Y)] [CharP R 2] in
private theorem coefficient_degree (hdegree : counts.RespectsParity degree) {n : ℕ}
    (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)))
    (a : H T (j (X 0))) (z : H T (j (X (Fin.last n))))
    (h : mixedPolygonCoefficient H counts T j X x a z ≠ 0) :
    degree T (j (X (Fin.last n))) z = degree T (j (X 0)) a +
      (∑ i, degree (j (X i.castSucc)) (j (X i.succ)) (x i)) + (1 - n : ZMod 2) := by
  let Y : Fin (n + 2) → O := Fin.cons T (j ∘ X)
  let y : ∀ i : Fin (n + 1), H (Y i.castSucc) (Y i.succ) := Fin.cons a x
  have hc := hdegree (n + 1) Y y z h
  have hs : (∑ i : Fin (n + 1), degree (Y i.castSucc) (Y i.succ) (y i)) =
      degree T (j (X 0)) a +
        ∑ i, degree (j (X i.castSucc)) (j (X i.succ)) (x i) := by
    rw [Fin.sum_univ_succ]
    rfl
  rw [hs] at hc
  calc
    _ = (degree T (j (X 0)) a +
        ∑ i, degree (j (X i.castSucc)) (j (X i.succ)) (x i)) +
          (2 - ((n + 1 : ℕ) : ZMod 2)) := hc
    _ = _ := by push_cast; ring

omit [CharP R 2] in
private theorem countBlock_zero (hdegree : counts.RespectsParity degree) {n : ℕ}
    (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ))) (p q : ZMod 2)
    (hpq : q ≠ p + (∑ i, degree (j (X i.castSucc)) (j (X i.succ)) (x i)) +
      (1 - n : ZMod 2)) : countBlock H degree counts T j X x p q = 0 := by
  classical
  apply Finsupp.lhom_ext'
  intro a
  ext z
  change countBlock H degree counts T j X x p q (Finsupp.single a 1) z = 0
  rw [countBlock_entry]
  by_contra h
  exact hpq (by simpa only [a.property, z.property] using
    coefficient_degree H degree counts T j hdegree X x a.val z.val h)

omit [CharP k 2] [CharP R 2] in
private theorem generatorCochain_degree (hdegree : counts.RespectsParity degree) {n : ℕ}
    (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ))) :
    generatorCochain (k := k) H degree counts T j potential hsquare X x ∈
      (((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).grading
        (ownMixedObjects H degree counts T j potential hsquare (X 0))
        (ownMixedObjects H degree counts T j potential hsquare (X (Fin.last n)))).piece
          ((∑ i, degree (j (X i.castSucc)) (j (X i.succ)) (x i)) +
            (1 - n : ZMod 2)) := by
  let r : ZMod 2 := (∑ i, degree (j (X i.castSucc)) (j (X i.succ)) (x i)) +
    (1 - n : ZMod 2)
  change generatorCochain (k := k) H degree counts T j potential hsquare X x ∈ (pairGrading R _
    _).piece r
  rcases parity_cases r with hr | hr
  · rw [hr, pairGrading_zero]
    apply Prod.ext <;> apply ModuleCat.hom_ext
    · exact countBlock_zero H degree counts T j hdegree X x 0 1 (by
        intro h
        have : (1 : ZMod 2) = r := by simpa only [r, zero_add] using h
        rw [hr] at this
        exact one_ne_zero this)
    · exact countBlock_zero H degree counts T j hdegree X x 1 0 (by
        intro h
        have : (0 : ZMod 2) = 1 + r := by simpa only [r, add_assoc] using h
        rw [hr, add_zero] at this
        exact zero_ne_one this)
  · rw [hr, pairGrading_one]
    apply Prod.ext <;> apply ModuleCat.hom_ext
    · exact countBlock_zero H degree counts T j hdegree X x 0 0 (by
        intro h
        have : (0 : ZMod 2) = r := by simpa only [r, zero_add] using h
        rw [hr] at this
        exact zero_ne_one this)
    · exact countBlock_zero H degree counts T j hdegree X x 1 1 (by
        intro h
        have : (1 : ZMod 2) = 1 + r := by simpa only [r, add_assoc] using h
        rw [hr, show (1 + 1 : ZMod 2) = 0 by decide] at this
        exact one_ne_zero this)

omit [CharP k 2] [CharP R 2] in
/-- Count parity proves the degree of all constructed components on arbitrary cochains. -/
theorem countComponents_degree (hdegree : counts.RespectsParity degree) {n : ℕ}
    (X : Fin (n + 1) → P) (p : Fin n → ZMod 2)
    (a : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)) →₀ k)
    (ha : ∀ i, a i ∈ (FloerCountData.freeGrading k
      (degree (j (X i.castSucc)) (j (X i.succ)))).piece (p i)) :
    countComponents (k := k) H degree counts T j potential hsquare n X a ∈
      (((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).grading
        (ownMixedObjects H degree counts T j potential hsquare (X 0))
        (ownMixedObjects H degree counts T j potential hsquare (X (Fin.last n)))).piece
          ((∑ i, p i) + (1 - n : ZMod 2)) := by
  classical
  rw [countComponents_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  by_cases hx : (∏ i, a i (x i)) = 0
  · simp only [hx, zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  have hd (i : Fin n) : degree (j (X i.castSucc)) (j (X i.succ)) (x i) = p i := by
    apply ((Finsupp.mem_supported k (a i)).mp (ha i))
    apply Finsupp.mem_support_iff.mpr
    exact fun hi ↦ hx (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  simpa only [hd] using generatorCochain_degree H degree counts T j potential hsquare hdegree X x

/-- The remaining source/target equation for the constructed count components.
This predicate is an explicit algebraic hypothesis, not a proved consequence of the
mixed equation in this file. -/
@[expose]
def CountComponentEquations (C : AInfinityCategory (sourceQuiver H degree k j)) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)) →₀ k),
    let Q := sourceQuiver H degree k j
    let a := fun i : Fin n ↦ Q.ι (X i.castSucc) (X i.succ) (x i)
    let g := countComponents (k := k) H degree counts T j potential hsquare
    g.sourceSum C X a = g.targetSum
      (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity X a

/-- The actual count components define a functor once their positive equations are proved.
The equation hypothesis is retained explicitly; the degree law is proved from count parity. -/
@[expose]
def countFunctorOfPositiveEquations (C : AInfinityCategory (sourceQuiver H degree k j))
    (hdegree : counts.RespectsParity degree)
    (heq : CountComponentEquations H degree counts T j potential hsquare C) :
    C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity :=
  functorOfPositiveEquations C _ (countComponents (k := k) H degree counts T j potential hsquare)
    (fun _ X p x hx ↦ countComponents_degree H degree counts T j potential hsquare hdegree X p x hx)
    heq

/-- The constructed functor has precisely the required four blocks in every positive arity. -/
theorem countFunctor_ownCountComponents (C : AInfinityCategory (sourceQuiver H degree k j))
    (hdegree : counts.RespectsParity degree)
    (heq : CountComponentEquations H degree counts T j potential hsquare C) :
    OwnCountComponents H degree counts T j potential hsquare C
      (countFunctorOfPositiveEquations H degree counts T j potential hsquare C hdegree heq)
      (fun _ ↦ rfl) := by
  intro n _ X x
  have hc : ownCountCochain H degree counts T j potential hsquare C
      (countFunctorOfPositiveEquations H degree counts T j potential hsquare C hdegree heq)
      (fun _ ↦ rfl) X x = generatorCochain (k := k) H degree counts T j potential hsquare X x := by
    exact countComponents_on_generators H degree counts T j potential hsquare X x
  dsimp only
  rw [hc]
  exact ⟨countBlock_entry H degree counts T j X x 0 0,
    countBlock_entry H degree counts T j X x 1 1,
    countBlock_entry H degree counts T j X x 0 1,
    countBlock_entry H degree counts T j X x 1 0⟩

/-- Assemble the V4 own-count card with the actual objects and components.
The honest mixed equation and the component equation remain separate explicit hypotheses. -/
theorem exists_ownCountFunctor_of_componentEquations
    (C : AInfinityCategory (sourceQuiver H degree k j)) (hdegree : counts.RespectsParity degree)
    (hpositive : MixedPositiveStasheff H degree counts T j)
    (heq : CountComponentEquations H degree counts T j potential hsquare C) :
    ∃ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity)
      (hobj : ∀ X, F.obj X = ownMixedObjects H degree counts T j potential hsquare X),
      OwnCountFunctor H degree counts T j potential hsquare C F hobj :=
  ⟨countFunctorOfPositiveEquations H degree counts T j potential hsquare C hdegree heq,
    fun _ ↦ rfl, countFunctor_ownCountComponents H degree counts T j potential hsquare C hdegree
      heq,
    hpositive⟩

end JainFirst.Floer.V5.AlgebraFunctor
