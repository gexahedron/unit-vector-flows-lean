module

public import JainFirst.Floer.V4.Cards.AlgebraFunctorEquations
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
# The actual mixed-count components

All four matrix blocks in every arity are constructed from the positive polygon
coefficients. The parity constraint on the counts proves the degree law. The constructor
at the end retains the positive functor equation as an explicit hypothesis; the maps and
their basis entries are constructed here, rather than assumed as part of a functor.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V4.AlgebraFunctor

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)] (fR : V3.PositiveRigidFiniteness D)
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T : O) (j : P → O)
  (potential : R) (hsquare : ∀ X, V3.MixedScalarSquare D fR w T (j X) potential)

private def countBlock {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))) (p q : ZMod 2) :
    (V3.MixedGenerator D T (j (X 0)) p →₀ R) →ₗ[R]
      (V3.MixedGenerator D T (j (X (Fin.last n))) q →₀ R) :=
  Finsupp.linearCombination R fun a ↦
    ∑ z : V3.MixedGenerator D T (j (X (Fin.last n))) q,
      V3.mixedPolygonCoefficient D fR w T j X x a.val z.val • Finsupp.single z 1

private theorem countBlock_entry {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))) (p q : ZMod 2)
    (a : V3.MixedGenerator D T (j (X 0)) p)
    (z : V3.MixedGenerator D T (j (X (Fin.last n))) q) :
    countBlock D fR w T j X x p q (Finsupp.single a 1) z =
      V3.mixedPolygonCoefficient D fR w T j X x a.val z.val := by
  classical
  simp [countBlock, Finsupp.linearCombination_single, Finset.sum_apply', Finsupp.single_apply]

private def generatorCochain {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))) :
    ((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).hom
      (V3.ownMixedObjects D fR w T j potential hsquare (X 0))
      (V3.ownMixedObjects D fR w T j potential hsquare (X (Fin.last n))) :=
  ((ModuleCat.ofHom (countBlock D fR w T j X x 0 0),
      ModuleCat.ofHom (countBlock D fR w T j X x 1 1)),
    (ModuleCat.ofHom (countBlock D fR w T j X x 0 1),
      ModuleCat.ofHom (countBlock D fR w T j X x 1 0)))

/-- The multilinear components whose four blocks are the actual mixed polygon counts.
The nullary component is unused by `ParityFunctor`. -/
def countComponents : FunctorComponents (Q := V3.sourceQuiver D k j)
    (Q' := (MatrixFactorization.dgQuiver potential).restrictScalars (K := k))
    (V3.ownMixedObjects D fR w T j potential hsquare) :=
  fun n X ↦ ∑ x : (∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))),
    ((LinearMap.id : k →ₗ[k] k).smulRight
      (generatorCochain (k := k) D fR w T j potential hsquare X x)).compMultilinearMap
        ((MultilinearMap.mkPiRing k (Fin n) 1).compLinearMap fun i ↦ Finsupp.lapply (x i))

omit [CharP k 2] in
private theorem countComponents_apply {n : ℕ} (X : Fin (n + 1) → P)
    (a : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ k) :
    countComponents (k := k) D fR w T j potential hsquare n X a =
      ∑ x : (∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))),
        (∏ i, a i (x i)) • generatorCochain (k := k) D fR w T j potential hsquare X x := by
  rw [countComponents, sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ((∏ i, a i (x i)) * 1) •
    generatorCochain (k := k) D fR w T j potential hsquare X x = _
  rw [mul_one]

omit [CharP k 2] in
private theorem countComponents_on_generators {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))) :
    countComponents (k := k) D fR w T j potential hsquare n X (fun i ↦ Finsupp.single (x i) 1) =
      generatorCochain (k := k) D fR w T j potential hsquare X x := by
  classical
  rw [countComponents_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_smul]
  · simp

omit [∀ X Y, Fintype (D.Generators X Y)] in
private theorem coefficient_degree (hdegree : V3.CountParity D fR) {n : ℕ}
    (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)))
    (a : D.Generators T (j (X 0))) (z : D.Generators T (j (X (Fin.last n))))
    (h : V3.mixedPolygonCoefficient D fR w T j X x a z ≠ 0) :
    D.degree T (j (X (Fin.last n))) z = D.degree T (j (X 0)) a +
      (∑ i, D.degree (j (X i.castSucc)) (j (X i.succ)) (x i)) + (1 - n : ZMod 2) := by
  let Y : Fin (n + 2) → O := Fin.cons T (j ∘ X)
  let y : ∀ i : Fin (n + 1), D.Generators (Y i.castSucc) (Y i.succ) := Fin.cons a x
  have hc := hdegree (n + 1) Y y z (by
    intro hz
    apply h
    change (V3.positiveClassCounts D fR).coeff (n + 1) (Fin.cons T (j ∘ X))
      (Fin.cons a x) z = 0 at hz
    change V3.ringWeightSpecialization w
      ((V3.positiveClassCounts D fR).coeff (n + 1) (Fin.cons T (j ∘ X))
        (Fin.cons a x) z) = 0
    rw [hz, map_zero])
  have hs : (∑ i : Fin (n + 1), D.degree (Y i.castSucc) (Y i.succ) (y i)) =
      D.degree T (j (X 0)) a +
        ∑ i, D.degree (j (X i.castSucc)) (j (X i.succ)) (x i) := by
    rw [Fin.sum_univ_succ]
    rfl
  rw [hs] at hc
  calc
    _ = (D.degree T (j (X 0)) a +
        ∑ i, D.degree (j (X i.castSucc)) (j (X i.succ)) (x i)) +
          (2 - ((n + 1 : ℕ) : ZMod 2)) := hc
    _ = _ := by push_cast; ring

private theorem countBlock_zero (hdegree : V3.CountParity D fR) {n : ℕ}
    (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))) (p q : ZMod 2)
    (hpq : q ≠ p + (∑ i, D.degree (j (X i.castSucc)) (j (X i.succ)) (x i)) +
      (1 - n : ZMod 2)) : countBlock D fR w T j X x p q = 0 := by
  classical
  apply Finsupp.lhom_ext'
  intro a
  ext z
  change countBlock D fR w T j X x p q (Finsupp.single a 1) z = 0
  rw [countBlock_entry]
  by_contra h
  exact hpq (by simpa only [a.property, z.property] using
    coefficient_degree D fR w T j hdegree X x a.val z.val h)

omit [CharP k 2] in
private theorem generatorCochain_degree (hdegree : V3.CountParity D fR) {n : ℕ}
    (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))) :
    generatorCochain (k := k) D fR w T j potential hsquare X x ∈
      (((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).grading
        (V3.ownMixedObjects D fR w T j potential hsquare (X 0))
        (V3.ownMixedObjects D fR w T j potential hsquare (X (Fin.last n)))).piece
          ((∑ i, D.degree (j (X i.castSucc)) (j (X i.succ)) (x i)) +
            (1 - n : ZMod 2)) := by
  let r : ZMod 2 := (∑ i, D.degree (j (X i.castSucc)) (j (X i.succ)) (x i)) +
    (1 - n : ZMod 2)
  change generatorCochain (k := k) D fR w T j potential hsquare X x ∈ (pairGrading R _ _).piece r
  rcases parity_cases r with hr | hr
  · rw [hr, pairGrading_zero]
    apply Prod.ext <;> apply ModuleCat.hom_ext
    · exact countBlock_zero D fR w T j hdegree X x 0 1 (by
        intro h
        have : (1 : ZMod 2) = r := by simpa only [r, zero_add] using h
        rw [hr] at this
        exact one_ne_zero this)
    · exact countBlock_zero D fR w T j hdegree X x 1 0 (by
        intro h
        have : (0 : ZMod 2) = 1 + r := by simpa only [r, add_assoc] using h
        rw [hr, add_zero] at this
        exact zero_ne_one this)
  · rw [hr, pairGrading_one]
    apply Prod.ext <;> apply ModuleCat.hom_ext
    · exact countBlock_zero D fR w T j hdegree X x 0 0 (by
        intro h
        have : (0 : ZMod 2) = r := by simpa only [r, zero_add] using h
        rw [hr] at this
        exact zero_ne_one this)
    · exact countBlock_zero D fR w T j hdegree X x 1 1 (by
        intro h
        have : (1 : ZMod 2) = 1 + r := by simpa only [r, add_assoc] using h
        rw [hr, show (1 + 1 : ZMod 2) = 0 by decide] at this
        exact one_ne_zero this)

omit [CharP k 2] in
/-- Count parity proves the degree of all constructed components on arbitrary cochains. -/
theorem countComponents_degree (hdegree : V3.CountParity D fR) {n : ℕ}
    (X : Fin (n + 1) → P) (p : Fin n → ZMod 2)
    (a : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ k)
    (ha : ∀ i, a i ∈ (FloerCountData.freeGrading k
      (D.degree (j (X i.castSucc)) (j (X i.succ)))).piece (p i)) :
    countComponents (k := k) D fR w T j potential hsquare n X a ∈
      (((MatrixFactorization.dgQuiver potential).restrictScalars (K := k)).grading
        (V3.ownMixedObjects D fR w T j potential hsquare (X 0))
        (V3.ownMixedObjects D fR w T j potential hsquare (X (Fin.last n)))).piece
          ((∑ i, p i) + (1 - n : ZMod 2)) := by
  classical
  rw [countComponents_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  by_cases hx : (∏ i, a i (x i)) = 0
  · simp only [hx, zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  have hd (i : Fin n) : D.degree (j (X i.castSucc)) (j (X i.succ)) (x i) = p i := by
    apply ((Finsupp.mem_supported k (a i)).mp (ha i))
    apply Finsupp.mem_support_iff.mpr
    exact fun hi ↦ hx (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  simpa only [hd] using generatorCochain_degree D fR w T j potential hsquare hdegree X x

/-- The remaining source/target equation for the constructed count components.
This predicate is an explicit algebraic hypothesis, not a proved consequence of the
mixed equation in this file. -/
@[expose]
def CountComponentEquations (C : AInfinityCategory (V3.sourceQuiver D k j)) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ k),
    let Q := V3.sourceQuiver D k j
    let a := fun i : Fin n ↦ Q.ι (X i.castSucc) (X i.succ) (x i)
    let g := countComponents (k := k) D fR w T j potential hsquare
    g.sourceSum C X a = g.targetSum
      (MatrixFactorization.dgCategoryOver (K := k) (w := potential)).toAInfinity X a

/-- The actual count components define a functor once their positive equations are proved.
The equation hypothesis is retained explicitly; the degree law is proved from count parity. -/
@[expose]
def countFunctorOfPositiveEquations (C : AInfinityCategory (V3.sourceQuiver D k j))
    (hdegree : V3.CountParity D fR)
    (heq : CountComponentEquations D fR w T j potential hsquare C) :
    C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity :=
  functorOfPositiveEquations C _ (countComponents (k := k) D fR w T j potential hsquare)
    (fun _ X p x hx ↦ countComponents_degree D fR w T j potential hsquare hdegree X p x hx)
    heq

/-- The constructed functor has precisely the required four blocks in every positive arity. -/
theorem countFunctor_ownCountComponents (C : AInfinityCategory (V3.sourceQuiver D k j))
    (hdegree : V3.CountParity D fR)
    (heq : CountComponentEquations D fR w T j potential hsquare C) :
    V3.OwnCountComponents D fR w T j potential hsquare C
      (countFunctorOfPositiveEquations D fR w T j potential hsquare C hdegree heq)
      (fun _ ↦ rfl) := by
  intro n _ X x
  have hc : V3.ownCountCochain D fR w T j potential hsquare C
      (countFunctorOfPositiveEquations D fR w T j potential hsquare C hdegree heq)
      (fun _ ↦ rfl) X x = generatorCochain (k := k) D fR w T j potential hsquare X x := by
    exact countComponents_on_generators D fR w T j potential hsquare X x
  dsimp only
  rw [hc]
  exact ⟨countBlock_entry D fR w T j X x 0 0,
    countBlock_entry D fR w T j X x 1 1,
    countBlock_entry D fR w T j X x 0 1,
    countBlock_entry D fR w T j X x 1 0⟩

/-- Assemble the V4 own-count card with the actual objects and components.
The honest mixed equation and the component equation remain separate explicit hypotheses. -/
theorem exists_ownCountFunctor_of_componentEquations
    (C : AInfinityCategory (V3.sourceQuiver D k j)) (hdegree : V3.CountParity D fR)
    (hpositive : MixedPositiveStasheff D fR w T j)
    (heq : CountComponentEquations D fR w T j potential hsquare C) :
    ∃ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity)
      (hobj : ∀ X, F.obj X = V3.ownMixedObjects D fR w T j potential hsquare X),
      OwnCountFunctor D fR w T j potential hsquare C F hobj :=
  ⟨countFunctorOfPositiveEquations D fR w T j potential hsquare C hdegree heq,
    fun _ ↦ rfl, countFunctor_ownCountComponents D fR w T j potential hsquare C hdegree heq,
    hpositive⟩

end JainFirst.Floer.V4.AlgebraFunctor
