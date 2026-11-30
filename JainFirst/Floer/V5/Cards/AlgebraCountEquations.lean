module

public import JainFirst.Floer.V5.Cards.AlgebraCountDifferential
public import JainFirst.Floer.V5.Cards.AlgebraSourceCoefficients
import all JainFirst.Floer.V5.Cards.AlgebraCountDifferential
import all JainFirst.Floer.V5.Cards.AlgebraSourceCoefficients
import all JainFirst.Floer.V4.Cards.AlgebraFunctorHonest
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.LocalizedMirrorFunctorHigher
import all JainFirst.LocalizedMirrorFunctorBlocks
import all JainFirst.MatrixFactorizationDG
import all JainFirst.MatrixFactorization
import all JainFirst.ParityDGCategory
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.CurvedAInfinity
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The mixed Stasheff equations construct the hybrid-compatible functor

Adapted from `JainFirst.Floer.V4.Cards.Algebra2CountEquations`.

This adapts the V4 count algebra to an arbitrary finite generator basis. No
Hamiltonian-generator geometry or unit identity is used. The generic V4 positive-equation
constructor and matrix evaluation theorems are reused.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open JainFirst.CurvedAInfinityCategory
open JainFirst.ParityLinearQuiver.Operations
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open JainFirst.Floer.V4.AlgebraFunctor

namespace JainFirst.Floer.V5.AlgebraFunctor

set_option allowUnsafeReducibility true in
attribute [local reducible] mixedFactorization MatrixFactorization.toModuleDuplex
  ParityLinearQuiver.restrictScalars CurvedDuplexDG.quiver ModuleCat.restrictScalars

variable {O P : Type} (H : O → O → Type)
  (degree : ∀ X Y, H X Y → ZMod 2) [∀ X Y, Fintype (H X Y)]
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (counts : FloerCountData R O H) (T : O) (j : P → O)
  (potential : R) (hsquare : ∀ X, MixedScalarSquare H degree counts T (j X) potential)


/-- The honest positive mixed equation gives every right-module relation of the counts. -/
theorem mixedModuleEquation (h : MixedPositiveStasheff H degree counts T j)
    (n : ℕ) (X : Fin (n + 2) → P) (a : H T (j (X 0)) →₀ R)
    (x : ∀ i : Fin (n + 1), H (j (X i.castSucc)) (j (X i.succ)) →₀ R) :
    let Q := FloerCountData.cochainQuiver (R := R) degree
    let m := counts.operations degree
    let y := fun i : Fin (n + 1) ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i)
    (∑ s : Fin (n + 1), ∑ p : Fin (n + 1 - (s.succ : ℕ) + 1),
      let b : AInfinityBlock (n + 1) := ⟨s.succ, p⟩
      m.extend (Fin.cons T (b.outerPath (j ∘ X)))
        (Fin.cons (Q.ι T (j (X 0)) a)
          (b.replaceInputs y (m.extend (b.innerPath (j ∘ X)) (b.innerInputs y))))) =
      ∑ i : Fin (n + 2),
        m.extend (Fin.cons T (suffixPath (j ∘ X) i))
          (Fin.cons (m.extend (Fin.cons T (prefixPath (j ∘ X) i))
            (Fin.cons (Q.ι T (j (X 0)) a) (prefixInputs y i))) (suffixInputs y i)) := by
  exact (V4.AlgebraFunctor.positiveStasheff_prepend_zero_iff _ T (j ∘ X) _ _).mp (h n X a x)


local notation "Qₛ" => sourceQuiver H degree k j
local notation "Qᵣ" => FloerCountData.cochainQuiver (R := R) degree
local notation "objects" => ownMixedObjects H degree counts T j potential hsquare
local notation "G" => MatrixFactorization.dgCategoryOver (K := k) potential
local notation "Qₜ" =>
  ParityLinearQuiver.restrictScalars (K := k) (MatrixFactorization.dgQuiver potential)
local notation "g" => countComponents (k := k) H degree counts T j potential hsquare
local notation "m" => FloerCountData.operations counts degree

private def ringInputs {n : ℕ} (X : Fin (n + 1) → P) (x : Fin n → (Qₛ).ambient) :
    Fin n → (Qᵣ).ambient :=
  fun i ↦ (Qᵣ).ι (j (X i.castSucc)) (j (X i.succ))
    (scalarLift ((Qₛ).π (X i.castSucc) (X i.succ) (x i)))

omit [∀ X Y, Fintype (H X Y)] [CharP k 2] [CharP R 2] in
private theorem ringInputs_inner {n : ℕ} (X : Fin (n + 1) → P)
    (x : Fin n → (Qₛ).ambient) (b : AInfinityBlock n) :
    ringInputs (k := k) (R := R) H degree j (b.innerPath X) (b.innerInputs x) =
      b.innerInputs (ringInputs (k := k) (R := R) H degree j X x) := by
  funext i
  rfl

private def countEvAmb (X Y : P) (a : H T (j X) →₀ R) :
    (Qₜ).ambient →+ (Qᵣ).ambient where
  toFun z := (Qᵣ).ι T (j Y)
    (mixedEvaluateOver H degree counts T j potential hsquare X Y ((Qₜ).π (objects X) (objects Y)
      z) a)
  map_zero' := by simp
  map_add' x y := by simp

omit [CharP k 2] [CharP R 2] in
private theorem countEvAmb_extend {n : ℕ} (X : Fin (n + 1) → P)
    (x : Fin n → (Qₛ).ambient) {Y Z : P}
    (hY : X 0 = Y) (hZ : X (Fin.last n) = Z) (a : H T (j Y) →₀ R) :
    countEvAmb H degree counts T j potential hsquare Y Z a ((g).extend X x) =
      (m).extend (Fin.cons T (j ∘ X))
        (Fin.cons ((Qᵣ).ι T (j Y) a) (ringInputs (k := k) (R := R) H degree j X x)) := by
  subst hY hZ
  change (Qᵣ).ι T (j (X (Fin.last n)))
    (mixedEvaluateOver H degree counts T j potential hsquare (X 0) (X (Fin.last n))
      ((Qₜ).π (objects (X 0)) (objects (X (Fin.last n))) ((g).extend X x)) a) = _
  rw [FunctorComponents.extend, LinearMap.compMultilinearMap_apply, (Qₜ).π_ι,
    MultilinearMap.compLinearMap_apply, countComponents_evaluate, extend_apply]
  congr 2
  funext i
  refine Fin.cases ?_ (fun t ↦ ?_) i
  · exact ((Qᵣ).π_ι _ _ a).symm
  · exact ((Qᵣ).π_ι _ _ _).symm

omit [CharP k 2] [CharP R 2] in
private theorem count_include_project_extend {n : ℕ} (X : Fin (n + 1) → P)
    (x : Fin n → (Qₛ).ambient) {Y Z : P} (hY : X 0 = Y) (hZ : X (Fin.last n) = Z) :
    (Qₜ).ι (objects Y) (objects Z)
      ((Qₜ).π (objects Y) (objects Z) ((g).extend X x)) = (g).extend X x := by
  rw [FunctorComponents.extend, LinearMap.compMultilinearMap_apply]
  exact ParityLinearQuiver.ι_π_ι _ (congrArg objects hY) (congrArg objects hZ) _

private theorem count_include_project_target {n : ℕ} (V : Fin (n + 1) → P)
    (z : Fin n → (Qₜ).ambient) {Y Z : P} (hY : V 0 = Y) (hZ : V (Fin.last n) = Z) :
    (Qₜ).ι (objects Y) (objects Z)
        ((Qₜ).π (objects Y) (objects Z) ((G).toAInfinity.m.extend (objects ∘ V) z)) =
      (G).toAInfinity.m.extend (objects ∘ V) z := by
  rw [extend_apply]
  exact ParityLinearQuiver.ι_π_ι _ (congrArg objects hY) (congrArg objects hZ) _

omit [CharP k 2] [CharP R 2] in
private theorem count_eq_of_evAmb {X Y : P} {z z' : (Qₜ).ambient}
    (hz : (Qₜ).ι (objects X) (objects Y) ((Qₜ).π (objects X) (objects Y) z) = z)
    (hz' : (Qₜ).ι (objects X) (objects Y) ((Qₜ).π (objects X) (objects Y) z') = z')
    (h : ∀ a, countEvAmb H degree counts T j potential hsquare X Y a z =
      countEvAmb H degree counts T j potential hsquare X Y a z') : z = z' := by
  rw [← hz, ← hz']
  congr 1
  apply mixedEvaluateOver_injective H degree counts T j potential hsquare X Y
  exact LinearMap.ext fun a ↦ (Qᵣ).inclusion_injective _ _ (h a)

private theorem count_target_one (hdegree : counts.RespectsParity degree) (V : Fin 2 → P)
    {Y Z : P} (hY : V 0 = Y) (hZ : V 1 = Z) (z : Fin 1 → (Qₜ).ambient)
    (a : H T (j Y) →₀ R) :
    countEvAmb H degree counts T j potential hsquare Y Z a ((G).toAInfinity.m.extend (objects ∘
      V) z) =
      (m).extend ![T, j Z] ![countEvAmb H degree counts T j potential hsquare Y Z a (z 0)] +
        countEvAmb H degree counts T j potential hsquare Y Z
          ((m).differential T (j Y) a) (z 0) := by
  subst hY hZ
  rw [extend_apply]
  change (Qᵣ).ι T (j (V 1))
    (mixedEvaluateOver H degree counts T j potential hsquare (V 0) (V 1)
      ((Qₜ).π _ _ ((Qₜ).ι _ _ ((G).d _ _ ((Qₜ).π _ _ (z 0))))) a) = _
  erw [(Qₜ).π_ι, mixedEvaluateOver_differential H degree counts T j potential hsquare hdegree,
    map_add, extend_one]
  rfl

private theorem count_target_two (V : Fin 3 → P) {Y Z : P}
    (hY : V 0 = Y) (hZ : V 2 = Z) (z : Fin 2 → (Qₜ).ambient)
    (a : H T (j Y) →₀ R) :
    countEvAmb H degree counts T j potential hsquare Y Z a ((G).toAInfinity.m.extend (objects ∘
      V) z) =
      countEvAmb H degree counts T j potential hsquare (V 1) Z
        ((Qᵣ).π T (j (V 1))
          (countEvAmb H degree counts T j potential hsquare Y (V 1) a (z 0))) (z 1) := by
  subst hY hZ
  erw [extend_apply, (G).apply_two]
  change (Qᵣ).ι T (j (V 2))
    (mixedEvaluateOver H degree counts T j potential hsquare (V 0) (V 2)
      ((Qₜ).π _ _ ((Qₜ).ι _ _ ((G).comp _ _ _ ((Qₜ).π _ _ (z 0)) ((Qₜ).π _ _ (z 1))))) a) = _
  erw [(Qₜ).π_ι, mixedEvaluateOver_composition]
  change _ = (Qᵣ).ι T (j (V 2))
    (mixedEvaluateOver H degree counts T j potential hsquare (V 1) (V 2)
      ((Qₜ).π _ _ (z 1)) ((Qᵣ).π _ _ ((Qᵣ).ι _ _ _)))
  rw [(Qᵣ).π_ι]
  rfl

private def countInitialTerm {n : ℕ} (X : Fin (n + 1) → P)
    (x : Fin n → (Qᵣ).ambient) (a : H T (j (X 0)) →₀ R)
    (i : Fin (n + 1)) : (Qᵣ).ambient :=
  (m).extend (Fin.cons T (suffixPath (j ∘ X) i))
    (Fin.cons ((m).extend (Fin.cons T (prefixPath (j ∘ X) i))
      (Fin.cons ((Qᵣ).ι T (j (X 0)) a) (prefixInputs x i))) (suffixInputs x i))

private theorem count_cut_two {n : ℕ} (X : Fin (n + 1) → P)
    (x : Fin n → (Qₛ).ambient) (a : H T (j (X 0)) →₀ R)
    (c : FunctorComponents.Cuts n 2) :
    countEvAmb H degree counts T j potential hsquare (X 0) (X (Fin.last n)) a
      ((G).toAInfinity.m.extend (objects ∘ X ∘ c.val) (fun i ↦
        (g).extend ((FunctorComponents.block c i).innerPath X)
          ((FunctorComponents.block c i).innerInputs x))) =
      countInitialTerm H degree counts T j X (ringInputs (k := k) (R := R) H degree j X x) a
        (c.val 1) := by
  let aR := ringInputs (k := k) (R := R) H degree j X x
  have e0 : (c.val 0 : ℕ) = 0 := congrArg Fin.val c.2.2.1
  have e2 : (c.val 2 : ℕ) = n := congrArg Fin.val c.2.2.2
  have e01 : (c.val 0 : ℕ) < c.val 1 := c.2.1 (by decide : (0 : Fin 3) < 1)
  have e12 : (c.val 1 : ℕ) < c.val 2 := c.2.1 (by decide : (1 : Fin 3) < 2)
  erw [count_target_two H degree counts T j potential hsquare (X ∘ c.val)
    (congrArg X c.2.2.1) (congrArg X c.2.2.2)]
  have h10 : (AInfinityCategory.FunctorComponents.block c 0).innerPath X 0 = X 0 :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
        Fin.castSucc_zero, Fin.val_zero]
      omega))
  have h11 : (AInfinityCategory.FunctorComponents.block c 0).innerPath X (Fin.last _) =
      (X ∘ c.val) 1 :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start,
        AInfinityBlock.length,
        Fin.val_mk, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_last]
      omega))
  have h20 : (AInfinityCategory.FunctorComponents.block c 1).innerPath X 0 = (X ∘ c.val) 1 :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
        Fin.castSucc_one, Fin.val_zero]
      omega))
  have h21 : (AInfinityCategory.FunctorComponents.block c 1).innerPath X (Fin.last _) =
      X (Fin.last n) :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start,
        AInfinityBlock.length,
        Fin.val_mk, Fin.castSucc_one, Fin.succ_one_eq_two, Fin.val_last]
      omega))
  erw [countEvAmb_extend H degree counts T j potential hsquare _ _ h20 h21,
    countEvAmb_extend H degree counts T j potential hsquare _ _ h10 h11,
    ]
  simp only [ringInputs_inner (k := k) (R := R) H degree j X x]
  erw [(m).ι_π_extend (A := T) (B := j ((X ∘ c.val) 1))
      (Fin.cons T (j ∘ (AInfinityCategory.FunctorComponents.block c 0).innerPath X))
      (Fin.cons ((Qᵣ).ι T (j (X 0)) a)
        ((AInfinityCategory.FunctorComponents.block c 0).innerInputs aR)) rfl (congrArg j h11)]
  have hl1 : (AInfinityCategory.FunctorComponents.block c 0).length = (c.val 1 : ℕ) := by
    simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.length, Fin.castSucc_zero,
      Fin.succ_zero_eq_one]
    omega
  have hl2 : (AInfinityCategory.FunctorComponents.block c 1).length = n - (c.val 1 : ℕ) := by
    simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.length, Fin.castSucc_one,
      Fin.succ_one_eq_two]
    omega
  have hin : (m).extend
      (Fin.cons T (j ∘ (AInfinityCategory.FunctorComponents.block c 0).innerPath X))
      (Fin.cons ((Qᵣ).ι T (j (X 0)) a)
        ((AInfinityCategory.FunctorComponents.block c 0).innerInputs aR)) =
      (m).extend (Fin.cons T (prefixPath (j ∘ X) (c.val 1)))
        (Fin.cons ((Qᵣ).ι T (j (X 0)) a) (prefixInputs aR (c.val 1))) :=
    (m).extend_cons_congr hl1 T
      (fun t ↦ congrArg (fun i ↦ j (X i)) (Fin.ext (by
        simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
          Fin.val_cast,
          Fin.castSucc_zero]
        omega))) _
      (fun t ↦ congrArg aR (Fin.ext (by
        simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
          Fin.val_cast,
          Fin.castSucc_zero]
        omega)))
  erw [hin]
  exact (m).extend_cons_congr hl2 T
    (fun t ↦ congrArg (fun i ↦ j (X i)) (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
        Fin.val_cast,
        Fin.castSucc_one]))) _
    (fun t ↦ congrArg aR (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
        Fin.val_cast,
        Fin.castSucc_one])))

private theorem count_cut_one (hdegree : counts.RespectsParity degree) {n : ℕ}
    (hn : 1 ≤ n) (X : Fin (n + 1) → P)
    (x : Fin n → (Qₛ).ambient) (a : H T (j (X 0)) →₀ R)
    (c : FunctorComponents.Cuts n 1) :
    countEvAmb H degree counts T j potential hsquare (X 0) (X (Fin.last n)) a
      ((G).toAInfinity.m.extend (objects ∘ X ∘ c.val) (fun i ↦
        (g).extend ((FunctorComponents.block c i).innerPath X)
          ((FunctorComponents.block c i).innerInputs x))) =
      countInitialTerm H degree counts T j X (ringInputs (k := k) (R := R) H degree j X x) a
        (Fin.last n) +
        countInitialTerm H degree counts T j X (ringInputs (k := k) (R := R) H degree j X x) a 0
          := by
  let aR := ringInputs (k := k) (R := R) H degree j X x
  have e0 : (c.val 0 : ℕ) = 0 := congrArg Fin.val c.2.2.1
  have e1 : (c.val 1 : ℕ) = n := congrArg Fin.val c.2.2.2
  erw [count_target_one H degree counts T j potential hsquare hdegree (X ∘ c.val)
    (congrArg X c.2.2.1) (congrArg X c.2.2.2)]
  have h0 : (AInfinityCategory.FunctorComponents.block c 0).innerPath X 0 = X 0 :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
        Fin.castSucc_zero, Fin.val_zero]
      omega))
  have h1 : (AInfinityCategory.FunctorComponents.block c 0).innerPath X (Fin.last _) =
      X (Fin.last n) :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start,
        AInfinityBlock.length,
        Fin.val_mk, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_last]
      omega))
  erw [countEvAmb_extend H degree counts T j potential hsquare _ _ h0 h1,
    countEvAmb_extend H degree counts T j potential hsquare _ _ h0 h1,
]
  simp only [ringInputs_inner (k := k) (R := R) H degree j X x]
  have hl : (AInfinityCategory.FunctorComponents.block c 0).length = n := by
    simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.length, Fin.castSucc_zero,
      Fin.succ_zero_eq_one]
    omega
  congr 1
  · have hin : (m).extend
        (Fin.cons T (j ∘ (AInfinityCategory.FunctorComponents.block c 0).innerPath X))
        (Fin.cons ((Qᵣ).ι T (j (X 0)) a)
          ((AInfinityCategory.FunctorComponents.block c 0).innerInputs aR)) =
        (m).extend (Fin.cons T (prefixPath (j ∘ X) (Fin.last n)))
          (Fin.cons ((Qᵣ).ι T (j (X 0)) a) (prefixInputs aR (Fin.last n))) :=
      (m).extend_cons_congr (by erw [hl, Fin.val_last]) T
        (fun t ↦ congrArg (fun i ↦ j (X i)) (Fin.ext (by
          simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
            Fin.val_cast,
            Fin.castSucc_zero]
          omega))) _
        (fun t ↦ congrArg aR (Fin.ext (by
          simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
            Fin.val_cast,
            Fin.castSucc_zero]
          omega)))
    erw [hin]
    exact ((m).extend_cons_congr (k := n - (Fin.last n : ℕ)) (k' := 0) (by simp) T
      (Y' := ![j (X (Fin.last n))])
      (fun t ↦ by
        have ht := t.isLt
        simp only [Fin.val_last, Nat.sub_self, zero_add, Nat.lt_one_iff] at ht
        simp only [suffixPath, Function.comp_apply, Matrix.cons_val_fin_one]
        exact congrArg (fun i ↦ j (X i)) (Fin.ext (by simp only [Fin.val_last]; omega))) _
      (fun t ↦ by
        have ht := t.isLt
        simp only [Fin.val_last, Nat.sub_self] at ht
        omega)).symm
  · erw [← extend_one]
    have hin : (m).extend (Fin.cons T (prefixPath (j ∘ X) 0))
        (Fin.cons ((Qᵣ).ι T (j (X 0)) a) (prefixInputs aR 0)) =
        (m).extend ![T, j (X 0)] ![(Qᵣ).ι T (j (X 0)) a] :=
      (m).extend_cons_congr (k' := 0) (by simp) T (Y' := ![j (X 0)])
        (fun t ↦ by
          have ht := t.isLt
          simp only [Fin.val_zero, zero_add, Nat.lt_one_iff] at ht
          simp only [prefixPath, Function.comp_apply, Matrix.cons_val_fin_one]
          exact congrArg (fun i ↦ j (X i)) (Fin.ext (by simp only [Fin.val_zero]; omega))) _
        (fun t ↦ by
          have ht := t.isLt
          simp only [Fin.val_zero] at ht
          omega)
    unfold countInitialTerm
    erw [hin]
    exact (m).extend_cons_congr (by erw [hl, Fin.val_zero, Nat.sub_zero]) T
      (fun t ↦ congrArg (fun i ↦ j (X i)) (Fin.ext (by
        simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
          Fin.val_cast,
          Fin.castSucc_zero, Fin.val_zero]
        omega))) _
      (fun t ↦ congrArg aR (Fin.ext (by
        simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
          Fin.val_cast,
          Fin.castSucc_zero, Fin.val_zero]
        omega)))

private theorem count_cut_one' (hdegree : counts.RespectsParity degree) {n ℓ : ℕ}
    (hℓ : ℓ = 0) (hn : 1 ≤ n) (X : Fin (n + 1) → P)
    (x : Fin n → (Qₛ).ambient) (a : H T (j (X 0)) →₀ R)
    (c : FunctorComponents.Cuts n (ℓ + 1)) :
    countEvAmb H degree counts T j potential hsquare (X 0) (X (Fin.last n)) a
      ((G).toAInfinity.m.extend (objects ∘ X ∘ c.val) (fun i ↦
        (g).extend ((FunctorComponents.block c i).innerPath X)
          ((FunctorComponents.block c i).innerInputs x))) =
      countInitialTerm H degree counts T j X (ringInputs (k := k) (R := R) H degree j X x) a
        (Fin.last n) +
        countInitialTerm H degree counts T j X (ringInputs (k := k) (R := R) H degree j X x) a 0
          := by
  subst hℓ
  exact count_cut_one H degree counts T j potential hsquare hdegree hn X x a c

private theorem count_cut_two' {n ℓ : ℕ} (hℓ : ℓ = 1) (X : Fin (n + 1) → P)
    (x : Fin n → (Qₛ).ambient) (a : H T (j (X 0)) →₀ R)
    (c : FunctorComponents.Cuts n (ℓ + 1)) :
    countEvAmb H degree counts T j potential hsquare (X 0) (X (Fin.last n)) a
      ((G).toAInfinity.m.extend (objects ∘ X ∘ c.val) (fun i ↦
        (g).extend ((FunctorComponents.block c i).innerPath X)
          ((FunctorComponents.block c i).innerInputs x))) =
      countInitialTerm H degree counts T j X (ringInputs (k := k) (R := R) H degree j X x) a
        (c.val ⟨1, by omega⟩) := by
  subst hℓ
  exact count_cut_two H degree counts T j potential hsquare X x a c

private theorem count_targetSum (hdegree : counts.RespectsParity degree) {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → P) (x : Fin n → (Qₛ).ambient)
    (a : H T (j (X 0)) →₀ R) :
    countEvAmb H degree counts T j potential hsquare (X 0) (X (Fin.last n)) a
        ((g).targetSum (G).toAInfinity X x) =
      ∑ i, countInitialTerm H degree counts T j X (ringInputs (k := k) (R := R) H degree j X x) a
        i := by
  let t := countInitialTerm H degree counts T j X (ringInputs (k := k) (R := R) H degree j X x) a
  by_cases h₁ : n = 1
  · subst n
    simp only [FunctorComponents.targetSum, map_sum, Fin.sum_univ_one]
    refine (Finset.sum_congr rfl fun c _ ↦
      count_cut_one' H degree counts T j potential hsquare hdegree (by rfl) (by omega) X x a
        c).trans ?_
    rw [Finset.sum_const, Finset.card_univ, cuts_one_card' (by rfl) (by omega), one_smul]
    rw [Fin.sum_univ_two]
    exact add_comm _ _
  by_cases h₂ : n = 2
  · subst n
    simp only [FunctorComponents.targetSum, map_sum, Fin.sum_univ_two, map_add]
    rw [sum_fin_ends (by omega)]
    congr 1
    · refine (Finset.sum_congr rfl fun c _ ↦
        count_cut_one' H degree counts T j potential hsquare hdegree
          (by rfl) (by omega) X x a c).trans ?_
      rw [Finset.sum_const, Finset.card_univ, cuts_one_card' (by rfl) (by omega),
        one_smul, add_comm]
    · refine (Finset.sum_congr rfl fun c _ ↦
        count_cut_two' H degree counts T j potential hsquare (by rfl) X x a c).trans ?_
      exact sum_cuts_two' (by rfl) _
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 3 := ⟨n - 3, by omega⟩
  simp only [FunctorComponents.targetSum, map_sum]
  rw [sum_fin_two_terms, sum_fin_ends (by omega)]
  · congr 1
    · refine (Finset.sum_congr rfl fun c _ ↦
        count_cut_one' H degree counts T j potential hsquare hdegree
          (by simp) (by omega) X x a c).trans ?_
      rw [Finset.sum_const, Finset.card_univ, cuts_one_card' (by simp) (by omega),
        one_smul, add_comm]
    · refine (Finset.sum_congr rfl fun c _ ↦
        count_cut_two' H degree counts T j potential hsquare (by simp) X x a c).trans ?_
      exact sum_cuts_two' (by simp) _
  · intro ℓ
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hpos : 3 ≤ ℓ.succ.succ.val + 1 := by simp only [Fin.val_succ]; omega
    have hz : (G).toAInfinity.m.extend (objects ∘ X ∘ c.val)
        (fun i ↦ (g).extend ((FunctorComponents.block c i).innerPath X)
          ((FunctorComponents.block c i).innerInputs x)) = 0 :=
      (G).extend_ge_three hpos _ _
    exact (congrArg (countEvAmb H degree counts T j potential hsquare _ _ a) hz).trans (map_zero _)

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

omit [∀ X Y, Fintype (H X Y)] [CharP k 2] [CharP R 2] in
private theorem ringInputs_included {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)) →₀ k) :
    ringInputs (k := k) (R := R) H degree j X
        (fun i : Fin n ↦ (Qₛ).ι (X i.castSucc) (X i.succ) (x i)) =
      fun i : Fin n ↦ (Qᵣ).ι (j (X i.castSucc)) (j (X i.succ)) (scalarLift (x i)) := by
  funext i
  exact congrArg ((Qᵣ).ι _ _) (congrArg scalarLift ((Qₛ).π_ι _ _ _))

omit [CharP R 2] in
private theorem ringInputs_sourceInsertion
    (C : AInfinityCategory Qₛ) (hsource : SourceCoefficientCompatibility H degree counts j C)
    {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)) →₀ k)
    (b : AInfinityBlock n) (hb : 0 < b.length) :
    let xₛ := fun i ↦ (Qₛ).ι (X i.castSucc) (X i.succ) (x i)
    let xᵣ := ringInputs (k := k) (R := R) H degree j X xₛ
    ringInputs (k := k) (R := R) H degree j (b.outerPath X)
        (b.replaceInputs xₛ (C.m.extend (b.innerPath X) (b.innerInputs xₛ))) =
      b.replaceInputs xᵣ ((m).extend (b.innerPath (j ∘ X)) (b.innerInputs xᵣ)) := by
  let Hₛ := fun Y Z : P ↦ H (j Y) (j Z) →₀ k
  let incₛ (Y Z : P) (a : H (j Y) (j Z) →₀ k) := (Qₛ).ι Y Z a
  let incᵣ (Y Z : P) (a : H (j Y) (j Z) →₀ k) :=
    (Qᵣ).ι (j Y) (j Z) (scalarLift a)
  let xₛ := fun i ↦ incₛ (X i.castSucc) (X i.succ) (x i)
  let xᵣ := fun i ↦ incᵣ (X i.castSucc) (X i.succ) (x i)
  have hx : ringInputs (k := k) (R := R) H degree j X xₛ = xᵣ := by
    funext i
    exact congrArg ((Qᵣ).ι _ _) (congrArg scalarLift ((Qₛ).π_ι _ _ _))
  change ringInputs (k := k) (R := R) H degree j (b.outerPath X)
    (b.replaceInputs xₛ (C.m.extend (b.innerPath X) (b.innerInputs xₛ))) = _
  rw [hx]
  have hiₛ := b.map_innerTuple X incₛ x
  rw [← hiₛ, extend_included]
  rw [← b.map_replaceTuple X incₛ x]
  have he : ringInputs (k := k) (R := R) H degree j (b.outerPath X)
      (fun i ↦ incₛ (b.outerPath X i.castSucc) (b.outerPath X i.succ) (b.replaceTuple (H := Hₛ) X x
        (C.m b.length (b.innerPath X) (b.innerTuple (H := Hₛ) X x)) i)) =
      fun i ↦ incᵣ (b.outerPath X i.castSucc) (b.outerPath X i.succ) (b.replaceTuple (H := Hₛ) X x
        (C.m b.length (b.innerPath X) (b.innerTuple (H := Hₛ) X x)) i) := by
    funext i
    exact congrArg ((Qᵣ).ι _ _) (congrArg scalarLift ((Qₛ).π_ι _ _ _))
  rw [he, b.map_replaceTuple X incᵣ x]
  congr 1
  have hiᵣ := b.map_innerTuple X incᵣ x
  rw [← hiᵣ, extend_apply]
  have hc := (sourceCoefficientCompatibility_iff H degree counts j C).mp hsource
    b.length hb (b.innerPath X) (b.innerTuple (H := Hₛ) X x)
  dsimp only [sourceOperation] at hc
  change (Qᵣ).ι _ _ (scalarLift (C.m b.length (b.innerPath X) (b.innerTuple (H := Hₛ) X x))) = _
  rw [hc]
  congr 2
  funext i
  exact ((Qᵣ).π_ι _ _ _).symm

omit [CharP R 2] in
private theorem count_sourceSum (C : AInfinityCategory Qₛ)
    (hsource : SourceCoefficientCompatibility H degree counts j C)
    {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)) →₀ k)
    (a : H T (j (X 0)) →₀ R) :
    let xₛ := fun i ↦ (Qₛ).ι (X i.castSucc) (X i.succ) (x i)
    let xᵣ := ringInputs (k := k) (R := R) H degree j X xₛ
    countEvAmb H degree counts T j potential hsquare (X 0) (X (Fin.last n)) a
        ((g).sourceSum C X xₛ) =
      ∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
        let b : AInfinityBlock n := ⟨s.succ, p⟩
        (m).extend (Fin.cons T (b.outerPath (j ∘ X)))
          (Fin.cons ((Qᵣ).ι T (j (X 0)) a)
            (b.replaceInputs xᵣ ((m).extend (b.innerPath (j ∘ X)) (b.innerInputs xᵣ)))) := by
  simp only [FunctorComponents.sourceSum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  let b : AInfinityBlock n := ⟨s.succ, p⟩
  rw [countEvAmb_extend H degree counts T j potential hsquare _ _
    (congrArg Prod.fst (b.outer_endpoints X)) (congrArg Prod.snd (b.outer_endpoints X)),
    ringInputs_sourceInsertion H degree counts j C hsource X x b
      (by simp [b, AInfinityBlock.length])]
  rfl

/-- The honest V4 mixed equation implies all count-component equations once the source
coefficients are identified with the same ring-valued counts. -/
theorem countComponentEquations_of_mixedPositiveStasheff
    (C : AInfinityCategory Qₛ) (hdegree : counts.RespectsParity degree)
    (hsource : SourceCoefficientCompatibility H degree counts j C)
    (hpositive : MixedPositiveStasheff H degree counts T j) :
    CountComponentEquations H degree counts T j potential hsquare C := by
  intro n hn X x
  let xₛ := fun i ↦ (Qₛ).ι (X i.castSucc) (X i.succ) (x i)
  apply count_eq_of_evAmb H degree counts T j potential hsquare (X := X 0) (Y := X (Fin.last n))
  · simp only [FunctorComponents.sourceSum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    exact count_include_project_extend H degree counts T j potential hsquare _ _
      (congrArg Prod.fst (AInfinityBlock.outer_endpoints ⟨s.succ, p⟩ X))
      (congrArg Prod.snd (AInfinityBlock.outer_endpoints ⟨s.succ, p⟩ X))
  · simp only [FunctorComponents.targetSum, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    exact count_include_project_target H degree counts T j potential hsquare (X ∘ c.val) _
      (congrArg X c.2.2.1) (congrArg X c.2.2.2)
  · intro a
    rw [count_sourceSum H degree counts T j potential hsquare C hsource,
      count_targetSum H degree counts T j potential hsquare hdegree hn]
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    have he := mixedModuleEquation H degree counts T j hpositive q X a
      (fun i ↦ scalarLift (x i))
    have hx := ringInputs_included (k := k) (R := R) H degree j X x
    erw [hx]
    exact he

/-- Construct the actual own-count functor from honest mixed equations and the explicit
source coefficient compatibility; no component-equation hypothesis remains. -/
theorem exists_ownCountFunctor_of_honestEquations
    (C : AInfinityCategory Qₛ) (hdegree : counts.RespectsParity degree)
    (hsource : SourceCoefficientCompatibility H degree counts j C)
    (hpositive : MixedPositiveStasheff H degree counts T j) :
    ∃ (F : C.ParityFunctor (G).toAInfinity) (hobj : ∀ X, F.obj X = objects X),
      OwnCountFunctor H degree counts T j potential hsquare C F hobj :=
  exists_ownCountFunctor_of_componentEquations H degree counts T j potential hsquare C
    hdegree hpositive (countComponentEquations_of_mixedPositiveStasheff
      H degree counts T j potential hsquare C hdegree hsource hpositive)

end JainFirst.Floer.V5.AlgebraFunctor
