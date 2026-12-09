module

public import JainFirst.TwistedComplexCones
import all JainFirst.TwistedComplexCones
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexShifts
import all JainFirst.OneSidedTwistedComplex

/-!
# The finite extension filtration of twisted complexes

Convex restrictions inherit the Maurer–Cartan equation, since every increasing path between
vertices of a convex block stays in that block. Cutting off the last summand expresses a
nonempty twisted complex as a two-block extension.
-/

public noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}

/-- Restrict a twisted complex to a convex ordered set of its summands. -/
@[expose]
def restrictConvex (T : C.OneSidedTwistedComplex) {m : ℕ} (e : Fin m ↪o Fin T.length)
    (hc : ∀ a b t, t ∈ Icc (e a) (e b) → ∃ s, e s = t) :
    C.OneSidedTwistedComplex where
  length := m
  label := T.label ∘ e
  shift := T.shift ∘ e
  δ i j := T.δ (e i) (e j)
  triangular i j hij := T.triangular _ _ (e.monotone hij)
  degree i j := T.degree (e i) (e j)
  equation i j := by
    apply Q.inclusion_injective (T.label (e i)) (T.label (e j))
    rw [map_zero]
    calc
      _ = pathSum (operationOnPath C.m (T.label ∘ e))
          (includeMatrix (fun a b ↦ T.δ (e a) (e b))) i j :=
        (pathSum_maurerCartan C (T.label ∘ e) (fun a b ↦ T.δ (e a) (e b))
          (fun a b hab ↦ T.triangular _ _ (e.monotone hab)) i j).symm
      _ = pathSum (operationOnPath C.m T.label) (includeMatrix T.δ) (e i) (e j) :=
        (pathSum_on_embedding (operationOnPath C.m T.label) (includeMatrix T.δ)
          e i j (hc i j)).symm
      _ = 0 := by rw [pathSum_maurerCartan C T.label T.δ T.triangular, T.equation, map_zero]

/-- The initial segment of a one-sided twisted complex is again a twisted complex. -/
@[expose]
def initialSegment (T : C.OneSidedTwistedComplex) (n : ℕ) (hn : n ≤ T.length) :
    C.OneSidedTwistedComplex :=
  restrictConvex T
    { toFun i := ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
      inj' _ _ h := Fin.ext (congrArg (fun i : Fin T.length ↦ i.val) h)
      map_rel_iff' := Iff.rfl } (by
    intro a b t ht
    have hb : t.val ≤ b.val := (mem_Icc.mp ht).2
    exact ⟨⟨t.val, hb.trans_lt b.isLt⟩, Fin.ext rfl⟩)

/-- An initial segment of a complex built from one object is built from that object. -/
theorem builtFrom_initialSegment (T : C.OneSidedTwistedComplex) (A : O)
    (hT : T.BuiltFrom A) (n : ℕ) (hn : n ≤ T.length) : (T.initialSegment n hn).BuiltFrom A :=
  fun i ↦ hT ⟨i.val, lt_of_lt_of_le i.isLt hn⟩

set_option allowUnsafeReducibility true in
attribute [local reducible] restrictConvex initialSegment single

/-- Every nonempty twisted complex is an extension of its initial segment by its last
shifted summand. Both the Maurer–Cartan equation of the initial segment and the closedness of
the off-diagonal cochain follow from the equations of the given complex. -/
theorem exists_extension_of_length_succ (n : ℕ) (T : C.OneSidedTwistedComplex)
    (hLen : T.length = n + 1) :
    ∃ (T₀ : C.OneSidedTwistedComplex) (X : O) (s : ZMod 2)
      (f : HomCochains T₀ (single C X s))
      (hf : f ∈ homPiece T₀ (single C X s) 1)
      (hc : homDifferential T₀ (single C X s) f = 0),
      T₀.length = n ∧ extension T₀ (single C X s) f hf hc = T ∧
        ∀ A, T.BuiltFrom A → T₀.BuiltFrom A ∧ X = A := by
  cases T with
  | mk l L s δ htri hgrade hmc =>
    dsimp only at hLen
    subst l
    let T : C.OneSidedTwistedComplex := ⟨n + 1, L, s, δ, htri, hgrade, hmc⟩
    let P := T.initialSegment n (Nat.le_succ n)
    let S := single C (L (Fin.last n)) (s (Fin.last n))
    let f : HomCochains P S := fun i _ ↦ δ i.castSucc (Fin.last n)
    have hlabel : joinedLabel P S = L := by
      funext a
      obtain ⟨a, rfl⟩ :=
        (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).surjective a
      cases a with
      | inl i =>
        change joinedLabel P S (leftBlock n 1 i) = L (leftBlock n 1 i)
        rw [joinedLabel, blockLabels_left]
        rfl
      | inr j =>
        obtain rfl := Fin.fin_one_eq_zero j
        change joinedLabel P S (rightBlock n 1 0) = L (rightBlock n 1 0)
        rw [joinedLabel, blockLabels_right]
        rfl
    have hshift : joinedShift P S = s := by
      funext a
      obtain ⟨a, rfl⟩ :=
        (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)).surjective a
      cases a with
      | inl i =>
        change joinedShift P S (leftBlock n 1 i) = s (leftBlock n 1 i)
        rw [joinedShift, blockLabels_left]
        rfl
      | inr j =>
        obtain rfl := Fin.fin_one_eq_zero j
        change joinedShift P S (rightBlock n 1 0) = s (rightBlock n 1 0)
        rw [joinedShift, blockLabels_right]
        rfl
    have hmatrix : joinedMatrix P S f = includeMatrix δ := by
      apply blocks_ext (m := n) (n := 1)
      · intro i j
        rw [joinedMatrix, blocks_ll]
        rfl
      · intro i j
        obtain rfl := Fin.fin_one_eq_zero i
        obtain rfl := Fin.fin_one_eq_zero j
        rw [joinedMatrix, blocks_rr]
        change Q.ι _ _ 0 = Q.ι _ _ (δ (rightBlock n 1 0) (rightBlock n 1 0))
        rw [htri _ _ le_rfl, map_zero, map_zero]
      · intro i j
        obtain rfl := Fin.fin_one_eq_zero j
        rw [joinedMatrix, blocks_lr]
        rfl
      · intro i j
        rw [joinedMatrix, blocks_rl]
        symm
        change Q.ι _ _ (δ (rightBlock n 1 i) (leftBlock n 1 j)) = 0
        rw [htri _ _ (leftBlock_lt j i).le, map_zero]
    have hzero : pathSum (operationOnPath C.m (joinedLabel P S)) (joinedMatrix P S f) = 0 := by
      rw [hlabel, hmatrix]
      funext i j
      rw [pathSum_maurerCartan C L δ htri, hmc, map_zero]
      rfl
    have hc : homDifferential P S f = 0 := by
      rw [homDifferential_eq_matrix]
      funext i j
      apply Q.inclusion_injective (P.label i) (S.label j)
      simp only [Pi.zero_apply, map_zero]
      rw [joined_maurerCartan P S f] at hzero
      have h := congrFun (congrFun hzero (leftBlock P.length S.length i))
        (rightBlock P.length S.length j)
      simpa only [blocks_lr, leftRightInclusion, LinearMap.pi_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, Pi.zero_apply] using h
    have hf : f ∈ homPiece P S 1 := by
      apply (mem_homPiece_iff P S 1 f).mpr
      intro i j
      obtain rfl := Fin.fin_one_eq_zero j
      exact hgrade i.castSucc (Fin.last n)
    refine ⟨P, L (Fin.last n), s (Fin.last n), f, hf, hc, rfl, ?_, ?_⟩
    · apply eq_of_data
      · rfl
      · exact heq_of_eq hlabel
      · exact heq_of_eq hshift
      · exact heq_of_eq ((joinedCochains_inclusion P S f).trans hmatrix)
    · intro A hA
      exact ⟨builtFrom_initialSegment T A hA n (Nat.le_succ n), hA (Fin.last n)⟩

/-- Induction over the finite extension filtration, with no triangulated realization assumed.
The induction step uses the actual closed two-block extension from `extension`. -/
theorem extension_induction (P : C.OneSidedTwistedComplex → Prop)
    (hEmpty : P (empty C)) (hSingle : ∀ X s, P (single C X s))
    (hExtension : ∀ (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
      (hf : f ∈ homPiece T S 1) (hc : homDifferential T S f = 0),
      P T → P S → P (extension T S f hf hc)) (T : C.OneSidedTwistedComplex) : P T := by
  suffices ∀ n, ∀ T : C.OneSidedTwistedComplex, T.length = n → P T from this _ T rfl
  intro n
  induction n with
  | zero =>
    intro T hT
    have he : T = empty C := by
      cases T with
      | mk l L s δ htri hgrade hmc =>
        change l = 0 at hT
        subst l
        apply eq_of_data
        · rfl
        · exact heq_of_eq (funext fun i ↦ i.elim0)
        · exact heq_of_eq (funext fun i ↦ i.elim0)
        · exact heq_of_eq (funext fun i ↦ i.elim0)
    rwa [he]
  | succ n ih =>
    intro T hT
    obtain ⟨S, X, s, f, hf, hc, hS, he, -⟩ := exists_extension_of_length_succ n T hT
    rw [← he]
    exact hExtension S (single C X s) f hf hc (ih S hS) (hSingle X s)

/-- Induction for complexes built from one fixed object. Only shifted singletons of that
object occur in the base case; every step is an actual closed two-block extension. -/
theorem builtFrom_extension_induction (A : O) (P : C.OneSidedTwistedComplex → Prop)
    (hEmpty : P (empty C)) (hSingle : ∀ s, P (single C A s))
    (hExtension : ∀ (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
      (hf : f ∈ homPiece T S 1) (hc : homDifferential T S f = 0),
      P T → P S → P (extension T S f hf hc))
    (T : C.OneSidedTwistedComplex) (hT : T.BuiltFrom A) : P T := by
  suffices ∀ n, ∀ T : C.OneSidedTwistedComplex, T.length = n → T.BuiltFrom A → P T
    from this _ T rfl hT
  intro n
  induction n with
  | zero =>
    intro T hT _
    have he : T = empty C := by
      cases T with
      | mk l L s δ htri hgrade hmc =>
        change l = 0 at hT
        subst l
        apply eq_of_data
        · rfl
        · exact heq_of_eq (funext fun i ↦ i.elim0)
        · exact heq_of_eq (funext fun i ↦ i.elim0)
        · exact heq_of_eq (funext fun i ↦ i.elim0)
    rwa [he]
  | succ n ih =>
    intro T hT hA
    obtain ⟨S, X, s, f, hf, hc, hS, he, hBuilt⟩ := exists_extension_of_length_succ n T hT
    obtain ⟨hSA, hXA⟩ := hBuilt A hA
    subst X
    rw [← he]
    exact hExtension S (single C A s) f hf hc (ih S hS hSA) (hSingle s)

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
