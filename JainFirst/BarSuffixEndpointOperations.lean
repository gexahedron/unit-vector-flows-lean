module

public import JainFirst.BarSuffixEndpointWords
import all JainFirst.BarSuffixEndpointWords
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityBarPaths
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityBarFactorization

/-!
# Endpoint operations for the suffix construction

When an endpoint is a single untwisted object, only twists at the other endpoint occur
in the Hom differential. We record the resulting finite formula explicitly.
-/

public noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}

private theorem differentialTerm_single_right_pos (T : C.OneSidedTwistedComplex) (Y : O)
    (i : Fin T.length) {a b : ℕ} (hb : 0 < b)
    (before : Fin a → Fin T.length) (after : Fin b → Fin 1)
    (g : HomCochains T (single C Y 0)) :
    differentialTerm T (single C Y 0) i (0 : Fin 1) before after g = 0 := by
  unfold differentialTerm
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, MultilinearMap.toLinearMap_apply]
  apply Eq.trans (congrArg (Q.π (T.label i) Y) ?_) (map_zero _)
  apply MultilinearMap.map_coord_zero _ (.inr (.inr ⟨0, hb⟩))
  simp only [Function.update_of_ne (by simp :
    (.inr (.inr (⟨0, hb⟩ : Fin b)) : Fin a ⊕ (Unit ⊕ Fin b)) ≠ .inr (.inl ())),
    Sum.elim_inr, single]
  change (Q.ι Y Y) (0 : Q.hom Y Y) = 0
  exact (Q.ι Y Y).map_zero

private theorem differentialTerm_single_right_zero (T : C.OneSidedTwistedComplex) (Y : O)
    (i : Fin T.length) {a : ℕ} (before : Fin a → Fin T.length)
    (after : Fin 0 → Fin 1) (g : HomCochains T (single C Y 0)) :
    differentialTerm T (single C Y 0) i (0 : Fin 1) before after g =
      Q.π (T.label i) Y
        (C.m.extend (Fin.snoc (T.label ∘ Fin.cons i before) Y)
          (Fin.snoc
            (fun e : Fin a ↦ Q.ι _ _
              (T.δ ((Fin.cons i before : Fin (a + 1) → Fin T.length) e.castSucc)
                ((Fin.cons i before : Fin (a + 1) → Fin T.length) e.succ)))
            (Q.ι _ _ (g
              ((Fin.cons i before : Fin (a + 1) → Fin T.length) (Fin.last a))
                (0 : Fin 1))))) := by
  unfold differentialTerm
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, MultilinearMap.toLinearMap_apply,
    MultilinearMap.domDomCongr_apply]
  have hLabel :
      (Fin.append (T.label ∘ Fin.cons i before)
        ((single C Y 0).label ∘ Fin.snoc after (0 : Fin 1))) ∘
          finCongr (Nat.add_assoc (a + 1) 0 1) =
        Fin.snoc (T.label ∘ Fin.cons i before) Y := by
    funext e
    induction e using Fin.lastCases with
    | last =>
      have he : (finCongr (Nat.add_assoc (a + 1) 0 1)) (Fin.last (a + 1)) =
          Fin.natAdd (a + 1) (0 : Fin 1) := Fin.ext (by simp)
      simp only [Function.comp_apply, he, Fin.append_right, Fin.snoc_last]
      rfl
    | cast e =>
      have he : (finCongr (Nat.add_assoc (a + 1) 0 1)) e.castSucc =
          Fin.castAdd 1 e := Fin.ext rfl
      simp only [Function.comp_apply, he, Fin.append_left, Fin.snoc_castSucc]
  rw [hLabel]
  congr 2
  funext e
  obtain ⟨e, rfl⟩ := (Fin.oneSlotEquiv a 0).surjective e
  rw [Equiv.symm_apply_apply]
  rcases e with e | (⟨⟩ | e)
  · rw [Function.update_of_ne Sum.inl_ne_inr]
    have he : Fin.oneSlotEquiv a 0 (.inl e) = e.castSucc :=
      Fin.ext (Fin.oneSlotEquiv_inl_val ..)
    simp only [he, Fin.snoc_castSucc, Sum.elim_inl]
  · rw [Function.update_self]
    have he : Fin.oneSlotEquiv a 0 (.inr (.inl ())) = Fin.last a :=
      Fin.ext (Fin.oneSlotEquiv_middle_val ..)
    simp only [he, Fin.snoc_last]
    congr 1
  · exact e.elim0

/-- The Hom differential to one untwisted summand has only the source-twisting terms. -/
theorem homDifferential_to_single (T : C.OneSidedTwistedComplex) (Y : O)
    (g : HomCochains T (single C Y 0)) (i : Fin T.length)
    (j : Fin (single C Y 0).length) :
    homDifferential T (single C Y 0) g i j =
      Q.π (T.label i) ((single C Y 0).label j)
        (∑ a : Fin (T.length + 1), ∑ before : Fin a.val → Fin T.length,
          C.m.extend (Fin.snoc (T.label ∘ Fin.cons i before) ((single C Y 0).label j))
            (Fin.snoc
              (fun e : Fin a.val ↦ Q.ι _ _
                (T.δ ((Fin.cons i before : Fin (a.val + 1) → Fin T.length) e.castSucc)
                  ((Fin.cons i before : Fin (a.val + 1) → Fin T.length) e.succ)))
              (Q.ι _ _ (g
                ((Fin.cons i before : Fin (a.val + 1) → Fin T.length) (Fin.last a.val)) j)))) := by
  obtain rfl := Fin.fin_one_eq_zero j
  simp only [homDifferential, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ k : Fin 2, ∑ before : Fin a.val → Fin T.length,
    ∑ after : Fin k.val → Fin 1,
      differentialTerm T (single C Y 0) i (0 : Fin 1) before after g) =
    ∑ before : Fin a.val → Fin T.length,
      Q.π (T.label i) Y
        (C.m.extend (Fin.snoc (T.label ∘ Fin.cons i before) Y)
          (Fin.snoc (fun e : Fin a.val ↦ Q.ι _ _
            (T.δ ((Fin.cons i before : Fin (a.val + 1) → Fin T.length) e.castSucc)
              ((Fin.cons i before : Fin (a.val + 1) → Fin T.length) e.succ)))
            (Q.ι _ _ (g
              ((Fin.cons i before : Fin (a.val + 1) → Fin T.length) (Fin.last a.val))
                (0 : Fin 1)))))
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one,
    differentialTerm_single_right_pos T Y i (b := 1) (by decide),
    Finset.sum_const_zero, add_zero, differentialTerm_single_right_zero, Fintype.sum_unique]

end JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace JainFirst.AInfinityCategory.TwoSidedBar

open TauCeti ReducedTensorWords

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (X A Y : O)

private theorem taylor_path_extend {n : ℕ} (hn : 0 < n)
    (p : Fin (n + 1) → Fin 3) (a : Fin n → BarPaths.Edges (Q := Q) (label X A Y))
    (ha : ∀ e, BarPaths.edgeIn (label X A Y) (BarPaths.edge p e)
      (a e (BarPaths.edge p e)) = a e) :
    (BarPaths.taylor C (label X A Y) (of K _ ⟨n, hn⟩ (PiTensorProduct.tprod K a)))
        (p 0, p (Fin.last n)) =
      Q.π ((label X A Y) (p 0)) ((label X A Y) (p (Fin.last n)))
        (C.m.extend (label X A Y ∘ p)
          (fun e ↦ Q.ι _ _ (a e (BarPaths.edge p e)))) := by
  let x : BarPaths.Tuple (Q := Q) (label X A Y) p := fun e ↦ a e (BarPaths.edge p e)
  have hw : of K _ ⟨n, hn⟩ (PiTensorProduct.tprod K a) =
      BarPaths.word (label X A Y) hn p x := by
    unfold BarPaths.word
    congr 2
    exact (funext ha).symm
  rw [hw, BarPaths.taylor_word]
  change BarPaths.edgeIn (label X A Y) (p 0, p (Fin.last n))
    (C.m n (label X A Y ∘ p) x) (p 0, p (Fin.last n)) =
    Q.π _ _ (C.m.extend (label X A Y ∘ p)
      (fun e ↦ Q.ι ((label X A Y ∘ p) e.castSucc)
        ((label X A Y ∘ p) e.succ) (x e)))
  rw [ParityLinearQuiver.Operations.extend_included]
  simp only [Function.comp_apply, Q.π_ι, BarPaths.edgeIn,
    LinearMap.single_apply, Pi.single_eq_same]

/-- The outgoing operation with exactly `n` twisting entries before its last arrow. -/
def outgoingOperation {l : ℕ} (r : Fin l → Fin l → Q.hom A A)
    (g : Fin l → Q.hom A Y) (n : ℕ) (i : Fin l) : Q.hom A Y :=
  Q.π A Y (∑ mid : Fin n → Fin l,
    let p : Fin (n + 1) → Fin l := Fin.cons i mid
    C.m.extend (Fin.snoc (fun _ : Fin (n + 1) ↦ A) Y)
      (Fin.snoc (fun e : Fin n ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))
        (Q.ι A Y (g (p (Fin.last n))))))

private theorem taylor_outgoingPathWord {l n : ℕ}
    (r : Fin l → Fin l → Q.hom A A) (g : Fin l → Q.hom A Y) (i : Fin l)
    (mid : Fin n → Fin l) :
    (BarPaths.taylor C (label X A Y)
      (outgoingPathWord
        (fun a c ↦ BarPaths.edgeIn (label X A Y) (1, 1) (r a c))
        (fun a ↦ BarPaths.edgeIn (label X A Y) (1, 2) (g a)) i mid)) (1, 2) =
      let p : Fin (n + 1) → Fin l := Fin.cons i mid
      Q.π A Y (C.m.extend (Fin.snoc (fun _ : Fin (n + 1) ↦ A) Y)
        (Fin.snoc (fun e : Fin n ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))
          (Q.ι A Y (g (p (Fin.last n)))))) := by
  let p : Fin (n + 1) → Fin l := Fin.cons i mid
  let tags : Fin (n + 1 + 1) → Fin 3 := Fin.snoc (fun _ ↦ 1) 2
  let a : Fin (n + 1) → BarPaths.Edges (Q := Q) (label X A Y) :=
    Fin.snoc (fun e : Fin n ↦ BarPaths.edgeIn (label X A Y) (1, 1)
      (r (p e.castSucc) (p e.succ)))
      (BarPaths.edgeIn (label X A Y) (1, 2) (g (p (Fin.last n))))
  have hc (e : Fin (n + 1)) : tags e.castSucc = 1 := Fin.snoc_castSucc ..
  have hl : tags (Fin.last (n + 1)) = 2 := Fin.snoc_last ..
  have h₀ : tags 0 = 1 := hc 0
  have ha : ∀ e, BarPaths.edgeIn (label X A Y) (BarPaths.edge tags e)
      (a e (BarPaths.edge tags e)) = a e := by
    intro e
    induction e using Fin.lastCases with
    | last =>
      have he : BarPaths.edge tags (Fin.last n) = (1, 2) := by
        apply Prod.ext
        · exact hc _
        · change tags ((Fin.last n).succ) = 2
          rw [Fin.succ_last]
          exact hl
      rw [he]
      simp [a, BarPaths.edgeIn]
    | cast e =>
      have he : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
      have het : BarPaths.edge tags e.castSucc = (1, 1) := by
        apply Prod.ext
        · exact hc _
        · change tags (e.castSucc.succ) = 1
          rw [he]
          exact hc _
      rw [het]
      simp [a, BarPaths.edgeIn]
  have ht := taylor_path_extend C X A Y (by omega : 0 < n + 1) tags a ha
  rw [h₀, hl] at ht
  have hv : label X A Y ∘ tags = Fin.snoc (fun _ : Fin (n + 1) ↦ A) Y := by
    funext e
    induction e using Fin.lastCases with
    | last => simp only [Function.comp_apply, hl, Fin.snoc_last]; rfl
    | cast e => simp only [Function.comp_apply, hc, Fin.snoc_castSucc]; rfl
  rw [hv] at ht
  have hi : (fun e : Fin (n + 1) ↦ Q.ι _ _ (a e (BarPaths.edge tags e))) =
      Fin.snoc (fun e : Fin n ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))
        (Q.ι A Y (g (p (Fin.last n)))) := by
    funext e
    induction e using Fin.lastCases with
    | last =>
      have he : BarPaths.edge tags (Fin.last n) = (1, 2) := by
        apply Prod.ext
        · exact hc _
        · change tags ((Fin.last n).succ) = 2
          rw [Fin.succ_last]
          exact hl
      rw [he]
      simp [a, BarPaths.edgeIn]
    | cast e =>
      have he : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
      have het : BarPaths.edge tags e.castSucc = (1, 1) := by
        apply Prod.ext
        · exact hc _
        · change tags (e.castSucc.succ) = 1
          rw [he]
          exact hc _
      rw [het]
      simp [a, BarPaths.edgeIn]
  rw [hi] at ht
  exact ht

/-- Evaluating the outgoing deletion paths evaluates the whole suffix word. -/
theorem sum_outgoingOperation_suffixDeletion {N l : ℕ}
    (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))
    (hr : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0) (i : Fin l) :
    (∑ n : Fin (l + 1), outgoingOperation C A Y (suffixDeletion X A Y b)
      (fun i ↦ suffixOutput X A Y N (b i)) n.val i) =
        (BarPaths.taylor C (label X A Y) (b i).val) (1, 2) := by
  rw [suffix_word_eq_sum_outgoingPathWord X A Y b hr i]
  simp only [map_sum, Finset.sum_apply, taylor_outgoingPathWord, outgoingOperation]

end JainFirst.AInfinityCategory.TwoSidedBar
