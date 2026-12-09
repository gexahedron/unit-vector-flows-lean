module

public import JainFirst.BarSuffixIncomingWords
public import JainFirst.BarSuffixEndpointOperations
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.CurvedAInfinity
import all JainFirst.BarSuffixEndpointOperations
import all JainFirst.BarSuffixEndpointWords
import all JainFirst.BarSuffixIncomingWords
import all JainFirst.BarSuffixClosurePaths
import all JainFirst.BarSuffixClosureCoalgebra
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityBarPaths

/-!
# Incoming endpoint operations

An untwisted source leaves only the target-twisting terms of the Hom differential.
Reindexing the arity identifies these with a first marked input followed by a path
of target twisting entries.
-/

public noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}

omit [CharP K 2] in
private theorem extend_reindex (m : Q.Operations) {n k : ℕ} (h : n = k)
    (p : Fin (n + 1) → O) (q : Fin (k + 1) → O)
    (x : Fin n → Q.ambient) (y : Fin k → Q.ambient)
    (hp : ∀ i, p i = q (finCongr (congrArg (· + 1) h) i))
    (hx : ∀ i, x i = y (finCongr h i)) : m.extend p x = m.extend q y := by
  subst k
  have hp' : p = q := funext hp
  have hx' : x = y := funext hx
  rw [hp', hx']

private theorem differentialTerm_single_left_pos (X : O) (T : C.OneSidedTwistedComplex)
    (j : Fin T.length) {a b : ℕ} (ha : 0 < a)
    (before : Fin a → Fin 1) (after : Fin b → Fin T.length)
    (f : HomCochains (single C X 0) T) :
    differentialTerm (single C X 0) T (0 : Fin 1) j before after f = 0 := by
  unfold differentialTerm
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, MultilinearMap.toLinearMap_apply]
  apply Eq.trans (congrArg (Q.π X (T.label j)) ?_) (map_zero _)
  apply MultilinearMap.map_coord_zero _ (.inl ⟨0, ha⟩)
  simp only [Function.update_of_ne Sum.inl_ne_inr, Sum.elim_inl, single]
  change (Q.ι X X) (0 : Q.hom X X) = 0
  exact (Q.ι X X).map_zero

private theorem differentialTerm_single_left_zero (X : O) (T : C.OneSidedTwistedComplex)
    (j : Fin T.length) {b : ℕ} (before : Fin 0 → Fin 1)
    (after : Fin b → Fin T.length) (f : HomCochains (single C X 0) T) :
    differentialTerm (single C X 0) T (0 : Fin 1) j before after f =
      Q.π X (T.label j)
        (C.m.extend (Fin.cons X (T.label ∘ Fin.snoc after j))
          (Fin.cons
            (Q.ι _ _ (f (0 : Fin 1)
              ((Fin.snoc after j : Fin (b + 1) → Fin T.length) 0)))
            (fun e : Fin b ↦ Q.ι _ _
              (T.δ ((Fin.snoc after j : Fin (b + 1) → Fin T.length) e.castSucc)
                ((Fin.snoc after j : Fin (b + 1) → Fin T.length) e.succ))))) := by
  unfold differentialTerm
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, MultilinearMap.toLinearMap_apply,
    MultilinearMap.domDomCongr_apply]
  congr 1
  apply extend_reindex C.m (Nat.one_add b)
  · intro e
    obtain ⟨e, rfl⟩ := (finCongr (congrArg (· + 1) (Nat.one_add b))).symm.surjective e
    rw [Equiv.apply_symm_apply]
    induction e using Fin.cases with
    | zero =>
      have he : (finCongr (Nat.add_assoc 1 b 1))
          ((finCongr (congrArg (· + 1) (Nat.one_add b))).symm 0) =
            Fin.castAdd (b + 1) (0 : Fin 1) := Fin.ext rfl
      simp only [Function.comp_apply, he, Fin.append_left, Fin.cons_zero]
      rfl
    | succ e =>
      have he : (finCongr (Nat.add_assoc 1 b 1))
          ((finCongr (congrArg (· + 1) (Nat.one_add b))).symm e.succ) =
            Fin.natAdd 1 e := by
        apply Fin.ext
        change e.val + 1 = 1 + e.val
        omega
      simp only [Function.comp_apply, he, Fin.append_right, Fin.cons_succ]
  · intro e
    obtain ⟨e, rfl⟩ := (finCongr (Nat.one_add b)).symm.surjective e
    rw [Equiv.apply_symm_apply]
    induction e using Fin.cases with
    | zero =>
      have he : (finCongr (Nat.one_add b)).symm 0 =
          Fin.oneSlotEquiv 0 b (.inr (.inl ())) := by
        apply Fin.ext
        simp [Fin.oneSlotEquiv_middle_val]
      rw [he, Equiv.symm_apply_apply, Function.update_self, Fin.cons_zero]
      rfl
    | succ e =>
      have he : (finCongr (Nat.one_add b)).symm e.succ =
          Fin.oneSlotEquiv 0 b (.inr (.inr e)) := by
        apply Fin.ext
        change e.val + 1 = (Fin.oneSlotEquiv 0 b (.inr (.inr e))).val
        rw [Fin.oneSlotEquiv_suffix_val]
        omega
      rw [he, Equiv.symm_apply_apply,
        Function.update_of_ne (by simp :
          (.inr (.inr e) : Fin 0 ⊕ (Unit ⊕ Fin b)) ≠ .inr (.inl ())), Fin.cons_succ]
      rfl

/-- The Hom differential from one untwisted summand has only target-twisting terms. -/
theorem homDifferential_from_single (X : O) (T : C.OneSidedTwistedComplex)
    (f : HomCochains (single C X 0) T) (i : Fin (single C X 0).length) (j : Fin T.length) :
    homDifferential (single C X 0) T f i j =
      Q.π ((single C X 0).label i) (T.label j)
        (∑ b : Fin (T.length + 1), ∑ after : Fin b.val → Fin T.length,
          C.m.extend (Fin.cons ((single C X 0).label i) (T.label ∘ Fin.snoc after j))
            (Fin.cons
              (Q.ι _ _ (f i ((Fin.snoc after j : Fin (b.val + 1) → Fin T.length) 0)))
              (fun e : Fin b.val ↦ Q.ι _ _
                (T.δ ((Fin.snoc after j : Fin (b.val + 1) → Fin T.length) e.castSucc)
                  ((Fin.snoc after j : Fin (b.val + 1) → Fin T.length) e.succ))))) := by
  obtain rfl := Fin.fin_one_eq_zero i
  simp only [homDifferential, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]
  change (∑ a : Fin 2, ∑ b : Fin (T.length + 1),
    ∑ before : Fin a.val → Fin 1, ∑ after : Fin b.val → Fin T.length,
      differentialTerm (single C X 0) T (0 : Fin 1) j before after f) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one,
    differentialTerm_single_left_pos X T j (a := 1) (by decide), Finset.sum_const_zero,
    add_zero, differentialTerm_single_left_zero, Fintype.sum_unique]
  rfl

end JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace JainFirst.AInfinityCategory.TwoSidedBar

open TauCeti ReducedTensorWords

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (X A Y : O)

private def incomingPathWord {l : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (f : Fin l → M) (r : Fin l → Fin l → M) (j : Fin l)
    {n : ℕ} (mid : Fin n → Fin l) : ReducedTensorWords K M :=
  let p : Fin (n + 1) → Fin l := Fin.snoc mid j
  of K M ⟨n + 1, by omega⟩ (PiTensorProduct.tprod K
    (Fin.cons (f (p 0)) (fun e : Fin n ↦ r (p e.castSucc) (p e.succ))))

omit [CharP K 2] in
private theorem incomingPathWord_zero {l : ℕ} {M : Type*}
    [AddCommGroup M] [Module K M] (f : Fin l → M) (r : Fin l → Fin l → M)
    (j : Fin l) (mid : Fin 0 → Fin l) :
    incomingPathWord (K := K) f r j mid = ofLetter K M (f j) := by
  rw [incomingPathWord, ofLetter_eq_of_tprod]
  congr 2
  funext e
  fin_cases e
  rfl

omit [CharP K 2] in
private theorem incomingPathWord_cons {l : ℕ} {M : Type*}
    [AddCommGroup M] [Module K M] (f : Fin l → M) (r : Fin l → Fin l → M)
    (i j : Fin l) {n : ℕ} (mid : Fin n → Fin l) :
    incomingPathWord (K := K) f r j (Fin.cons i mid) =
      prepend K M (f i) (matrixPathWord r i j mid) := by
  rw [incomingPathWord, matrixPathWord, prepend_of_tprod]
  simp only [← Fin.cons_snoc_eq_snoc_cons]
  rfl

/-- The incoming operation with exactly `n` target twists after its first arrow. -/
def incomingOperation {l : ℕ} (f : Fin l → Q.hom X A)
    (r : Fin l → Fin l → Q.hom A A) (n : ℕ) (j : Fin l) : Q.hom X A :=
  Q.π X A (∑ mid : Fin n → Fin l,
    let p : Fin (n + 1) → Fin l := Fin.snoc mid j
    C.m.extend (Fin.cons X (fun _ : Fin (n + 1) ↦ A))
      (Fin.cons (Q.ι X A (f (p 0)))
        (fun e : Fin n ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))))

private theorem taylor_incomingPathWord {l n : ℕ}
    (f : Fin l → Q.hom X A) (r : Fin l → Fin l → Q.hom A A)
    (j : Fin l) (mid : Fin n → Fin l) :
    (BarPaths.taylor C (label X A Y)
      (incomingPathWord
        (fun a ↦ BarPaths.edgeIn (label X A Y) (0, 1) (f a))
        (fun a c ↦ BarPaths.edgeIn (label X A Y) (1, 1) (r a c)) j mid)) (0, 1) =
      let p : Fin (n + 1) → Fin l := Fin.snoc mid j
      Q.π X A (C.m.extend (Fin.cons X (fun _ : Fin (n + 1) ↦ A))
        (Fin.cons (Q.ι X A (f (p 0)))
          (fun e : Fin n ↦ Q.ι A A (r (p e.castSucc) (p e.succ))))) := by
  let p : Fin (n + 1) → Fin l := Fin.snoc mid j
  let tags : Fin (n + 1 + 1) → Fin 3 := Fin.cons 0 (fun _ ↦ 1)
  let a : Fin (n + 1) → BarPaths.Edges (Q := Q) (label X A Y) :=
    Fin.cons (BarPaths.edgeIn (label X A Y) (0, 1) (f (p 0)))
      (fun e : Fin n ↦ BarPaths.edgeIn (label X A Y) (1, 1)
        (r (p e.castSucc) (p e.succ)))
  have hc (e : Fin (n + 1)) : tags e.succ = 1 := Fin.cons_succ ..
  have h₀ : tags 0 = 0 := Fin.cons_zero ..
  have hl : tags (Fin.last (n + 1)) = 1 := by rw [← Fin.succ_last]; exact hc _
  have he₀ : BarPaths.edge tags (0 : Fin (n + 1)) = (0, 1) :=
    Prod.ext h₀ (hc 0)
  have hes (e : Fin n) : BarPaths.edge tags e.succ = (1, 1) := by
    apply Prod.ext
    · change tags (e.succ.castSucc) = 1
      rw [show e.succ.castSucc = e.castSucc.succ from Fin.ext rfl]
      exact hc _
    · change tags e.succ.succ = 1
      exact hc e.succ
  have ha : ∀ e, BarPaths.edgeIn (label X A Y) (BarPaths.edge tags e)
      (a e (BarPaths.edge tags e)) = a e := by
    intro e
    induction e using Fin.cases with
    | zero => rw [he₀]; simp [a, BarPaths.edgeIn]
    | succ e => rw [hes]; simp [a, BarPaths.edgeIn]
  have ht := taylor_path_extend C X A Y (by omega : 0 < n + 1) tags a ha
  rw [h₀, hl] at ht
  have hv : label X A Y ∘ tags = Fin.cons X (fun _ : Fin (n + 1) ↦ A) := by
    funext e
    induction e using Fin.cases with
    | zero => simp only [Function.comp_apply, h₀, Fin.cons_zero]; rfl
    | succ e => simp only [Function.comp_apply, hc, Fin.cons_succ]; rfl
  rw [hv] at ht
  have hi : (fun e : Fin (n + 1) ↦ Q.ι _ _ (a e (BarPaths.edge tags e))) =
      Fin.cons (Q.ι X A (f (p 0)))
        (fun e : Fin n ↦ Q.ι A A (r (p e.castSucc) (p e.succ))) := by
    funext e
    induction e using Fin.cases with
    | zero => rw [he₀]; simp [a, BarPaths.edgeIn]
    | succ e => rw [hes]; simp [a, BarPaths.edgeIn]
  rw [hi] at ht
  exact ht

private theorem incomingOperation_zero {l : ℕ} (f : Fin l → Q.hom X A)
    (r : Fin l → Fin l → Q.hom A A) (j : Fin l) :
    incomingOperation C X A f r 0 j = C.m.differential X A (f j) := by
  rw [incomingOperation, Fintype.sum_unique]
  let p : Fin 1 → Fin l := Fin.snoc default j
  have hv : Fin.cons X (fun _ : Fin 1 ↦ A) = ![X, A] := by
    funext e
    fin_cases e <;> rfl
  have hi : Fin.cons (Q.ι X A (f (p 0)))
      (fun e : Fin 0 ↦ Q.ι A A (r (p e.castSucc) (p e.succ))) = ![Q.ι X A (f j)] := by
    funext e
    fin_cases e; rfl
  change Q.π X A (C.m.extend (Fin.cons X (fun _ : Fin 1 ↦ A))
    (Fin.cons (Q.ι X A (f (p 0)))
      (fun e : Fin 0 ↦ Q.ι A A (r (p e.castSucc) (p e.succ))))) = _
  rw [hv, hi, ParityLinearQuiver.Operations.extend_one, Q.π_ι]

private theorem incomingOperation_eq_taylor_sum {l n : ℕ}
    (f : Fin l → Q.hom X A) (r : Fin l → Fin l → Q.hom A A) (j : Fin l) :
    incomingOperation C X A f r n j =
      ∑ mid : Fin n → Fin l,
        (BarPaths.taylor C (label X A Y)
          (incomingPathWord
            (fun a ↦ BarPaths.edgeIn (label X A Y) (0, 1) (f a))
            (fun a c ↦ BarPaths.edgeIn (label X A Y) (1, 1) (r a c)) j mid)) (0, 1) := by
  simp only [incomingOperation, map_sum, taylor_incomingPathWord]

/-- Incoming deletion paths evaluate to the actual bar-prefix action coefficient. -/
theorem sum_incomingOperation_suffixDeletion {N l : ℕ}
    (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))
    (hr : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0)
    (z : Chains (Q := Q) X A Y) (hz : z ∈ lengthFiltration X A Y N) (j : Fin l) :
    (∑ n : Fin (l + 1), incomingOperation C X A
      (suffixInput X A Y b z) (suffixDeletion X A Y b) n.val j) =
        rightCoordinate b j (evaluateBarPrefixes X A Y C N z) := by
  rw [← taylor_incomingPrefixWord X A Y b C z j,
    incomingPrefixWord_eq_paths X A Y b hr z hz j, Fin.sum_univ_succ]
  simp only [incomingOperation_eq_taylor_sum C X A Y,
    Fin.val_zero, Fin.val_succ, incomingPathWord_zero, Fintype.sum_unique,
    map_add, map_sum, Pi.add_apply, Finset.sum_apply]
  congr 1
  simp only [matrixWordSum, matrixWordPower, map_sum, Finset.sum_apply]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [← (Fin.consEquiv (fun _ : Fin (n.val + 1) ↦ Fin l)).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, incomingPathWord_cons]

end JainFirst.AInfinityCategory.TwoSidedBar
