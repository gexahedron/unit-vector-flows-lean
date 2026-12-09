module

public import JainFirst.BarSuffixIncomingWords
public import JainFirst.BarSuffixEndpointOperations
import all JainFirst.BarSuffixEndpointWords
import all JainFirst.BarSuffixEndpointOperations
import all JainFirst.ParityBarFactorization
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityBarPaths
import all JainFirst.BarSuffixEquationsUnits
import all JainFirst.OneSidedTwistedComplex
import all TauCeti.LinearAlgebra.TensorCoalgebra.Basic

/-!
# Three-part path evaluation for suffix factorizations

The first arrow, deletion path, and last arrow form the full two-sided bar word.
Strict units remove scalar differential entries from the internal twisting slots.
-/

public noncomputable section

open TauCeti ReducedTensorWords
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (X A Y : O)

private def endpointOperation {l : ℕ} (f : Fin l → Q.hom X A)
    (r : Fin l → Fin l → Q.hom A A) (g : Fin l → Q.hom A Y) (n : ℕ) : Q.hom X Y :=
  Q.π X Y (∑ i, ∑ mid : Fin n → Fin l,
    let p : Fin (n + 1) → Fin l := Fin.cons i mid
    C.m.extend (Fin.cons X (Fin.snoc (fun _ : Fin (n + 1) ↦ A) Y))
      (Fin.cons (Q.ι X A (f i))
        (Fin.snoc (fun e : Fin n ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))
          (Q.ι A Y (g (p (Fin.last n)))))))

private theorem taylor_endpoint_path {l n : ℕ}
    (f : Fin l → Q.hom X A) (r : Fin l → Fin l → Q.hom A A)
    (g : Fin l → Q.hom A Y) (i : Fin l) (mid : Fin n → Fin l) :
    (BarPaths.taylor C (label X A Y)
      (prepend K _ (BarPaths.edgeIn (label X A Y) (0, 1) (f i))
        (outgoingPathWord
          (fun a c ↦ BarPaths.edgeIn (label X A Y) (1, 1) (r a c))
          (fun a ↦ BarPaths.edgeIn (label X A Y) (1, 2) (g a)) i mid))) (0, 2) =
      let p : Fin (n + 1) → Fin l := Fin.cons i mid
      Q.π X Y (C.m.extend (Fin.cons X (Fin.snoc (fun _ : Fin (n + 1) ↦ A) Y))
        (Fin.cons (Q.ι X A (f i))
          (Fin.snoc (fun e : Fin n ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))
            (Q.ι A Y (g (p (Fin.last n))))))) := by
  let p : Fin (n + 1) → Fin l := Fin.cons i mid
  let tags : Fin (n + 2 + 1) → Fin 3 :=
    Fin.cons 0 (Fin.snoc (fun _ : Fin (n + 1) ↦ 1) 2)
  let a : Fin (n + 2) → BarPaths.Edges (Q := Q) (label X A Y) :=
    Fin.cons (BarPaths.edgeIn (label X A Y) (0, 1) (f i))
      (Fin.snoc (fun e : Fin n ↦ BarPaths.edgeIn (label X A Y) (1, 1)
        (r (p e.castSucc) (p e.succ)))
          (BarPaths.edgeIn (label X A Y) (1, 2) (g (p (Fin.last n)))))
  have h₀ : tags 0 = 0 := Fin.cons_zero ..
  have hc (e : Fin (n + 1)) : tags e.castSucc.succ = 1 := by
    simp only [tags, Fin.cons_succ, Fin.snoc_castSucc]
  have hl : tags (Fin.last (n + 2)) = 2 := by
    rw [← Fin.succ_last]
    simp only [tags, Fin.cons_succ, Fin.snoc_last]
  have he₀ : BarPaths.edge tags (0 : Fin (n + 2)) = (0, 1) := Prod.ext h₀ (hc 0)
  have hel : BarPaths.edge tags (Fin.last n).succ = (1, 2) := by
    apply Prod.ext
    · exact hc (Fin.last n)
    · change tags (Fin.last n).succ.succ = 2
      rw [Fin.succ_last, Fin.succ_last]
      exact hl
  have hem (e : Fin n) : BarPaths.edge tags e.castSucc.succ = (1, 1) := by
    apply Prod.ext
    · exact hc e.castSucc
    · exact hc e.succ
  have ha : ∀ e, BarPaths.edgeIn (label X A Y) (BarPaths.edge tags e)
      (a e (BarPaths.edge tags e)) = a e := by
    intro e
    induction e using Fin.cases with
    | zero => rw [he₀]; simp [a, BarPaths.edgeIn]
    | succ e =>
      induction e using Fin.lastCases with
      | last => rw [hel]; simp [a, BarPaths.edgeIn]
      | cast e => rw [hem]; simp [a, BarPaths.edgeIn]
  have ht := taylor_path_extend C X A Y (by omega : 0 < n + 2) tags a ha
  rw [h₀, hl] at ht
  have hv : label X A Y ∘ tags =
      Fin.cons X (Fin.snoc (fun _ : Fin (n + 1) ↦ A) Y) := by
    funext e
    induction e using Fin.cases with
    | zero => simp only [Function.comp_apply, h₀, Fin.cons_zero]; rfl
    | succ e =>
      induction e using Fin.lastCases with
      | last =>
        have htag : tags (Fin.last (n + 1)).succ = 2 := by
          rw [Fin.succ_last]
          exact hl
        simp only [Function.comp_apply, htag, Fin.cons_succ, Fin.snoc_last]
        rfl
      | cast e =>
        simp only [Function.comp_apply, hc, Fin.cons_succ, Fin.snoc_castSucc]
        rfl
  rw [hv] at ht
  have hi : (fun e : Fin (n + 2) ↦ Q.ι _ _ (a e (BarPaths.edge tags e))) =
      Fin.cons (Q.ι X A (f i))
        (Fin.snoc (fun e : Fin n ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))
          (Q.ι A Y (g (p (Fin.last n))))) := by
    funext e
    induction e using Fin.cases with
    | zero => rw [he₀]; simp [a, BarPaths.edgeIn]
    | succ e =>
      induction e using Fin.lastCases with
      | last => rw [hel]; simp [a, BarPaths.edgeIn]
      | cast e => rw [hem]; simp [a, BarPaths.edgeIn]
  rw [hi] at ht
  rw [outgoingPathWord, prepend_of_tprod]
  exact ht

private theorem sum_endpointOperation_eq_evaluate {N l : ℕ}
    (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))
    (hr : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0)
    (z : Chains (Q := Q) X A Y) (hz : z ∈ lengthFiltration X A Y N) :
    (∑ n : Fin (l + 1), endpointOperation C X A Y (suffixInput X A Y b z)
      (suffixDeletion X A Y b) (fun i ↦ suffixOutput X A Y N (b i)) n.val) =
        evaluate C X A Y z := by
  rw [evaluate_eq_sum_endpoint_paths X A Y b C hr z hz]
  simp only [endpointOperation, map_sum, taylor_endpoint_path]
  rw [Finset.sum_comm]

private theorem endpointOperation_suffixTwisting {N l : ℕ}
    (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))
    {unit : Q.hom A A} (h : StrictUnitEquations C A unit)
    (f : Fin l → Q.hom X A) (g : Fin l → Q.hom A Y) (n : ℕ) :
    endpointOperation C X A Y f (suffixTwisting X A Y C b unit) g n =
      endpointOperation C X A Y f (suffixDeletion X A Y b) g n := by
  classical
  unfold endpointOperation
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro mid _
  let p : Fin (n + 1) → Fin l := Fin.cons i mid
  cases n with
  | zero => congr 1
  | succ n =>
    let slots := (Finset.univ.erase (0 : Fin (n + 1 + 2))).erase (Fin.last (n + 1 + 1))
    let a : Fin (n + 1 + 2) → K := Fin.cons 0
      (Fin.snoc (fun e : Fin (n + 1) ↦ suffixScalar C X A Y b
        (p e.castSucc) (p e.succ)) 0)
    let x : Fin (n + 1 + 2) → Q.ambient := Fin.cons (Q.ι X A (f i))
      (Fin.snoc (fun e : Fin (n + 1) ↦ Q.ι A A
        (suffixDeletion X A Y b (p e.castSucc) (p e.succ)))
          (Q.ι A Y (g (p (Fin.last (n + 1))))))
    let labels : Fin (n + 1 + 2 + 1) → O :=
      Fin.cons X (Fin.snoc (fun _ : Fin (n + 1 + 1) ↦ A) Y)
    have hs : ∀ e ∈ slots, labels e.castSucc = A ∧ labels e.succ = A := by
      intro e he
      have he₁ := (Finset.mem_erase.mp he).1
      have he₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      induction e using Fin.cases with
      | zero => exact (he₀ rfl).elim
      | succ e =>
        induction e using Fin.lastCases with
        | last => exact (he₁ (Fin.succ_last _)).elim
        | cast e =>
          have h₁ : e.castSucc.succ.castSucc = e.castSucc.castSucc.succ := Fin.ext rfl
          have h₂ : e.castSucc.succ.succ = e.succ.castSucc.succ := Fin.ext rfl
          simpa only [labels, h₁, h₂, Fin.cons_succ, Fin.snoc_castSucc] using
            (show A = A ∧ A = A from ⟨rfl, rfl⟩)
    have hh := higher_remove_scalar_units C A h (by omega : 3 ≤ n + 1 + 2)
      labels slots hs a x
    have hi : slots.piecewise (fun e ↦ a e • Q.ι A A unit + x e) x =
        Fin.cons (Q.ι X A (f i))
          (Fin.snoc (fun e : Fin (n + 1) ↦ Q.ι A A
            (suffixTwisting X A Y C b unit (p e.castSucc) (p e.succ)))
              (Q.ι A Y (g (p (Fin.last (n + 1)))))) := by
      funext e
      induction e using Fin.cases with
      | zero => simp [slots, a, x]
      | succ e =>
        induction e using Fin.lastCases with
        | last => simp [slots, a, x, Fin.succ_last]
        | cast e => simp [slots, a, x, suffixTwisting_eq, map_add, map_smul]
    rw [hi] at hh
    exact hh

end JainFirst.AInfinityCategory.TwoSidedBar

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (A X : O)
  {N l : ℕ} (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A X N))
  (s : Fin l → ZMod 2) (unit : Q.hom A A)
  (hTri : ∀ i j, j ≤ i → suffixTwisting X A X C b unit i j = 0)
  (hDegree : ∀ i j, suffixTwisting X A X C b unit i j ∈
    (Q.grading A A).piece (1 + s j - s i))
  (hMC : ∀ i j, OneSidedTwistedComplex.maurerCartan C (fun _ : Fin l ↦ A)
    (suffixTwisting X A X C b unit) i j = 0)

/-- The actual twisted composition of the incoming and outgoing suffix matrices is bar
evaluation on every finite chain. Closedness of the chain is unnecessary for this identity. -/
theorem composeThrough_suffix_eq_evaluate (hunit : StrictUnitEquations C A unit)
    (hr : ∀ i j, j ≤ i → suffixDeletion X A X b i j = 0)
    (z : Chains (Q := Q) X A X) (hz : z ∈ lengthFiltration X A X N) :
    composeThrough C X X (suffixTwistedComplex C A X b s unit hTri hDegree hMC)
      (suffixIncoming C A X b s unit hTri hDegree hMC z)
      (suffixOutgoing C A X b s unit hTri hDegree hMC) = evaluate C X A X z := by
  calc
    _ = ∑ n : Fin (l + 1), endpointOperation C X A X (suffixInput X A X b z)
        (suffixTwisting X A X C b unit) (fun i ↦ suffixOutput X A X N (b i)) n.val := by
      unfold composeThrough endpointOperation
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [suffixTwistedComplex, suffixIncoming, suffixOutgoing]
      rw [← (Fin.consEquiv (fun _ : Fin (n.val + 1) ↦ Fin l)).sum_comp,
        Fintype.sum_prod_type]
      rfl
    _ = ∑ n : Fin (l + 1), endpointOperation C X A X (suffixInput X A X b z)
        (suffixDeletion X A X b) (fun i ↦ suffixOutput X A X N (b i)) n.val := by
      apply Finset.sum_congr rfl
      intro n _
      exact endpointOperation_suffixTwisting C X A X b hunit _ _ n.val
    _ = _ := sum_endpointOperation_eq_evaluate C X A X b hr z hz

end JainFirst.AInfinityCategory.TwoSidedBar
