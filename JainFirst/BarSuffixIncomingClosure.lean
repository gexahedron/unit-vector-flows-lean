module

public import JainFirst.BarSuffixIncomingOperations
import all JainFirst.BarSuffixIncomingOperations
import all JainFirst.BarSuffixEquationsUnits
import all JainFirst.ParityBarFactorization
import all JainFirst.OneSidedTwistedComplex

/-!
# Closedness of the incoming suffix row

Strict units leave only the scalar suffix differential in addition to the deletion-path
action. The first-cut differential identity cancels these two terms on finite bar cycles.
-/

public noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (X A Y : O)
  {N l : ℕ} (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))

private theorem incomingOperation_one (f : Fin l → Q.hom X A)
    (r : Fin l → Fin l → Q.hom A A) (j : Fin l) :
    incomingOperation C X A f r 1 j = ∑ i, C.m.comp X A A (f i) (r i j) := by
  classical
  rw [incomingOperation, map_sum, ← ((Equiv.funUnique (Fin 1) (Fin l)).symm).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  let p : Fin 2 → Fin l := Fin.snoc (fun _ ↦ i) j
  have hv : Fin.cons X (fun _ : Fin 2 ↦ A) = ![X, A, A] := by
    funext e
    fin_cases e <;> rfl
  have hi : Fin.cons (Q.ι X A (f i))
      (fun e : Fin 1 ↦ Q.ι A A (r (p e.castSucc) (p e.succ))) =
      ![Q.ι X A (f i), Q.ι A A (r i j)] := by
    funext e
    fin_cases e <;> rfl
  change Q.π X A (C.m.extend (Fin.cons X (fun _ : Fin 2 ↦ A))
    (Fin.cons (Q.ι X A (f i))
      (fun e : Fin 1 ↦ Q.ι A A (r (p e.castSucc) (p e.succ))))) = _
  rw [hv, hi, ParityLinearQuiver.Operations.extend_two, Q.π_ι]

private theorem incomingOperation_higher {unit : Q.hom A A}
    (h : StrictUnitEquations C A unit) (f : Fin l → Q.hom X A)
    {n : ℕ} (hn : 2 ≤ n) (j : Fin l) :
    incomingOperation C X A f (suffixTwisting X A Y C b unit) n j =
      incomingOperation C X A f (suffixDeletion X A Y b) n j := by
  classical
  unfold incomingOperation
  congr 1
  apply Finset.sum_congr rfl
  intro mid _
  let p : Fin (n + 1) → Fin l := Fin.snoc mid j
  let slots := Finset.univ.erase (0 : Fin (n + 1))
  let a : Fin (n + 1) → K := Fin.cons 0 (fun e : Fin n ↦ suffixScalar C X A Y b
    (p e.castSucc) (p e.succ))
  let x : Fin (n + 1) → Q.ambient := Fin.cons (Q.ι X A (f (p 0)))
    (fun e : Fin n ↦ Q.ι A A (suffixDeletion X A Y b (p e.castSucc) (p e.succ)))
  have hs : ∀ e ∈ slots,
      (Fin.cons X (fun _ : Fin (n + 1) ↦ A) : Fin (n + 2) → O) e.castSucc = A ∧
        (Fin.cons X (fun _ : Fin (n + 1) ↦ A) : Fin (n + 2) → O) e.succ = A := by
    intro e he
    induction e using Fin.cases with
    | zero => exact ((Finset.mem_erase.mp he).1 rfl).elim
    | succ e =>
      have he : e.succ.castSucc = e.castSucc.succ := Fin.ext rfl
      simpa only [he, Fin.cons_succ] using (show A = A ∧ A = A from ⟨rfl, rfl⟩)
  have hh := higher_remove_scalar_units C A h (by omega : 3 ≤ n + 1)
    (Fin.cons X (fun _ : Fin (n + 1) ↦ A)) slots hs a x
  have hi : slots.piecewise (fun e ↦ a e • Q.ι A A unit + x e) x =
      Fin.cons (Q.ι X A (f (p 0)))
        (fun e : Fin n ↦ Q.ι A A
          (suffixTwisting X A Y C b unit (p e.castSucc) (p e.succ))) := by
    funext e
    induction e using Fin.cases with
    | zero => simp [slots, a, x]
    | succ e => simp [slots, a, x, suffixTwisting_eq, map_add, map_smul]
  rw [hi] at hh
  exact hh

/-- Strict units contribute precisely the scalar suffix differential to the incoming sum. -/
theorem sum_incomingOperation_suffixTwisting {unit : Q.hom A A}
    (h : StrictUnitEquations C A unit) (f : Fin l → Q.hom X A) (j : Fin l) :
    (∑ n : Fin (l + 1), incomingOperation C X A f
        (suffixTwisting X A Y C b unit) n.val j) =
      (∑ n : Fin (l + 1), incomingOperation C X A f
        (suffixDeletion X A Y b) n.val j) +
          ∑ i, suffixScalar C X A Y b i j • f i := by
  classical
  cases l with
  | zero => exact j.elim0
  | succ l =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, incomingOperation_zero,
      incomingOperation_one]
    have hh (n : Fin l) := incomingOperation_higher C X A Y b h f
      (n := n.val + 1 + 1) (by omega) j
    simp_rw [hh]
    have hcomp (i : Fin (l + 1)) :
        C.m.comp X A A (f i) (suffixTwisting X A Y C b unit i j) =
          suffixScalar C X A Y b i j • f i +
            C.m.comp X A A (f i) (suffixDeletion X A Y b i j) := by
      rw [suffixTwisting_eq, map_add, map_smul, h.2.2.2.1]
    simp_rw [hcomp]
    rw [Finset.sum_add_distrib]
    abel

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

/-- The actual incoming suffix row of a finite even bar cycle is closed. -/
theorem suffixIncoming_closed (hunit : StrictUnitEquations C A unit)
    (hr : ∀ i j, j ≤ i → suffixDeletion X A X b i j = 0)
    (z : cyclesZero C X A X) (hz : z.val ∈ lengthFiltration X A X N) :
    OneSidedTwistedComplex.homDifferential
        (OneSidedTwistedComplex.single C X 0)
        (suffixTwistedComplex C A X b s unit hTri hDegree hMC)
        (suffixIncoming C A X b s unit hTri hDegree hMC z.val) = 0 := by
  funext i j
  rw [OneSidedTwistedComplex.homDifferential_from_single, map_sum]
  change (∑ n : Fin (l + 1), incomingOperation C X A (suffixInput X A X b z.val)
    (suffixTwisting X A X C b unit) n.val j) = 0
  rw [sum_incomingOperation_suffixTwisting C X A X b hunit,
    sum_incomingOperation_suffixDeletion C X A X b hr z.val hz]
  exact suffixInput_cycle C X A X b z hz j

end JainFirst.AInfinityCategory.TwoSidedBar
