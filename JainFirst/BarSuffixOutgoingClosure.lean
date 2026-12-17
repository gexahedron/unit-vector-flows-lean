module

public import JainFirst.BarSuffixEndpointOperations
import all JainFirst.BarSuffixEndpointOperations
import all JainFirst.BarSuffixEquationsUnits
import all JainFirst.ParityBarFactorization
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.ParityBarPaths

/-!
# Closedness of the outgoing suffix column

Strict units remove the scalar differential entries from every higher term. The binary
term contributes the scalar suffix differential, which cancels the evaluation of the
deletion paths by the checked suffix-output identity.
-/

public noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (X A Y : O)
  {N l : ℕ} (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))

private theorem outgoingOperation_zero (r : Fin l → Fin l → Q.hom A A)
    (g : Fin l → Q.hom A Y) (i : Fin l) :
    outgoingOperation C A Y r g 0 i = C.m.differential A Y (g i) := by
  rw [outgoingOperation, Fintype.sum_unique]
  let p : Fin 1 → Fin l := Fin.cons i default
  have hv : Fin.snoc (fun _ : Fin 1 ↦ A) Y = ![A, Y] := by
    funext e
    fin_cases e <;> rfl
  have hi : Fin.snoc (fun e : Fin 0 ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))
      (Q.ι A Y (g (p (Fin.last 0)))) = ![Q.ι A Y (g i)] := by
    funext e
    fin_cases e; rfl
  change Q.π A Y (C.m.extend (Fin.snoc (fun _ : Fin 1 ↦ A) Y)
    (Fin.snoc (fun e : Fin 0 ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))
      (Q.ι A Y (g (p (Fin.last 0)))))) = _
  rw [hv, hi, ParityLinearQuiver.Operations.extend_one, Q.π_ι]

private theorem outgoingOperation_one (r : Fin l → Fin l → Q.hom A A)
    (g : Fin l → Q.hom A Y) (i : Fin l) :
    outgoingOperation C A Y r g 1 i = ∑ j, C.m.comp A A Y (r i j) (g j) := by
  classical
  rw [outgoingOperation, map_sum, ← ((Equiv.funUnique (Fin 1) (Fin l)).symm).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  let p : Fin 2 → Fin l := Fin.cons i (fun _ ↦ j)
  have hv : Fin.snoc (fun _ : Fin 2 ↦ A) Y = ![A, A, Y] := by
    funext e
    fin_cases e <;> rfl
  have hi : Fin.snoc (fun e : Fin 1 ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))
      (Q.ι A Y (g j)) = ![Q.ι A A (r i j), Q.ι A Y (g j)] := by
    funext e
    fin_cases e <;> rfl
  change Q.π A Y (C.m.extend (Fin.snoc (fun _ : Fin 2 ↦ A) Y)
    (Fin.snoc (fun e : Fin 1 ↦ Q.ι A A (r (p e.castSucc) (p e.succ)))
      (Q.ι A Y (g j)))) = _
  rw [hv, hi, ParityLinearQuiver.Operations.extend_two, Q.π_ι]

private theorem outgoingOperation_higher {unit : Q.hom A A}
    (h : StrictUnitEquations C A unit) (g : Fin l → Q.hom A Y)
    {n : ℕ} (hn : 2 ≤ n) (i : Fin l) :
    outgoingOperation C A Y (suffixTwisting X A Y C b unit) g n i =
      outgoingOperation C A Y (suffixDeletion X A Y b) g n i := by
  classical
  unfold outgoingOperation
  congr 1
  apply Finset.sum_congr rfl
  intro mid _
  let p : Fin (n + 1) → Fin l := Fin.cons i mid
  let slots := Finset.univ.erase (Fin.last n)
  let a : Fin (n + 1) → K := Fin.snoc (fun e : Fin n ↦ suffixScalar C X A Y b
    (p e.castSucc) (p e.succ)) 0
  let x : Fin (n + 1) → Q.ambient := Fin.snoc (fun e : Fin n ↦ Q.ι A A
    (suffixDeletion X A Y b (p e.castSucc) (p e.succ)))
      (Q.ι A Y (g (p (Fin.last n))))
  have hs : ∀ e ∈ slots,
      (Fin.snoc (fun _ : Fin (n + 1) ↦ A) Y : Fin (n + 2) → O) e.castSucc = A ∧
        (Fin.snoc (fun _ : Fin (n + 1) ↦ A) Y : Fin (n + 2) → O) e.succ = A := by
    intro e he
    induction e using Fin.lastCases with
    | last => exact ((Finset.mem_erase.mp he).1 rfl).elim
    | cast e =>
      have he : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
      simpa only [he, Fin.snoc_castSucc] using (show A = A ∧ A = A from ⟨rfl, rfl⟩)
  have hh := higher_remove_scalar_units C A h (by omega : 3 ≤ n + 1)
    (Fin.snoc (fun _ : Fin (n + 1) ↦ A) Y) slots hs a x
  have hi : slots.piecewise (fun e ↦ a e • Q.ι A A unit + x e) x =
      Fin.snoc (fun e : Fin n ↦ Q.ι A A
        (suffixTwisting X A Y C b unit (p e.castSucc) (p e.succ)))
          (Q.ι A Y (g (p (Fin.last n)))) := by
    funext e
    induction e using Fin.lastCases with
    | last => simp [slots, a, x]
    | cast e =>
      simp [slots, a, x, suffixTwisting_eq, map_add, map_smul]
  rw [hi] at hh
  exact hh

/-- Strict units contribute only the scalar suffix differential to the outgoing path sum. -/
theorem sum_outgoingOperation_suffixTwisting {unit : Q.hom A A}
    (h : StrictUnitEquations C A unit) (g : Fin l → Q.hom A Y) (i : Fin l) :
    (∑ n : Fin (l + 1), outgoingOperation C A Y
        (suffixTwisting X A Y C b unit) g n.val i) =
      (∑ n : Fin (l + 1), outgoingOperation C A Y
        (suffixDeletion X A Y b) g n.val i) +
          ∑ j, suffixScalar C X A Y b i j • g j := by
  classical
  cases l with
  | zero => exact i.elim0
  | succ l =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, outgoingOperation_zero,
      outgoingOperation_one]
    have hh (n : Fin l) := outgoingOperation_higher C X A Y b h g
      (n := n.val + 1 + 1) (by omega) i
    simp_rw [hh]
    have hcomp (j : Fin (l + 1)) :
        C.m.comp A A Y (suffixTwisting X A Y C b unit i j) (g j) =
          suffixScalar C X A Y b i j • g j +
            C.m.comp A A Y (suffixDeletion X A Y b i j) (g j) := by
      rw [suffixTwisting_eq, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, h.2.2.1]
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

/-- The actual outgoing suffix column is closed under the twisted Hom differential. -/
theorem suffixOutgoing_closed (hunit : StrictUnitEquations C A unit)
    (hr : ∀ i j, j ≤ i → suffixDeletion X A X b i j = 0) :
    OneSidedTwistedComplex.homDifferential
        (suffixTwistedComplex C A X b s unit hTri hDegree hMC)
        (OneSidedTwistedComplex.single C X 0)
        (suffixOutgoing C A X b s unit hTri hDegree hMC) = 0 := by
  funext i j
  rw [OneSidedTwistedComplex.homDifferential_to_single]
  rw [map_sum]
  change (∑ n : Fin (l + 1), outgoingOperation C A X
    (suffixTwisting X A X C b unit) (fun i ↦ suffixOutput X A X N (b i)) n.val i) = 0
  rw [sum_outgoingOperation_suffixTwisting C X A X b hunit,
    sum_outgoingOperation_suffixDeletion C X A X b hr,
    suffixOutput_scalar C X A X b]
  exact BarPaths.add_self_eq_zero (K := K) _

/-- Strict units and finite Hom modules give an ordered suffix complex with a closed even
outgoing column. The deletion ordering is included for the remaining incoming equations. -/
theorem exists_ordered_suffix_outgoing (U : C.StrictUnits) (N : ℕ)
    [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A X)] :
    ∃ (l : ℕ) (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A X N))
      (s : Fin l → ZMod 2)
      (hTri : ∀ i j, j ≤ i → suffixTwisting X A X C b (U.unit A) i j = 0)
      (hDegree : ∀ i j, suffixTwisting X A X C b (U.unit A) i j ∈
        (Q.grading A A).piece (1 + s j - s i))
      (hMC : ∀ i j, OneSidedTwistedComplex.maurerCartan C (fun _ : Fin l ↦ A)
        (suffixTwisting X A X C b (U.unit A)) i j = 0),
      (∀ i, b i ∈ (suffixGrading X A X N).piece (-s i)) ∧
      (∀ i j, j ≤ i → suffixDeletion X A X b i j = 0) ∧
      suffixOutgoing C A X b s (U.unit A) hTri hDegree hMC ∈
        closedEven C (suffixTwistedComplex C A X b s (U.unit A) hTri hDegree hMC)
          (OneSidedTwistedComplex.single C X 0) := by
  obtain ⟨l, b, s, weight, hb, hw, hpos, hmem, hd⟩ :=
    exists_ordered_suffix_basis X A X C N
  have hr : ∀ i j, j ≤ i → suffixDeletion X A X b i j = 0 :=
    coaction_triangular_of_lowers_filtration b _ weight hw (fun i ↦ (hpos i).1) hmem
      (stripSuffix X A X N)
      (coaction_lowers_refinement (suffixLengthFlag X A X N)
        (suffixLengthFlag_antitone X A X N) (suffixDifferential X A X C N)
        (stripSuffix X A X N) (stripSuffix_lowers_lengthFlag X A X N))
  have hunit := strictUnitEquations_of_strictUnits U A
  have hTri : ∀ i j, j ≤ i → suffixTwisting X A X C b (U.unit A) i j = 0 := by
    intro i j hij
    rw [suffixTwisting_eq, hd i j hij, hr i j hij, zero_smul, zero_add]
  have hDegree := suffixTwisting_degree X A X C b s hb (U.unit A) (U.even A)
  have hMC := maurerCartan_suffixTwisting C X A X b hunit hd hr
  refine ⟨l, b, s, hTri, hDegree, hMC, hb, hr, ?_, ?_⟩
  · exact suffixOutgoing_even C A X b s hb (U.unit A) hTri hDegree hMC
  · exact LinearMap.mem_ker.mpr
      (suffixOutgoing_closed C A X b s (U.unit A) hTri hDegree hMC hunit hr)

end JainFirst.AInfinityCategory.TwoSidedBar
