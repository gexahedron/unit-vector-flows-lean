module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Topology.Instances.Real.Lemmas

/-! One common subsequence orders the actual real translation centres,
including the unchanged central centre at zero. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- All pairwise comparisons of a finite collection of real sequences
stabilize on one subsequence. -/
theorem finite_centres_comparison_subsequence {ι : Type} [Fintype ι] (c : ι → ℕ → ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ n i j, (c i (σ n) ≤ c j (σ n) ↔ c i (σ 0) ≤ c j (σ 0)) := by
  classical
  let code (n : ℕ) : ι → ι → Bool := fun i j ↦ decide (c i n ≤ c j n)
  obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber code
  obtain ⟨σ,hσ,hcode⟩ := Nat.exists_strictMono_subsequence (P := fun n ↦ code n = b) (by
    intro N
    obtain ⟨n,hn,hN⟩ := (infinite_coe_iff.1 hb).exists_gt N
    exact ⟨n,hN,hn⟩)
  refine ⟨σ,hσ,fun n i j ↦ ?_⟩
  have h := congrFun (congrFun ((hcode n).trans (hcode 0).symm) i) j
  exact decide_eq_decide.mp h

/-- Every gap in the increasing finite order tends to positive infinity
on the same subsequence. In particular every adjacent gap does. -/
theorem separated_centres_ordered_subsequence {ι : Type} [Fintype ι] (c : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c j n - c i n|) atTop atTop) :
    ∃ (σ : ℕ → ℕ) (e : Fin (Fintype.card ι) ≃ ι), StrictMono σ ∧
      (∀ n i j, i < j → c (e i) (σ n) < c (e j) (σ n)) ∧
      ∀ i j, i < j → Tendsto (fun n ↦ c (e j) (σ n) - c (e i) (σ n)) atTop atTop := by
  classical
  obtain ⟨σ,hσ,hcmp⟩ := finite_centres_comparison_subsequence c
  have hinj : Injective (fun i ↦ c i (σ 0)) := by
    intro i j hij
    by_contra hne
    have hh := (hsep i j hne).comp hσ.tendsto_atTop
    have heq (n : ℕ) : c j (σ n) = c i (σ n) :=
      le_antisymm ((hcmp n j i).2 hij.ge) ((hcmp n i j).2 hij.le)
    obtain ⟨n,hn⟩ := (hh.eventually (eventually_gt_atTop (1 : ℝ))).exists
    change 1 < |c j (σ n) - c i (σ n)| at hn
    rw [heq n,sub_self,abs_zero] at hn
    norm_num at hn
  let : LinearOrder ι := LinearOrder.lift' (fun i ↦ c i (σ 0)) hinj
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  have hlt (n : ℕ) (i j : Fin (Fintype.card ι)) (hij : i < j) :
      c (e i) (σ n) < c (e j) (σ n) := by
    have h₀ : c (e i) (σ 0) < c (e j) (σ 0) := e.strictMono hij
    exact lt_of_le_not_ge ((hcmp n (e i) (e j)).2 h₀.le)
      (fun h ↦ not_le_of_gt h₀ ((hcmp n (e j) (e i)).1 h))
  refine ⟨σ,e.toEquiv,hσ,hlt,?_⟩
  intro i j hij
  have hne : e i ≠ e j := e.injective.ne (ne_of_lt hij)
  have hh := (hsep (e i) (e j) hne).comp hσ.tendsto_atTop
  exact hh.congr' (Eventually.of_forall fun n ↦ abs_of_pos (sub_pos.2 (hlt n i j hij)))

/-- The extra centre is exactly the original, unshifted central region. -/
def centreWithZero {ι : Type} (c : ι → ℕ → ℝ) : Option ι → ℕ → ℝ
  | none => fun _ ↦ 0
  | some i => c i

/-- Escaping centres and the unchanged zero centre admit one retained
increasing order. Every centre before zero is in the negative end and
every centre after zero is in the positive end on this same subsequence. -/
theorem escaping_centres_ordered_with_zero {ι : Type} [Fintype ι] (c : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c j n - c i n|) atTop atTop)
    (hesc : ∀ i, Tendsto (fun n ↦ |c i n|) atTop atTop) :
    ∃ (σ : ℕ → ℕ) (e : Fin (Fintype.card (Option ι)) ≃ Option ι),
      StrictMono σ ∧
      (∀ n, centreWithZero c (e (e.symm none)) (σ n) = 0) ∧
      (∀ i j, i < j →
        Tendsto (fun n ↦ centreWithZero c (e j) (σ n) -
          centreWithZero c (e i) (σ n)) atTop atTop) ∧
      (∀ i, i < e.symm none →
        Tendsto (fun n ↦ centreWithZero c (e i) (σ n)) atTop atBot) ∧
      (∀ i, e.symm none < i →
        Tendsto (fun n ↦ centreWithZero c (e i) (σ n)) atTop atTop) := by
  have hsep₀ (i j : Option ι) (hne : i ≠ j) :
      Tendsto (fun n ↦ |centreWithZero c j n - centreWithZero c i n|) atTop atTop := by
    cases i with
    | none =>
      cases j with
      | none => exact (hne rfl).elim
      | some j => simpa [centreWithZero] using hesc j
    | some i =>
      cases j with
      | none => simpa [centreWithZero,abs_neg] using hesc i
      | some j => exact hsep i j (fun h ↦ hne (congrArg some h))
  obtain ⟨σ,e,hσ,_,hgap⟩ := separated_centres_ordered_subsequence (centreWithZero c) hsep₀
  refine ⟨σ,e,hσ,fun n ↦ by simp [centreWithZero],hgap,?_,?_⟩
  · intro i hi
    have h := hgap i (e.symm none) hi
    have hh : Tendsto (fun n ↦ -centreWithZero c (e i) (σ n)) atTop atTop := by
      simpa [centreWithZero] using h
    have hn := tendsto_neg_atTop_atBot.comp hh
    change Tendsto (fun n ↦ -(-centreWithZero c (e i) (σ n))) atTop atBot at hn
    simpa only [neg_neg] using hn
  · intro i hi
    simpa [centreWithZero] using hgap (e.symm none) i hi

/-- The two end limits give one common eventual collar condition for
the entire finite ordered family, while retaining the zero centre exactly. -/
theorem ordered_zero_centres_simultaneous_collars {ι : Type} {k : ℕ}
    (c : ι → ℕ → ℝ) (σ : ℕ → ℕ) (e : Fin k ≃ Option ι)
    (hneg : ∀ i, i < e.symm none →
      Tendsto (fun n ↦ centreWithZero c (e i) (σ n)) atTop atBot)
    (hpos : ∀ i, e.symm none < i →
      Tendsto (fun n ↦ centreWithZero c (e i) (σ n)) atTop atTop)
    (A : ℝ) :
    ∀ᶠ n in atTop,
      centreWithZero c (e (e.symm none)) (σ n) = 0 ∧
      (∀ i, i < e.symm none → centreWithZero c (e i) (σ n) ≤ -A) ∧
      (∀ i, e.symm none < i → A ≤ centreWithZero c (e i) (σ n)) := by
  have hn (i : Fin k) : ∀ᶠ n in atTop,
      (i < e.symm none → centreWithZero c (e i) (σ n) ≤ -A) ∧
      (e.symm none < i → A ≤ centreWithZero c (e i) (σ n)) := by
    have hl : ∀ᶠ n in atTop, i < e.symm none → centreWithZero c (e i) (σ n) ≤ -A := by
      by_cases hi : i < e.symm none
      · exact ((hneg i hi).eventually (eventually_le_atBot (-A))).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hi h).elim
    have hr : ∀ᶠ n in atTop, e.symm none < i → A ≤ centreWithZero c (e i) (σ n) := by
      by_cases hi : e.symm none < i
      · exact ((hpos i hi).eventually (eventually_ge_atTop A)).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hi h).elim
    exact hl.and hr
  filter_upwards [eventually_all.2 hn] with n h
  exact ⟨by simp [centreWithZero],fun i hi ↦ (h i).1 hi,fun i hi ↦ (h i).2 hi⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.finite_centres_comparison_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.finite_centres_comparison_subsequence

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.separated_centres_ordered_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.separated_centres_ordered_subsequence

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.escaping_centres_ordered_with_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.escaping_centres_ordered_with_zero


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_zero_centres_simultaneous_collars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_zero_centres_simultaneous_collars
