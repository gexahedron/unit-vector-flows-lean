module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! A common cutoff in the original length coordinates of finitely many
collars. A shared positive limit is ruled out by the supplied uniqueness
for those faces, not by a hypothesis about a larger compactification. -/

@[expose] public noncomputable section

open Filter Function Set

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

set_option autoImplicit false
set_option Elab.async false

/-- The original long rays of a finite family are pairwise disjoint beyond
one common length if no sequence can converge to two of their faces.
The original maps, not new coordinate charts, make the tagged tail injective. -/
theorem finite_common_disjoint_positive_neck_tails
    {Q A : Type*} [Finite A] (N : A → ℝ) (glue : A → ℝ → Q)
    (converges : (ℕ → Q) → A → Prop)
    (hForward : ∀ f (r : ℕ → ℝ), (∀ n, N f < r n) → Tendsto r atTop atTop →
      converges (fun n ↦ glue f (r n)) f)
    (hUnique : ∀ seq f g, converges seq f → converges seq g → f = g)
    (hInj : ∀ f, InjOn (glue f) (Ioi (N f))) :
    ∃ R : ℝ, 0 < R ∧ (∀ f, N f < R) ∧
      Pairwise (fun f g ↦ Disjoint (glue f '' Ioi R) (glue g '' Ioi R)) ∧
      Injective (fun pair : A × Ioi R ↦ glue pair.1 pair.2.val) := by
  classical
  have hPair (p q : A) (hpq : p ≠ q) :
      ∃ M : ℝ, Disjoint (glue p '' Ioi M) (glue q '' Ioi M) := by
    by_contra H
    let k : ℝ := max (N p) (N q) + 1
    have hBad (n : ℕ) : ∃ rp rq : ℝ, (n : ℝ) + k < rp ∧ (n : ℝ) + k < rq ∧
        glue p rp = glue q rq := by
      have hn : ¬ Disjoint (glue p '' Ioi ((n : ℝ) + k)) (glue q '' Ioi ((n : ℝ) + k)) :=
        fun h ↦ H ⟨_,h⟩
      obtain ⟨w,hw,hv⟩ := Set.not_disjoint_iff.1 hn
      obtain ⟨rp,hrp,hr⟩ := hw
      obtain ⟨rq,hrq,hs⟩ := hv
      exact ⟨rp,rq,hrp,hrq,hr.trans hs.symm⟩
    choose rp rq hrp hrq hEq using hBad
    have hk₀ : N p < k := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hk₁ : N q < k := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hNr₀ : ∀ n, N p < rp n := fun n ↦
      (hk₀.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans (hrp n)
    have hNr₁ : ∀ n, N q < rq n := fun n ↦
      (hk₁.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans (hrq n)
    have hClock : Tendsto (fun n : ℕ ↦ (n : ℝ) + k) atTop atTop :=
      tendsto_atTop_add_const_right _ k tendsto_natCast_atTop_atTop
    have h₀ := hForward p rp hNr₀ (tendsto_atTop_mono (fun n ↦ (hrp n).le) hClock)
    have h₁ := hForward q rq hNr₁ (tendsto_atTop_mono (fun n ↦ (hrq n).le) hClock)
    have hh : (fun n ↦ glue p (rp n)) = (fun n ↦ glue q (rq n)) := funext hEq
    exact hpq (hUnique _ p q h₀ (hh.symm ▸ h₁))
  let cut : A × A → ℝ :=
    fun pair ↦ if h : pair.1 ≠ pair.2 then (hPair pair.1 pair.2 h).choose else 0
  have hCut (p q : A) (hpq : p ≠ q) :
      Disjoint (glue p '' Ioi (cut (p,q))) (glue q '' Ioi (cut (p,q))) := by
    simp only [cut,dite_eq_left hpq]
    exact (hPair p q hpq).choose_spec
  obtain ⟨bN,hbN⟩ := (finite_range N).bddAbove
  obtain ⟨bC,hbC⟩ := (finite_range cut).bddAbove
  let R := max (max bN bC) 0 + 1
  have hTop : max (max bN bC) 0 < R := lt_add_of_pos_right _ zero_lt_one
  have hRpos : 0 < R := (le_max_right _ _).trans_lt hTop
  have hStart (f : A) : N f < R :=
    ((hbN (mem_range_self f)).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt hTop
  have hPairTail : Pairwise (fun p q ↦ Disjoint (glue p '' Ioi R) (glue q '' Ioi R)) := by
    intro p q hpq
    have hb : cut (p,q) ≤ R :=
      ((hbC (mem_range_self (p,q))).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hTop.le
    have hs : Ioi R ⊆ Ioi (cut (p,q)) := Ioi_subset_Ioi hb
    exact (hCut p q hpq).mono (image_mono hs) (image_mono hs)
  refine ⟨R,hRpos,hStart,hPairTail,?_⟩
  rintro ⟨p,u⟩ ⟨q,v⟩ huv
  change glue p u.val = glue q v.val at huv
  by_cases hpq : p = q
  · subst q
    exact Prod.ext rfl (Subtype.ext (hInj p
      ((hStart p).trans u.property) ((hStart p).trans v.property) huv))
  · exact ((Set.disjoint_left.1 (hPairTail hpq))
      ⟨u.val,u.property,rfl⟩ ⟨v.val,v.property,huv.symm⟩).elim

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.finite_common_disjoint_positive_neck_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.finite_common_disjoint_positive_neck_tails
