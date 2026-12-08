module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.LeafDegree
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.TreeDegree
public import Mathlib.Data.Finset.Max
import all JainFirst.Unconditional.DesignatedDiscLimitClassification.TreeDegree

/-! A stationary main needs an ordinary mark. The main-spine identity
and the actual ghost valences then leave only the one true bubbled disc. -/

public section

open scoped BigOperators

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

theorem treeDegree_ge_two_of_disjoint_incident {n : ℕ}
    {parent : Fin n → Fin (n+1)} {v : Fin (n+1)}
    {e f : Fin n} (hne : e ≠ f)
    (he : parent e = v ∨ e.succ = v) (hf : parent f = v ∨ f.succ = v) :
    2 ≤ treeDegree parent v := by
  classical
  let cost (e : Fin n) : ℕ := (if parent e = v then 1 else 0) + (if e.succ = v then 1 else 0)
  have cost_pos (e : Fin n) (he : parent e = v ∨ e.succ = v) : 1 ≤ cost e := by
    rcases he with he | he
    · simp [cost,he]
    · simp [cost,he]
  have hsubset : ({e,f} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := cost) hsubset
    (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hne] at hsum
  change (cost e + cost f) ≤ treeDegree parent v at hsum
  exact (Nat.add_le_add (cost_pos e he) (cost_pos f hf)).trans hsum

/-- The first main vertex meets a breaking edge whenever the original
spine contains one. The proof uses the actual parent ordering. -/
theorem first_incident_of_nonempty_spine {n : ℕ}
    {parent : Fin n → Fin (n+1)} (hOrder : ∀ e,parent e < e.succ)
    (Main : Finset (Fin (n+1))) (Break : Finset (Fin n)) (first : Fin (n+1))
    (hImage : Break.image Fin.succ = Main.erase first)
    (hParent : ∀ e ∈ Break,parent e ∈ Main) (hNon : Break.Nonempty) :
    ∃ e ∈ Break,parent e = first := by
  classical
  let e := Break.min' hNon
  have he : e ∈ Break := Finset.min'_mem _ _
  refine ⟨e,he,?_⟩
  by_contra hne
  have hI : parent e ∈ Break.image Fin.succ := by
    rw [hImage]
    exact Finset.mem_erase.2 ⟨hne,hParent e he⟩
  obtain ⟨f,hf,hfE⟩ := Finset.mem_image.1 hI
  have hlt : f < e := by
    have h : f.succ < e.succ := hfE ▸ hOrder e
    exact Fin.succ_lt_succ_iff.mp h
  exact (not_lt_of_ge (Finset.min'_le _ _ hf)) hlt

/-- At an exhausted two-disc-cost budget, no stationary main other than
the first can be a leaf. Accounting for the real tree gives exactly one
main and degree two for every remaining ghost. Their stronger geometric
stability then rules them out in the actual caller. -/
theorem stationary_bubbled_spine_pruning {n : ℕ} {parent : Fin n → Fin (n+1)}
    (hOrder : ∀ e,parent e < e.succ) (Main : Finset (Fin (n+1)))
    (Break : Finset (Fin n)) (first disc : Fin (n+1))
    (hFirst : first ∈ Main) (hDisc : disc ∉ Main)
    (hImage : Break.image Fin.succ = Main.erase first)
    (hParent : ∀ e ∈ Break,parent e ∈ Main)
    (hNode : ∀ v ∈ Main,∃ e ∉ Break,parent e = v ∨ e.succ = v)
    (hGhost : ∀ v, v ∉ Main → v ≠ disc → 2 ≤ treeDegree parent v) :
    Main = {first} ∧ Break = ∅ ∧ treeDegree parent first = 1 ∧
      treeDegree parent disc = 1 ∧ ∀ v, v ≠ first → v ≠ disc → treeDegree parent v = 2 := by
  classical
  have hne : first ≠ disc := fun h ↦ hDisc (h ▸ hFirst)
  obtain ⟨e,_,_⟩ := hNode first hFirst
  have hn := (Nat.zero_le e.val).trans_lt e.isLt
  have hOthers (v : Fin (n+1)) (h₀ : v ≠ first) (h₁ : v ≠ disc) :
      2 ≤ treeDegree parent v := by
    by_cases hm : v ∈ Main
    · have hI : v ∈ Break.image Fin.succ := by rw [hImage]; exact Finset.mem_erase.2 ⟨h₀,hm⟩
      obtain ⟨e,he,hv⟩ := Finset.mem_image.1 hI
      obtain ⟨f,hf,hfV⟩ := hNode v hm
      exact treeDegree_ge_two_of_disjoint_incident (fun (h : e = f) ↦ hf (by simpa only [h] using he)) (Or.inr hv) hfV
    · exact hGhost v hm h₁
  obtain ⟨hd₀,hd₁,hd⟩ := degree_eq_one_at_both_possible_leaves
    (treeDegree parent) hne (fun v ↦ treeDegree_pos hn parent hOrder v) hOthers
    (by simpa only [Fintype.card_fin] using treeDegree_sum parent)
  have hEmpty : Break = ∅ := by
    by_contra hb
    obtain ⟨e,he,hPar⟩ := first_incident_of_nonempty_spine hOrder Main Break first
      hImage hParent (Finset.nonempty_iff_ne_empty.2 hb)
    obtain ⟨f,hf,hfV⟩ := hNode first hFirst
    have hbad := treeDegree_ge_two_of_disjoint_incident (fun (h : e = f) ↦ hf (by simpa only [h] using he)) (Or.inl hPar) hfV
    omega
  have hMain : Main = {first} := by
    rw [hEmpty,Finset.image_empty] at hImage
    ext v
    simp only [Finset.mem_singleton]
    constructor
    · intro hv
      by_contra h
      have hm : v ∈ Main.erase first := Finset.mem_erase.2 ⟨h,hv⟩
      rw [← hImage] at hm
      exact Finset.notMem_empty _ hm
    · rintro rfl
      exact hFirst
  exact ⟨hMain,hEmpty,hd₀,hd₁,hd⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.stationary_bubbled_spine_pruning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.stationary_bubbled_spine_pruning
