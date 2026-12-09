module

public import JainFirst.NativeInterface.V2.SingleComponentClusterBlocks
import all JainFirst.NativeInterface.V2.TreeLimitMarkClusters
import all JainFirst.Floer.V4.Coherence

/-! The finite ordering data used to install a single observed component
in a stable tree. Each finite block has its original endpoint indices. -/

open Function

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

theorem componentLimit_adjacent_finiteClusters {O : Type} {n m : ℕ}
    {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)}
    {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
    (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)
    {i j : Fin (m+1)} (hij : i.val+1 = j.val) :
    (lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) i).val + 1 =
      (firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) j).val := by
  let L := firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
  let R := lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
  have hOrd : i < j := by change i.val < j.val; omega
  have hLR : (R i).val < (L j).val := componentLimit_lastFiniteClusterIndex_lt_first hφ hOrd
  change (R i).val + 1 = (L j).val
  by_contra H
  let a : Fin (n+1) := ⟨(R i).val+1, by have := (L j).isLt; omega⟩
  have hRa : R i < a := Nat.lt_succ_self _
  have haL : a < L j := by change (R i).val+1 < (L j).val; omega
  have hR : π (R i).succ = i.succ := cluster_lastFiniteClusterIndex _ _ _
  have hL : π (L j).succ = j.succ := cluster_firstFiniteClusterIndex _ _ _
  have h0 := componentLimit_no_output_between hm hφ
    (Fin.succ_lt_succ_iff.mpr hRa) (Fin.succ_lt_succ_iff.mpr haL)
    (hR.trans_ne (Fin.succ_ne_zero i)) (hL.trans_ne (Fin.succ_ne_zero j))
  obtain ⟨t, ht⟩ := (Fin.eq_zero_or_eq_succ (π a.succ)).resolve_left h0
  have hit : i < t := by
    by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · have hπ : π a.succ < π (R i).succ := by rw [ht, hR]; exact Fin.succ_lt_succ_iff.mpr h
      exact (componentLimit_index_lt_of_cluster_lt hφ h0 hπ).not_gt (Fin.succ_lt_succ_iff.mpr hRa)
    · exact hRa.not_ge (le_lastFiniteClusterIndex _ _ (h ▸ ht))
  have htj : t < j := by
    by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · have hπ : π (L j).succ < π a.succ := by rw [ht, hL]; exact Fin.succ_lt_succ_iff.mpr h
      exact (componentLimit_index_lt_of_cluster_lt hφ
        (hL.trans_ne (Fin.succ_ne_zero j)) hπ).not_gt (Fin.succ_lt_succ_iff.mpr haL)
    · exact haL.not_ge (firstFiniteClusterIndex_le _ _ (h.symm ▸ ht))
  change i.val < t.val at hit
  change t.val < j.val at htj
  omega

/-- The finite parent list has one nonempty ordered block for each
component input, with two possibly empty exterior lists. -/
structure ComponentBlockLayout (n m : ℕ) where
  first : Fin (m+1) → Fin (n+1)
  last : Fin (m+1) → Fin (n+1)
  first_le_last : ∀ i, first i ≤ last i
  separated : ∀ i j, i < j → last i < first j
  adjacent : ∀ i j, i.val+1 = j.val → (last i).val+1 = (first j).val
  covers : ∀ a, first 0 ≤ a → a ≤ last (Fin.last m) → ∃ i, first i ≤ a ∧ a ≤ last i

variable {n m : ℕ}

namespace ComponentBlockLayout

theorem first_strictMono (L : ComponentBlockLayout n m) : StrictMono L.first :=
  fun _ _ hij ↦ (L.first_le_last _).trans_lt (L.separated _ _ hij)

theorem last_strictMono (L : ComponentBlockLayout n m) : StrictMono L.last :=
  fun _ _ hij ↦ (L.separated _ _ hij).trans_le (L.first_le_last _)

theorem unique_block (L : ComponentBlockLayout n m) {a : Fin (n+1)} {i j : Fin (m+1)}
    (hi : L.first i ≤ a ∧ a ≤ L.last i) (hj : L.first j ≤ a ∧ a ≤ L.last j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((hi.2.trans_lt (L.separated _ _ h)).not_ge hj.1).elim
  · exact h
  · exact ((hj.2.trans_lt (L.separated _ _ h)).not_ge hi.1).elim

/-- Stable nontrivial finite blocks of the observed central component. -/
abbrev Leaf (L : ComponentBlockLayout n m) := {i : Fin (m+1) // L.first i < L.last i}

def blockArity (L : ComponentBlockLayout n m) (i : Fin (m+1)) : ℕ :=
  (L.last i).val + 1 - (L.first i).val

theorem leaf_stable (L : ComponentBlockLayout n m) (i : L.Leaf) :
    2 ≤ L.blockArity i.val := by
  have h : (L.first i.val).val < (L.last i.val).val := i.property
  unfold blockArity
  omega

def leftCount (L : ComponentBlockLayout n m) : ℕ := (L.first 0).val
def rightCount (L : ComponentBlockLayout n m) : ℕ := n - (L.last (Fin.last m)).val

def exteriorCount (L : ComponentBlockLayout n m) : ℕ := L.leftCount + L.rightCount

/-- The extra root has one input for the observed subtree and one input
for each exterior finite parent mark. -/
def outerRootArity (L : ComponentBlockLayout n m) : ℕ := L.leftCount + 1 + L.rightCount

theorem outerRoot_stable (L : ComponentBlockLayout n m) (h : 0 < L.exteriorCount) :
    2 ≤ L.outerRootArity := by
  unfold exteriorCount at h
  unfold outerRootArity
  omega

theorem no_exterior_first (L : ComponentBlockLayout n m) (h : L.exteriorCount = 0) :
    L.first 0 = 0 := by
  apply Fin.ext
  change (L.first 0).val = 0
  unfold exteriorCount leftCount rightCount at h
  omega

theorem no_exterior_last (L : ComponentBlockLayout n m) (h : L.exteriorCount = 0) :
    L.last (Fin.last m) = Fin.last n := by
  apply Fin.ext
  unfold exteriorCount leftCount rightCount at h
  simpa only [Fin.val_last] using
    (show (L.last (Fin.last m)).val = n from by have := (L.last (Fin.last m)).isLt; omega)

end ComponentBlockLayout

/-- Extract the complete ordered finite block layout from the actual single
component witness, with no limits of the auxiliary bodies. -/
def componentLimit_blockLayout {O : Type}
    {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)}
    {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
    (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π) : ComponentBlockLayout n m where
  first := firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
  last := lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
  first_le_last i := firstFiniteClusterIndex_le _ _ (cluster_lastFiniteClusterIndex _ _ i)
  separated _ _ := componentLimit_lastFiniteClusterIndex_lt_first hφ
  adjacent _ _ := componentLimit_adjacent_finiteClusters hm hφ
  covers a h₁ h₂ := by
    let L := firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
    let R := lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
    have h₀ : π a.succ ≠ 0 := fun H ↦
      ((componentLimit_finiteMark_maps_output_iff hm hφ a).mp H).elim h₁.not_gt h₂.not_gt
    obtain ⟨i, hi⟩ := (Fin.eq_zero_or_eq_succ (π a.succ)).resolve_left h₀
    exact ⟨i, firstFiniteClusterIndex_le _ _ hi, le_lastFiniteClusterIndex _ _ hi⟩

end JainFirst.NativeInterface.V2
