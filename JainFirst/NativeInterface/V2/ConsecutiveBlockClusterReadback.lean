module

public import JainFirst.Floer.ConsecutiveMarkBlockMasks
public import JainFirst.NativeInterface.V2.SingleComponentBlockLayout
public import JainFirst.NativeInterface.V2.SingleComponentClusterLabels
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.NativeInterface.V2.SingleComponentBlockLayout
import all JainFirst.NativeInterface.V2.SingleComponentClusterBlocks
import all JainFirst.NativeInterface.V2.SingleComponentClusterLabels
import all JainFirst.Floer.V4.Coherence

/-! Whole finite cluster intervals preserve the complete ordered pair and
both exterior neighbors in a component rescaling. -/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

namespace ComponentBlockLayout

variable {n m : ℕ} (L : ComponentBlockLayout n m)

/-- Expand an observed block by retaining all parent marks in its clusters. -/
@[expose] def expandBlock (B : ConsecutiveMarkBlock (m+1)) : ConsecutiveMarkBlock (n+1) :=
  ⟨(L.first B.first,L.last B.last),
    (L.first_strictMono.monotone B.first_le_last).trans (L.first_le_last B.last)⟩

theorem expandBlock_first (B : ConsecutiveMarkBlock (m+1)) :
    (L.expandBlock B).first = L.first B.first := by
  simp [expandBlock,ConsecutiveMarkBlock.first]

theorem expandBlock_last (B : ConsecutiveMarkBlock (m+1)) :
    (L.expandBlock B).last = L.last B.last := by
  simp [expandBlock,ConsecutiveMarkBlock.last]

theorem expandBlock_injective : Injective L.expandBlock := by
  intro B C h
  apply Subtype.ext
  apply Prod.ext
  · exact L.first_strictMono.injective (congrArg ConsecutiveMarkBlock.first h)
  · exact L.last_strictMono.injective (congrArg ConsecutiveMarkBlock.last h)

end ComponentBlockLayout

variable {O : Type} {n m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → Domain (n+1)} {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism}
  {π : Fin (n+2) → Fin (m+2)} (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "L" => componentLimit_blockLayout hm hφ
local notation "E" => ComponentBlockLayout.expandBlock L

/-- The parent and observed block select the same ordered pair of branes. -/
theorem componentLimit_expandBlock_labels (B : ConsecutiveMarkBlock (m+1)) :
    (X (E B).first.castSucc,X (E B).last.succ) = (Y B.first.castSucc,Y B.last.succ) := by
  have hSides := componentLimit_clusterBoundaryLabels hm hφ
  refine Prod.ext (hSides.1 B.first) ?_
  by_cases hEnd : B.last = Fin.last m
  · rw [ComponentBlockLayout.expandBlock_last,hEnd,Fin.succ_last]
    exact hSides.2
  · have hN : B.last.val + 1 < m+1 := by
      have h' := B.last.isLt
      have hne : B.last.val ≠ m := fun h ↦ hEnd (Fin.ext h)
      omega
    let j : Fin (m+1) := ⟨B.last.val + 1,hN⟩
    have hA : ((L).last B.last).succ = ((L).first j).castSucc :=
      Fin.ext ((L).adjacent B.last j rfl)
    have hB : B.last.succ = j.castSucc := Fin.ext rfl
    rw [ComponentBlockLayout.expandBlock_last,hA,hB]
    exact hSides.1 j

theorem componentLimit_expandBlock_leftNeighbor (B : ConsecutiveMarkBlock (m+1))
    {j : Fin (n+1)} (hj : (E B).leftNeighbor = some j) :
    π j.succ = ((B.leftNeighbor.map Fin.succ).getD 0) := by
  have hj' : j < (L).first B.first := (E B).leftNeighbor_lt hj
  by_cases hB : B.first.val = 0
  · have h₀ : B.first = 0 := Fin.ext hB
    have hOut := (componentLimit_finiteMark_maps_output_iff hm hφ j).2 (Or.inl (h₀ ▸ hj'))
    simpa only [B.leftNeighbor_eq_none hB,Option.map_none,Option.getD_none] using hOut
  · have hi : 0 < B.first.val := Nat.pos_of_ne_zero hB
    let i : Fin (m+1) := ⟨B.first.val-1,by omega⟩
    have hA : i.val+1 = B.first.val := by dsimp only [i]; omega
    have hAdj := (L).adjacent i B.first hA
    have hI : 0 < (E B).first.val := (Nat.zero_le j.val).trans_lt hj'
    have hJ := Option.some.inj (((E B).leftNeighbor_eq_some hI).symm.trans hj)
    have heq : j = (L).last i := by
      apply Fin.ext
      have hVal := congrArg Fin.val hJ
      change (E B).first.val - 1 = j.val at hVal
      rw [ComponentBlockLayout.expandBlock_first] at hVal
      omega
    rw [heq,B.leftNeighbor_eq_some hi]
    exact cluster_lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) i

theorem componentLimit_expandBlock_rightNeighbor (B : ConsecutiveMarkBlock (m+1))
    {j : Fin (n+1)} (hj : (E B).rightNeighbor = some j) :
    π j.succ = ((B.rightNeighbor.map Fin.succ).getD 0) := by
  have hj' : (L).last B.last < j := (E B).last_lt_rightNeighbor hj
  by_cases hB : B.last.val + 1 < m+1
  · let i : Fin (m+1) := ⟨B.last.val+1,hB⟩
    have hAdj := (L).adjacent B.last i rfl
    have hI : (E B).last.val + 1 < n+1 := (Nat.succ_le_of_lt hj').trans_lt j.isLt
    have hJ := Option.some.inj (((E B).rightNeighbor_eq_some hI).symm.trans hj)
    have heq : j = (L).first i := by
      apply Fin.ext
      have hVal := congrArg Fin.val hJ
      change (E B).last.val + 1 = j.val at hVal
      rw [ComponentBlockLayout.expandBlock_last] at hVal
      omega
    rw [heq,B.rightNeighbor_eq_some hB]
    exact cluster_firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) i
  · have hL : B.last = Fin.last m := by
      apply Fin.ext
      change B.last.val = m
      have hS := B.last.isLt
      omega
    have hOut := (componentLimit_finiteMark_maps_output_iff hm hφ j).2 (Or.inr (hL ▸ hj'))
    simpa only [B.rightNeighbor_eq_none (Nat.le_of_not_gt hB),Option.map_none,Option.getD_none] using hOut

/-- An interval with finite endpoints that fails to be a full cluster block
splits one of its endpoint clusters at an adjacent mark. -/
theorem componentLimit_unexpanded_splits (B : ConsecutiveMarkBlock (n+1))
    {i j : Fin (m+1)} (hI : π B.first.succ = i.succ) (hJ : π B.last.succ = j.succ)
    (hB : B ∉ range E) :
    (∃ a, B.leftNeighbor = some a ∧ π a.succ = i.succ) ∨
      ∃ a, B.rightNeighbor = some a ∧ π a.succ = j.succ := by
  have hLeft : (L).first i ≤ B.first ∧ B.first ≤ (L).last i :=
    (componentLimit_mem_finiteClusterIndices_iff hm hφ i B.first).mp (mem_finiteClusterIndices.mpr hI)
  have hRight : (L).first j ≤ B.last ∧ B.last ≤ (L).last j :=
    (componentLimit_mem_finiteClusterIndices_iff hm hφ j B.last).mp (mem_finiteClusterIndices.mpr hJ)
  rcases lt_or_eq_of_le hLeft.1 with hL | hL
  · left
    have hpos : 0 < B.first.val := (Nat.zero_le ((L).first i).val).trans_lt hL
    let a : Fin (n+1) := ⟨B.first.val-1,by omega⟩
    have hNear : B.leftNeighbor = some a := B.leftNeighbor_eq_some hpos
    refine ⟨a,hNear,mem_finiteClusterIndices.mp ((componentLimit_mem_finiteClusterIndices_iff hm hφ i a).mpr ⟨?_,?_⟩)⟩
    · change ((L).first i).val ≤ B.first.val-1
      omega
    · exact (B.leftNeighbor_lt hNear).le.trans hLeft.2
  rcases lt_or_eq_of_le hRight.2 with hR | hR
  · right
    have hN : B.last.val+1 < n+1 := (Nat.succ_le_of_lt hR).trans_lt ((L).last j).isLt
    let a : Fin (n+1) := ⟨B.last.val+1,hN⟩
    have hNear : B.rightNeighbor = some a := B.rightNeighbor_eq_some hN
    refine ⟨a,hNear,mem_finiteClusterIndices.mp ((componentLimit_mem_finiteClusterIndices_iff hm hφ j a).mpr
      ⟨hRight.1.trans (B.last_lt_rightNeighbor hNear).le, Nat.succ_le_of_lt hR⟩)⟩
  have hij : i ≤ j := by
    apply le_of_not_gt
    intro h
    exact (hRight.2.trans_lt ((L).separated j i h)).not_ge (hLeft.1.trans B.first_le_last)
  exact (hB ⟨⟨(i,j),hij⟩,Subtype.ext (Prod.ext hL hR.symm)⟩).elim

end JainFirst.NativeInterface.V2
