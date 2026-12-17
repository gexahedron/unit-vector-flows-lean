module

public import JainFirst.NativeInterface.V2.TreeLimitMarkClusters
import all JainFirst.NativeInterface.V2.TreeLimitMarkClusters
import all JainFirst.NativeInterface.V2.ComponentClusterOrder
import all JainFirst.Floer.V4.Coherence

/-! Finite marks of a stable conformal component are ordered consecutive blocks
in the parent. The output block can wrap past the global output. -/

open Function

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- The finite parent marks in a specified finite cluster. -/
def finiteClusterIndices (π : Fin (n + 2) → Fin (m + 2)) (j : Fin (m + 1)) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i : Fin (n + 1) ↦ π i.succ = j.succ)

@[simp] theorem mem_finiteClusterIndices {π : Fin (n + 2) → Fin (m + 2)}
    {j : Fin (m + 1)} {i : Fin (n + 1)} :
    i ∈ finiteClusterIndices π j ↔ π i.succ = j.succ := by
  simp [finiteClusterIndices]

theorem finiteClusterIndices_nonempty {π : Fin (n + 2) → Fin (m + 2)}
    (hs : Surjective π) (h₀ : π 0 = 0) (j : Fin (m + 1)) :
    (finiteClusterIndices π j).Nonempty := by
  obtain ⟨i, hi⟩ := hs j.succ
  refine Fin.cases ?_ (fun k hk ↦ ⟨k, mem_finiteClusterIndices.mpr hk⟩) i hi
  intro h
  rw [h₀] at h
  exact (Fin.succ_ne_zero j h.symm).elim

/-- The first finite parent mark in the specified cluster. -/
def firstFiniteClusterIndex {π : Fin (n + 2) → Fin (m + 2)}
    (hs : Surjective π) (h₀ : π 0 = 0) (j : Fin (m + 1)) : Fin (n + 1) :=
  (finiteClusterIndices π j).min' (finiteClusterIndices_nonempty hs h₀ j)

/-- The last finite parent mark in the specified cluster. -/
def lastFiniteClusterIndex {π : Fin (n + 2) → Fin (m + 2)}
    (hs : Surjective π) (h₀ : π 0 = 0) (j : Fin (m + 1)) : Fin (n + 1) :=
  (finiteClusterIndices π j).max' (finiteClusterIndices_nonempty hs h₀ j)

theorem cluster_firstFiniteClusterIndex {π : Fin (n + 2) → Fin (m + 2)}
    (hs : Surjective π) (h₀ : π 0 = 0) (j : Fin (m + 1)) :
    π (firstFiniteClusterIndex hs h₀ j).succ = j.succ :=
  mem_finiteClusterIndices.mp (Finset.min'_mem _ _)

theorem cluster_lastFiniteClusterIndex {π : Fin (n + 2) → Fin (m + 2)}
    (hs : Surjective π) (h₀ : π 0 = 0) (j : Fin (m + 1)) :
    π (lastFiniteClusterIndex hs h₀ j).succ = j.succ :=
  mem_finiteClusterIndices.mp (Finset.max'_mem _ _)

theorem firstFiniteClusterIndex_le {π : Fin (n + 2) → Fin (m + 2)}
    (hs : Surjective π) (h₀ : π 0 = 0) {i : Fin (n + 1)} {j : Fin (m + 1)}
    (h : π i.succ = j.succ) : firstFiniteClusterIndex hs h₀ j ≤ i :=
  Finset.min'_le _ _ (mem_finiteClusterIndices.mpr h)

theorem le_lastFiniteClusterIndex {π : Fin (n + 2) → Fin (m + 2)}
    (hs : Surjective π) (h₀ : π 0 = 0) {i : Fin (n + 1)} {j : Fin (m + 1)}
    (h : π i.succ = j.succ) : i ≤ lastFiniteClusterIndex hs h₀ j :=
  Finset.le_max' _ _ (mem_finiteClusterIndices.mpr h)

variable {O : Type} {n m : ℕ}
  {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
  {ds : ℕ → Domain (n + 1)} {d : Domain (m + 1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}

theorem componentLimit_surjective (hφ : V4.ComponentLimit X Y ds d φ π) : Surjective π := by
  exact hφ.1

theorem componentLimit_output (hφ : V4.ComponentLimit X Y ds d φ π) : π 0 = 0 := by
  exact hφ.2.1

private theorem componentLimit_no_output_between_of_lt
    (hφ : V4.ComponentLimit X Y ds d φ π)
    {i j k : Fin (n + 2)} (hij : i < j) (hjk : j < k)
    (hi : π i ≠ 0) (hik : π i < π k) :
    π j ≠ 0 := by
  intro hj
  have hk : π k ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) hik).ne'
  rcases componentLimit_cluster_cyclic X Y ds d φ π hφ hij hjk
      (hj.symm ▸ hi) (hj.symm ▸ hk.symm) hik.ne with H | H | H
  · rw [hj] at H
    exact Fin.not_lt_zero _ H.1
  · exact hik.not_gt H.2
  · rw [hj] at H
    exact Fin.not_lt_zero _ H.2

/-- Every mark between two finite clusters is also in a finite cluster.
For two marks of the same cluster, stability supplies the third mark. -/
theorem componentLimit_no_output_between (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π)
    {i j k : Fin (n + 2)} (hij : i < j) (hjk : j < k)
    (hi : π i ≠ 0) (hk : π k ≠ 0) :
    π j ≠ 0 := by
  have hik : π i ≤ π k := le_of_not_gt fun H ↦
    (componentLimit_index_lt_of_cluster_lt hφ hk H).not_gt (hij.trans hjk)
  rcases lt_or_eq_of_le hik with H | H
  · exact componentLimit_no_output_between_of_lt hφ hij hjk hi H
  · let one : Fin (m + 2) := ⟨1, by omega⟩
    let two : Fin (m + 2) := ⟨2, by omega⟩
    have h1 : one ≠ 0 := by intro E; have := congrArg Fin.val E; simp [one] at this
    have h2 : two ≠ 0 := by intro E; have := congrArg Fin.val E; simp [two] at this
    have h12 : one ≠ two := by intro E; have := congrArg Fin.val E; simp [one, two] at this
    have hother : ∃ q : Fin (m + 2), q ≠ 0 ∧ q ≠ π i :=
      if h : one = π i then ⟨two, h2, fun h' ↦ h12 (h.trans h'.symm)⟩ else ⟨one, h1, h⟩
    obtain ⟨q, hq, hqi⟩ := hother
    obtain ⟨l, hl⟩ := hφ.1 q
    have hl0 : π l ≠ 0 := hl ▸ hq
    rcases lt_or_gt_of_ne (show π l ≠ π i from hl ▸ hqi) with hl' | hl'
    · have hli := componentLimit_index_lt_of_cluster_lt hφ hl0 hl'
      exact componentLimit_no_output_between_of_lt hφ (hli.trans hij) hjk hl0 (H ▸ hl')
    · have hlk := componentLimit_index_lt_of_cluster_lt hφ hk (H ▸ hl')
      exact componentLimit_no_output_between_of_lt hφ hij (hjk.trans hlk) hi hl'

/-- A finite cluster is exactly the closed interval between its first and
last parent marks. -/
theorem componentLimit_mem_finiteClusterIndices_iff (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π) (j : Fin (m + 1)) (i : Fin (n + 1)) :
    i ∈ finiteClusterIndices π j ↔
      firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) j ≤ i ∧
        i ≤ lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) j := by
  rw [mem_finiteClusterIndices]
  constructor
  · exact fun h ↦ ⟨firstFiniteClusterIndex_le _ _ h, le_lastFiniteClusterIndex _ _ h⟩
  · rintro ⟨hL, hR⟩
    rcases lt_or_eq_of_le hL with hL | hL
    · rcases lt_or_eq_of_le hR with hR | hR
      · let l := firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) j
        let r := lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) j
        have hl : π l.succ = j.succ := cluster_firstFiniteClusterIndex _ _ _
        have hr : π r.succ = j.succ := cluster_lastFiniteClusterIndex _ _ _
        have h0 : π i.succ ≠ 0 := componentLimit_no_output_between hm hφ
          (Fin.succ_lt_succ_iff.mpr hL) (Fin.succ_lt_succ_iff.mpr hR)
          (hl ▸ Fin.succ_ne_zero _) (hr ▸ Fin.succ_ne_zero _)
        refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
        · intro H
          rw [← hr] at H
          exact (componentLimit_index_lt_of_cluster_lt hφ (hr ▸ Fin.succ_ne_zero _) H).not_gt
            (Fin.succ_lt_succ_iff.mpr hR)
        · intro H
          rw [← hl] at H
          exact (componentLimit_index_lt_of_cluster_lt hφ h0 H).not_gt
            (Fin.succ_lt_succ_iff.mpr hL)
      · rw [hR]
        exact cluster_lastFiniteClusterIndex _ _ _
    · rw [← hL]
      exact cluster_firstFiniteClusterIndex _ _ _

/-- Distinct finite clusters occur as disjoint blocks in their limit order. -/
theorem componentLimit_lastFiniteClusterIndex_lt_first (hφ : V4.ComponentLimit X Y ds d φ π)
    {i j : Fin (m + 1)} (hij : i < j) :
    lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) i < firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) j := by
  let l := lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) i
  let r := firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) j
  apply Fin.succ_lt_succ_iff.mp
  change l.succ < r.succ
  have hL : π l.succ = i.succ := cluster_lastFiniteClusterIndex _ _ _
  have hR : π r.succ = j.succ := cluster_firstFiniteClusterIndex _ _ _
  apply componentLimit_index_lt_of_cluster_lt hφ (hL.trans_ne (Fin.succ_ne_zero i))
  rw [hL, hR]
  exact Fin.succ_lt_succ_iff.mpr hij

/-- The output cluster is precisely the two exterior pieces of the parent
list, together with the global output. -/
theorem componentLimit_finiteMark_maps_output_iff (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π) (i : Fin (n + 1)) :
    π i.succ = 0 ↔ i < firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) 0 ∨
      lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) (Fin.last m) < i := by
  let l := firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) (0 : Fin (m + 1))
  let r := lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) (Fin.last m)
  have hl : π l.succ = (0 : Fin (m + 1)).succ := cluster_firstFiniteClusterIndex _ _ _
  have hr : π r.succ = (Fin.last m).succ := cluster_lastFiniteClusterIndex _ _ _
  constructor
  · intro H
    by_contra! h
    have hne₁ : l ≠ i := fun e ↦ Fin.succ_ne_zero (0 : Fin (m + 1))
      (hl.symm.trans ((congrArg (fun j : Fin (n + 1) ↦ π j.succ) e).trans H))
    have hne₂ : i ≠ r := fun e ↦ Fin.succ_ne_zero (Fin.last m)
      (hr.symm.trans ((congrArg (fun j : Fin (n + 1) ↦ π j.succ) e).symm.trans H))
    exact componentLimit_no_output_between hm hφ
      (Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne h.1 hne₁))
      (Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne h.2 hne₂))
      (hl.trans_ne (Fin.succ_ne_zero _)) (hr.trans_ne (Fin.succ_ne_zero _)) H
  · rintro (h | h)
    all_goals
      rcases Fin.eq_zero_or_eq_succ (π i.succ) with h₀ | ⟨j, hj⟩
      · exact h₀
    · have H := firstFiniteClusterIndex_le (componentLimit_surjective hφ) (componentLimit_output hφ) hj
      by_cases h0 : j = 0
      · exact False.elim (h.not_ge (h0 ▸ H))
      · have hB := componentLimit_lastFiniteClusterIndex_lt_first hφ (Fin.pos_iff_ne_zero.mpr h0)
        have hLR := firstFiniteClusterIndex_le (componentLimit_surjective hφ) (componentLimit_output hφ)
          (cluster_lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) (0 : Fin (m + 1)))
        exact False.elim (h.not_ge ((hLR.trans hB.le).trans H))
    · have H := le_lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) hj
      by_cases h0 : j = Fin.last m
      · exact False.elim (h.not_ge (h0 ▸ H))
      · have hjL : j < Fin.last m := lt_of_le_of_ne (Fin.le_last _) h0
        have hB := componentLimit_lastFiniteClusterIndex_lt_first hφ hjL
        have hLR := le_lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
          (cluster_firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) (Fin.last m))
        exact False.elim (h.not_ge ((H.trans hB.le).trans hLR))

end JainFirst.NativeInterface.V2
