module

public import JainFirst.NativeInterface.V2.SingleComponentBlockLayout
public import JainFirst.NativeInterface.V2.AffineExternalIntervals
import all JainFirst.NativeInterface.V2.SingleComponentBlockLayout
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence

/-! The smallest stable tree that realizes the measured blocks of one
component. Nontrivial finite blocks give leaves. Exterior finite marks
give an extra parent, with the whole observed subtree in one slot. -/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.ComponentBlockLayout

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ} (L : ComponentBlockLayout n m)

def leafCount : ℕ := Fintype.card L.Leaf

def leafAt : Fin L.leafCount ≃ L.Leaf := (Fintype.equivFin L.Leaf).symm

def rootCount : ℕ := if L.exteriorCount = 0 then 0 else 1

theorem rootCount_le_one : L.rootCount ≤ 1 := by
  unfold rootCount
  split <;> omega

theorem exterior_pos_of_lt_rootCount {j : ℕ} (h : j < L.rootCount) : 0 < L.exteriorCount := by
  by_contra! h0
  have h0' : L.exteriorCount = 0 := by omega
  simp [rootCount,h0'] at h

def edgeCount : ℕ := L.rootCount + L.leafCount

def center : Fin (L.edgeCount+1) := ⟨L.rootCount, by unfold edgeCount; omega⟩

def leafVertex (j : Fin L.leafCount) : Fin (L.edgeCount+1) :=
  ⟨L.rootCount + (j.val+1), by have := j.isLt; unfold edgeCount; omega⟩

def leafEdge (j : Fin L.leafCount) : Fin L.edgeCount :=
  ⟨L.rootCount+j.val, by have := j.isLt; unfold edgeCount; omega⟩

theorem leafEdge_succ (j : Fin L.leafCount) : (L.leafEdge j).succ = L.leafVertex j := by
  apply Fin.ext
  change L.rootCount+j.val+1 = L.rootCount+(j.val+1)
  omega

def leafNumber (v : Fin (L.edgeCount+1)) (hv : L.rootCount < v.val) : Fin L.leafCount :=
  ⟨v.val - (L.rootCount+1), by have := v.isLt; unfold edgeCount at this; omega⟩

theorem leafVertex_number (v : Fin (L.edgeCount+1)) (hv : L.rootCount < v.val) :
    L.leafVertex (L.leafNumber v hv) = v := by
  apply Fin.ext
  change L.rootCount + (v.val - (L.rootCount+1) + 1) = v.val
  omega

theorem leafNumber_vertex (j : Fin L.leafCount) :
    L.leafNumber (L.leafVertex j) (by change L.rootCount < L.rootCount+(j.val+1); omega) = j := by
  apply Fin.ext
  change L.rootCount + (j.val+1) - (L.rootCount+1) = j.val
  omega

def sourceArity (v : Fin (L.edgeCount+1)) : ℕ :=
  if h : v.val < L.rootCount then L.outerRootArity
  else if hc : v.val = L.rootCount then m+1
  else L.blockArity (L.leafAt (L.leafNumber v (by omega))).val

theorem sourceArity_center : L.sourceArity L.center = m+1 := by
  simp [sourceArity,center]

theorem sourceArity_extra {v : Fin (L.edgeCount+1)} (h : v.val < L.rootCount) :
    L.sourceArity v = L.outerRootArity := by simp [sourceArity,h]

theorem sourceArity_leaf (j : Fin L.leafCount) :
    L.sourceArity (L.leafVertex j) = L.blockArity (L.leafAt j).val := by
  have h : L.rootCount < (L.leafVertex j).val := by
    change L.rootCount < L.rootCount + (j.val+1)
    omega
  simp only [sourceArity, dite_eq_right (not_lt_of_ge h.le), dite_eq_right h.ne',
    leafNumber_vertex]

private theorem sourceArity_stable (hm : 1 ≤ m) (v : Fin (L.edgeCount+1)) :
    2 ≤ L.sourceArity v := by
  by_cases h : v.val < L.rootCount
  · exact (L.sourceArity_extra h).symm ▸ L.outerRoot_stable (L.exterior_pos_of_lt_rootCount h)
  by_cases hc : v = L.center
  · subst v
    rw [L.sourceArity_center]
    omega
  have h' : L.rootCount < v.val := by
    have he : v.val ≠ L.rootCount := fun hv ↦ hc (Fin.ext hv)
    omega
  rw [← L.leafVertex_number v h', L.sourceArity_leaf]
  exact L.leaf_stable _

def sourceParent (e : Fin L.edgeCount) : Fin (L.edgeCount+1) :=
  if e.val < L.rootCount then 0 else L.center

theorem sourceParent_extra {e : Fin L.edgeCount} (h : e.val < L.rootCount) : L.sourceParent e = 0 := by
  simp [sourceParent,h]

theorem sourceParent_leaf (j : Fin L.leafCount) : L.sourceParent (L.leafEdge j) = L.center := by
  have h : ¬(L.leafEdge j).val < L.rootCount := by change ¬L.rootCount + j.val < L.rootCount; omega
  simp [sourceParent,h]

private def edgeLeafNumber (e : Fin L.edgeCount) (he : L.rootCount ≤ e.val) : Fin L.leafCount :=
  ⟨e.val - L.rootCount, by have := e.isLt; unfold edgeCount at this; omega⟩

private theorem leafEdge_number (e : Fin L.edgeCount) (he : L.rootCount ≤ e.val) :
    L.leafEdge (L.edgeLeafNumber e he) = e := by
  apply Fin.ext
  change L.rootCount + (e.val - L.rootCount) = e.val
  omega

private theorem edgeLeafNumber_edge (j : Fin L.leafCount) :
    L.edgeLeafNumber (L.leafEdge j) (Nat.le_add_right ..) = j := by
  apply Fin.ext
  change L.rootCount + j.val - L.rootCount = j.val
  omega

def sourceSlot (e : Fin L.edgeCount) : Fin (L.sourceArity (L.sourceParent e)) :=
  if h : e.val < L.rootCount then ⟨L.leftCount, by
    have h0 : (0 : Fin (L.edgeCount+1)).val < L.rootCount :=
      (Nat.zero_le _).trans_lt h
    rw [L.sourceParent_extra h,L.sourceArity_extra h0]
    unfold outerRootArity
    omega⟩
  else ⟨(L.leafAt (L.edgeLeafNumber e (Nat.le_of_not_gt h))).val.val, by
    have hP : L.sourceParent e = L.center := by simp [sourceParent,h]
    rw [hP,L.sourceArity_center]
    exact (L.leafAt _).val.isLt⟩

theorem sourceSlot_extra (e : Fin L.edgeCount) (h : e.val < L.rootCount) :
    (L.sourceSlot e).val = L.leftCount := by simp [sourceSlot,h]

theorem sourceSlot_leaf (j : Fin L.leafCount) :
    (L.sourceSlot (L.leafEdge j)).val = (L.leafAt j).val.val := by
  have H : ¬(L.leafEdge j).val < L.rootCount := by change ¬L.rootCount + j.val < L.rootCount; omega
  simp only [sourceSlot, dite_eq_right H, edgeLeafNumber_edge]

private def outerRootLabelIndex (k : Fin (L.outerRootArity+1)) : Fin (n+2) :=
  if h : k.val ≤ L.leftCount then ⟨k.val, by have := (L.first 0).isLt; unfold leftCount at *; omega⟩
  else ⟨k.val + ((L.last (Fin.last m)).val - L.leftCount), by
    have hk := k.isLt
    have hL : (L.first 0).val ≤ (L.last (Fin.last m)).val :=
      (L.first_strictMono.monotone (Fin.zero_le _)).trans (L.first_le_last _)
    have hR := (L.last (Fin.last m)).isLt
    unfold outerRootArity rightCount leftCount at *
    omega⟩

private def leafLabelIndex (i : Fin (m+1)) (k : Fin (L.blockArity i+1)) : Fin (n+2) :=
  ⟨(L.first i).val + k.val, by
    have hk := k.isLt
    have hL : (L.first i).val ≤ (L.last i).val := L.first_le_last i
    have hR := (L.last i).isLt
    unfold blockArity at hk
    omega⟩

def sourceLabels (X : Fin (n+2) → O) (Y : Fin (m+2) → O) (v : Fin (L.edgeCount+1)) :
    Fin (L.sourceArity v+1) → O :=
  if h : v.val < L.rootCount then
    fun k ↦ X (L.outerRootLabelIndex (Fin.cast (congrArg (·+1) (L.sourceArity_extra h)) k))
  else if hc : v = L.center then
    fun k ↦ Y (Fin.cast (congrArg (·+1) ((congrArg L.sourceArity hc).trans L.sourceArity_center)) k)
  else
    let hn : L.rootCount < v.val :=
      lt_of_le_of_ne (Nat.le_of_not_gt h) (fun he ↦ hc (Fin.ext he.symm))
    let j := L.leafNumber v hn
    let ar := (congrArg L.sourceArity (L.leafVertex_number v hn).symm).trans (L.sourceArity_leaf j)
    fun k ↦ X (L.leafLabelIndex (L.leafAt j).val (Fin.cast (congrArg (·+1) ar) k))

def sourceDomain (d : Domain (m+1)) (v : Fin (L.edgeCount+1)) : Domain (L.sourceArity v) :=
  if hc : v = L.center then
    cast (congrArg Domain ((congrArg L.sourceArity hc).trans L.sourceArity_center).symm) d
  else equallySpacedDomain (L.sourceArity v)

/-- The labelled tree with the observed domain as its central vertex. -/
@[expose] def observedTree (X : Fin (n+2) → O) (Y : Fin (m+2) → O) (d : Domain (m+1)) : DomainTree O where
  edges := L.edgeCount
  arity := L.sourceArity
  domain := L.sourceDomain d
  labels := L.sourceLabels X Y
  parent := L.sourceParent
  slot := L.sourceSlot

theorem observedTree_center_domain (X : Fin (n+2) → O) (Y : Fin (m+2) → O) (d : Domain (m+1)) :
    HEq ((L.observedTree X Y d).domain L.center) d := by
  change HEq (L.sourceDomain d L.center) d
  simp [sourceDomain, cast_heq]

private theorem sourceLabels_extra (X : Fin (n+2) → O) (Y : Fin (m+2) → O)
    {v : Fin (L.edgeCount+1)} (hv : v.val < L.rootCount) (k : Fin (L.sourceArity v+1)) :
    L.sourceLabels X Y v k = X (L.outerRootLabelIndex
      (Fin.cast (congrArg (·+1) (L.sourceArity_extra hv)) k)) := by
  simp only [sourceLabels, dite_eq_left hv]

private theorem sourceLabels_center (X : Fin (n+2) → O) (Y : Fin (m+2) → O)
    {v : Fin (L.edgeCount+1)} (hv : v = L.center) (k : Fin (L.sourceArity v+1)) :
    L.sourceLabels X Y v k = Y (Fin.cast
      (congrArg (·+1) ((congrArg L.sourceArity hv).trans L.sourceArity_center)) k) := by
  have h : ¬v.val < L.rootCount := by rw [hv]; exact Nat.lt_irrefl _
  simp only [sourceLabels, dite_eq_right h, dite_eq_left hv]

theorem observedTree_center_labels (X : Fin (n+2) → O) (Y : Fin (m+2) → O) (d : Domain (m+1))
    (i : Fin ((L.observedTree X Y d).arity L.center+1)) :
    (L.observedTree X Y d).labels L.center i = Y (Fin.cast (congrArg (·+1) L.sourceArity_center) i) :=
  L.sourceLabels_center X Y rfl i

private theorem sourceLabels_leaf (X : Fin (n+2) → O) (Y : Fin (m+2) → O)
    (j : Fin L.leafCount) (k : Fin (L.sourceArity (L.leafVertex j)+1)) :
    L.sourceLabels X Y (L.leafVertex j) k = X (L.leafLabelIndex (L.leafAt j).val
      (Fin.cast (congrArg (·+1) (L.sourceArity_leaf j)) k)) := by
  have h : L.rootCount < (L.leafVertex j).val := by
    change L.rootCount < L.rootCount + (j.val+1)
    omega
  have hc : L.leafVertex j ≠ L.center := fun he ↦ h.ne' (congrArg Fin.val he)
  simp only [sourceLabels, dite_eq_right (not_lt_of_ge h.le), dite_eq_right hc]
  apply congrArg X
  apply Fin.ext
  simp only [leafLabelIndex, Fin.val_cast]
  rw [L.leafNumber_vertex j]

private theorem root_node_label_before (k : Fin (L.outerRootArity+1)) (hk : k.val = L.leftCount) :
    L.outerRootLabelIndex k = (L.first 0).castSucc := by
  simp only [outerRootLabelIndex,dite_eq_left hk.le]
  exact Fin.ext hk

private theorem root_node_label_after (k : Fin (L.outerRootArity+1)) (hk : k.val = L.leftCount+1) :
    L.outerRootLabelIndex k = (L.last (Fin.last m)).succ := by
  have h : ¬k.val ≤ L.leftCount := by omega
  simp only [outerRootLabelIndex, dite_eq_right h]
  apply Fin.ext
  change k.val + ((L.last (Fin.last m)).val-L.leftCount) = (L.last (Fin.last m)).val+1
  have hL : L.leftCount ≤ (L.last (Fin.last m)).val :=
    (L.first_strictMono.monotone (Fin.zero_le _)).trans (L.first_le_last _)
  omega

private theorem leaf_label_output (i : Fin (m+1)) :
    L.leafLabelIndex i 0 = (L.first i).castSucc := by
  apply Fin.ext
  simp [leafLabelIndex]

private theorem leaf_label_final (i : Fin (m+1)) :
    L.leafLabelIndex i (Fin.last _) = (L.last i).succ := by
  apply Fin.ext
  change (L.first i).val + L.blockArity i = (L.last i).val+1
  have hL : (L.first i).val ≤ (L.last i).val := L.first_le_last i
  unfold blockArity
  omega

private theorem sourceParent_lt (e : Fin L.edgeCount) : L.sourceParent e < e.succ := by
  change (if e.val < L.rootCount then (0 : Fin (L.edgeCount+1)) else L.center) < e.succ
  split
  · exact Nat.zero_lt_succ _
  · rename_i h
    change L.rootCount < e.val+1
    omega

private theorem extra_edge_succ (e : Fin L.edgeCount) (he : e.val < L.rootCount) :
    e.succ = L.center := by
  have h := L.rootCount_le_one
  apply Fin.ext
  change e.val+1 = L.rootCount
  omega

private theorem sourceDistinctNodal (e f : Fin L.edgeCount)
    (hP : L.sourceParent e = L.sourceParent f) (hS : (L.sourceSlot e).val = (L.sourceSlot f).val) :
    e = f := by
  have hC := L.rootCount_le_one
  by_cases he : e.val < L.rootCount
  · by_cases hf : f.val < L.rootCount
    · apply Fin.ext
      omega
    · have hF : L.sourceParent f = L.center := by simp [sourceParent,hf]
      rw [L.sourceParent_extra he, hF] at hP
      have hz : 0 = L.rootCount := congrArg Fin.val hP
      omega
  by_cases hf : f.val < L.rootCount
  · have hE : L.sourceParent e = L.center := by simp [sourceParent,he]
    rw [hE, L.sourceParent_extra hf] at hP
    have hz : L.rootCount = 0 := congrArg Fin.val hP
    omega
  let j := L.edgeLeafNumber e (Nat.le_of_not_gt he)
  let k := L.edgeLeafNumber f (Nat.le_of_not_gt hf)
  have hje : L.leafEdge j = e := L.leafEdge_number _ _
  have hkf : L.leafEdge k = f := L.leafEdge_number _ _
  have h : L.leafAt j = L.leafAt k := by
    apply Subtype.ext
    apply Fin.ext
    rw [← L.sourceSlot_leaf j, ← L.sourceSlot_leaf k, hje, hkf, hS]
  rw [← hje, ← hkf, L.leafAt.injective h]

/-- The tree satisfies stability, rooted ordered incidence, and the stable
ordered label pair at every node. -/
theorem observedTree_valid (hm : 1 ≤ m) (X : Fin (n+2) → O) (Y : Fin (m+2) → O)
    (d : Domain (m+1))
    (hLeft : ∀ i : Fin (m+1), X (L.first i).castSucc = Y i.castSucc)
    (hRight : ∀ i : Fin (m+1), X (L.last i).succ = Y i.succ) :
    (L.observedTree X Y d).Valid := by
  refine ⟨L.sourceArity_stable hm, L.sourceParent_lt, L.sourceDistinctNodal, ?_⟩
  intro e
  change L.sourceLabels X Y (L.sourceParent e) (L.sourceSlot e).castSucc =
      L.sourceLabels X Y e.succ 0 ∧
    L.sourceLabels X Y (L.sourceParent e) (L.sourceSlot e).succ =
      L.sourceLabels X Y e.succ (Fin.last (L.sourceArity e.succ))
  by_cases he : e.val < L.rootCount
  · have hP : (L.sourceParent e).val < L.rootCount := by
      rw [L.sourceParent_extra he]
      exact (Nat.zero_le _).trans_lt he
    have hCenter := L.extra_edge_succ e he
    rw [L.sourceLabels_extra X Y hP, L.sourceLabels_extra X Y hP,
      L.sourceLabels_center X Y hCenter, L.sourceLabels_center X Y hCenter]
    constructor
    · rw [L.root_node_label_before _ (L.sourceSlot_extra e he)]
      exact (hLeft 0).trans (congrArg Y (Fin.ext rfl))
    · rw [L.root_node_label_after _ (congrArg (·+1) (L.sourceSlot_extra e he))]
      have hCast : (Fin.cast (congrArg (·+1)
          ((congrArg L.sourceArity hCenter).trans L.sourceArity_center))
            (Fin.last (L.sourceArity e.succ))) = (Fin.last m).succ := by
        apply Fin.ext
        exact ((congrArg L.sourceArity hCenter).trans L.sourceArity_center)
      rw [hCast]
      exact hRight (Fin.last m)
  let j := L.edgeLeafNumber e (Nat.le_of_not_gt he)
  have hje : L.leafEdge j = e := L.leafEdge_number _ _
  rw [← hje]
  have hC := L.sourceParent_leaf j
  have hjv := L.leafEdge_succ j
  let i := (L.leafAt j).val
  have hs : (L.sourceSlot (L.leafEdge j)).val = i.val := L.sourceSlot_leaf j
  rw [L.sourceLabels_center X Y hC, L.sourceLabels_center X Y hC]
  have H₁ : L.sourceLabels X Y (L.leafEdge j).succ 0 = X (L.first i).castSucc := by
    rw [hjv, L.sourceLabels_leaf X Y j]
    rw [show Fin.cast _ (0 : Fin (L.sourceArity (L.leafVertex j)+1)) =
      (0 : Fin (L.blockArity i+1)) from Fin.ext rfl]
    rw [L.leaf_label_output]
  have H₂ : L.sourceLabels X Y (L.leafEdge j).succ
      (Fin.last (L.sourceArity (L.leafEdge j).succ)) = X (L.last i).succ := by
    rw [hjv, L.sourceLabels_leaf X Y j]
    rw [show Fin.cast _ (Fin.last (L.sourceArity (L.leafVertex j))) =
      (Fin.last (L.blockArity i)) from Fin.ext (L.sourceArity_leaf j)]
    rw [L.leaf_label_final]
  rw [H₁,H₂,hLeft i,hRight i]
  exact ⟨congrArg Y (Fin.ext hs), congrArg Y (Fin.ext (congrArg (·+1) hs))⟩

end JainFirst.NativeInterface.V2.ComponentBlockLayout
