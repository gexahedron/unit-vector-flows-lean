module

public import JainFirst.NativeInterface.V2.SingleComponentTree
import all JainFirst.NativeInterface.V2.SingleComponentTree
import all JainFirst.NativeInterface.V2.SingleComponentBlockLayout
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.EdgeContraction

/-! An original input of the observed-component tree represents one exact
integer interval in the parent finite list. Intervals are ordered, and a
child's inputs partition its incident parent interval. -/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.ComponentBlockLayout

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ} (L : ComponentBlockLayout n m)

def rootPortInterval (k : ℕ) : ℕ × ℕ :=
  if k < L.leftCount then (k,k)
  else if k = L.leftCount then (L.leftCount,(L.last (Fin.last m)).val)
  else (k+((L.last (Fin.last m)).val-L.leftCount),k+((L.last (Fin.last m)).val-L.leftCount))

private theorem leftCount_le_last : L.leftCount ≤ (L.last (Fin.last m)).val :=
  (L.first_strictMono.monotone (Fin.zero_le _)).trans (L.first_le_last _)

/-- The first and last parent indices read through this input flag. -/
def portInterval (v : Fin (L.edgeCount+1)) (i : Fin (L.sourceArity v)) : ℕ × ℕ :=
  if h : v.val < L.rootCount then L.rootPortInterval i.val
  else if hc : v = L.center then
    let j := Fin.cast ((congrArg L.sourceArity hc).trans L.sourceArity_center) i
    ((L.first j).val,(L.last j).val)
  else
    let hv : L.rootCount < v.val := lt_of_le_of_ne
      (Nat.le_of_not_gt h) (fun he ↦ hc (Fin.ext he.symm))
    let j := (L.leafAt (L.leafNumber v hv)).val
    ((L.first j).val+i.val,(L.first j).val+i.val)

theorem portInterval_extra {v : Fin (L.edgeCount+1)} (hv : v.val < L.rootCount)
    (i : Fin (L.sourceArity v)) :
    L.portInterval v i = L.rootPortInterval i.val := by
  simp only [portInterval,dite_eq_left hv]

theorem portInterval_center {v : Fin (L.edgeCount+1)} (hv : v = L.center)
    (i : Fin (L.sourceArity v)) :
    let j := Fin.cast ((congrArg L.sourceArity hv).trans L.sourceArity_center) i
    L.portInterval v i = ((L.first j).val,(L.last j).val) := by
  dsimp only
  have h : ¬v.val < L.rootCount := by rw [hv]; exact Nat.lt_irrefl _
  simp only [portInterval,dite_eq_right h,dite_eq_left hv]

theorem portInterval_leaf (j : Fin L.leafCount)
    (i : Fin (L.sourceArity (L.leafVertex j))) :
    let w := (L.first (L.leafAt j).val).val+i.val
    L.portInterval (L.leafVertex j) i = (w,w) := by
  dsimp only
  have h : L.rootCount < (L.leafVertex j).val := by
    change L.rootCount < L.rootCount + (j.val+1)
    omega
  have hc : L.leafVertex j ≠ L.center := fun he ↦ h.ne' (congrArg Fin.val he)
  simp only [portInterval,dite_eq_right (not_lt_of_ge h.le),dite_eq_right hc,leafNumber_vertex]

private theorem portInterval_congr {v w : Fin (L.edgeCount+1)} (h : v = w)
    (i : Fin (L.sourceArity v)) :
    L.portInterval w (Fin.cast (congrArg L.sourceArity h) i) = L.portInterval v i := by
  subst w
  rfl

theorem portInterval_bounds (v : Fin (L.edgeCount+1)) (i : Fin (L.sourceArity v)) :
    (L.portInterval v i).1 ≤ (L.portInterval v i).2 ∧ (L.portInterval v i).2 ≤ n := by
  by_cases hv : v.val < L.rootCount
  · rw [L.portInterval_extra hv]
    have hi : i.val < L.outerRootArity := i.isLt.trans_le (L.sourceArity_extra hv).le
    have hl := L.leftCount_le_last
    have hr := (L.last (Fin.last m)).isLt
    have h := (L.first 0).isLt
    unfold rootPortInterval
    split
    · simp only [le_refl,true_and]
      unfold leftCount at *
      omega
    split
    · exact ⟨hl,Nat.le_of_lt_succ hr⟩
    · simp only [le_refl,true_and]
      unfold outerRootArity rightCount at hi
      omega
  by_cases hc : v = L.center
  · rw [L.portInterval_center hc]
    exact ⟨L.first_le_last _,Nat.le_of_lt_succ (L.last _).isLt⟩
  have hw : L.rootCount < v.val := lt_of_le_of_ne (Nat.le_of_not_gt hv)
    (fun he ↦ hc (Fin.ext he.symm))
  let j := L.leafNumber v hw
  let hJ : L.leafVertex j = v := L.leafVertex_number v hw
  let a := Fin.cast (congrArg L.sourceArity hJ.symm) i
  rw [show L.portInterval v i = L.portInterval (L.leafVertex j) a from
    (L.portInterval_congr hJ.symm i).symm, L.portInterval_leaf]
  have ha : a.val < L.blockArity (L.leafAt j).val :=
    a.isLt.trans_le (L.sourceArity_leaf j).le
  unfold blockArity at ha
  have hb := (L.last (L.leafAt j).val).isLt
  exact ⟨le_rfl,by omega⟩

/-- Every mark in an earlier input interval precedes every mark in a later input interval. -/
theorem portInterval_order (v : Fin (L.edgeCount+1)) (i j : Fin (L.sourceArity v)) (hij : i < j) :
    (L.portInterval v i).2 < (L.portInterval v j).1 := by
  by_cases hv : v.val < L.rootCount
  · rw [L.portInterval_extra hv,L.portInterval_extra hv]
    have h : i.val < j.val := hij
    have hLR := L.leftCount_le_last
    unfold rootPortInterval
    split <;> split <;> (try split) <;> (try split) <;> simp_all <;> omega
  by_cases hc : v = L.center
  · rw [L.portInterval_center hc,L.portInterval_center hc]
    exact L.separated _ _ hij
  have hw : L.rootCount < v.val := lt_of_le_of_ne (Nat.le_of_not_gt hv)
    (fun he ↦ hc (Fin.ext he.symm))
  let l := L.leafNumber v hw
  let hJ : L.leafVertex l = v := L.leafVertex_number v hw
  let a := Fin.cast (congrArg L.sourceArity hJ.symm) i
  let b := Fin.cast (congrArg L.sourceArity hJ.symm) j
  rw [(L.portInterval_congr hJ.symm i).symm,(L.portInterval_congr hJ.symm j).symm]
  rw [L.portInterval_leaf,L.portInterval_leaf]
  exact Nat.add_lt_add_left (show a.val < b.val from hij) _

theorem portInterval_child (e : Fin L.edgeCount) (i : Fin (L.sourceArity e.succ)) :
    (L.portInterval (L.sourceParent e) (L.sourceSlot e)).1 ≤ (L.portInterval e.succ i).1 ∧
      (L.portInterval e.succ i).2 ≤ (L.portInterval (L.sourceParent e) (L.sourceSlot e)).2 := by
  by_cases he : e.val < L.rootCount
  · have hP : (L.sourceParent e).val < L.rootCount := by
      rw [L.sourceParent_extra he]
      exact (Nat.zero_le _).trans_lt he
    rw [L.portInterval_extra hP,L.portInterval_center (L.extra_edge_succ e he),
      L.sourceSlot_extra e he]
    simp only [rootPortInterval,lt_irrefl,ite_false,ite_true]
    exact ⟨L.first_strictMono.monotone (Fin.zero_le _),
      L.last_strictMono.monotone (Fin.le_last _)⟩
  let j := L.edgeLeafNumber e (Nat.le_of_not_gt he)
  have hje : L.leafEdge j = e := L.leafEdge_number _ _
  have hv : e.succ = L.leafVertex j := (congrArg Fin.succ hje).symm.trans (L.leafEdge_succ j)
  have hp : L.sourceParent e = L.center := (congrArg L.sourceParent hje).symm.trans (L.sourceParent_leaf j)
  let a := Fin.cast (congrArg L.sourceArity hv) i
  rw [L.portInterval_center hp, ← L.portInterval_congr hv i, L.portInterval_leaf]
  have hSlot : (Fin.cast ((congrArg L.sourceArity hp).trans L.sourceArity_center) (L.sourceSlot e))
      = (L.leafAt j).val := by
    apply Fin.ext
    change (L.sourceSlot e).val = (L.leafAt j).val.val
    rw [← hje,L.sourceSlot_leaf]
  rw [hSlot]
  have ha : a.val < L.blockArity (L.leafAt j).val :=
    a.isLt.trans_le (L.sourceArity_leaf j).le
  unfold blockArity at ha
  exact ⟨by omega,by omega⟩

end JainFirst.NativeInterface.V2.ComponentBlockLayout
