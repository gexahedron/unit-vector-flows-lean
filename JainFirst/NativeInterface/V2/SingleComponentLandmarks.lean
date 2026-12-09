module

public import JainFirst.NativeInterface.V2.SingleComponentExternalOrder
import all JainFirst.NativeInterface.V2.SingleComponentExternalOrder
import all JainFirst.NativeInterface.V2.SingleComponentPortIntervals
import all JainFirst.NativeInterface.V2.SingleComponentTree
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.EdgeContraction

/-! The measured affine landmarks are exactly the endpoints of the original
parent blocks. These identities also cover the optional outer root. -/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.ComponentBlockLayout

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ} (L : ComponentBlockLayout n m)

private theorem portInterval_child_endpoints (e : Fin L.edgeCount)
    (i j : Fin (L.sourceArity e.succ)) (hi : i.val = 0) (hj : j.val+1 = L.sourceArity e.succ) :
    ((L.portInterval e.succ i).1,(L.portInterval e.succ j).2) =
      L.portInterval (L.sourceParent e) (L.sourceSlot e) := by
  by_cases he : e.val < L.rootCount
  · have hP : (L.sourceParent e).val < L.rootCount := by
      rw [L.sourceParent_extra he]
      exact (Nat.zero_le _).trans_lt he
    let hc := L.extra_edge_succ e he
    let hAr := (congrArg L.sourceArity hc).trans L.sourceArity_center
    have hI : Fin.cast hAr i = 0 := Fin.ext hi
    have hJ : Fin.cast hAr j = Fin.last m := Fin.ext (by
      have h : L.sourceArity e.succ = m+1 := hAr
      change j.val = m
      omega)
    rw [L.portInterval_extra hP,L.portInterval_center hc,L.portInterval_center hc,
      L.sourceSlot_extra e he,hI,hJ]
    simp only [rootPortInterval,lt_irrefl,ite_false,ite_true]
    rfl
  let k := L.edgeLeafNumber e (Nat.le_of_not_gt he)
  have hke : L.leafEdge k = e := L.leafEdge_number _ _
  let hv : e.succ = L.leafVertex k := (congrArg Fin.succ hke).symm.trans (L.leafEdge_succ k)
  let hp : L.sourceParent e = L.center := (congrArg L.sourceParent hke).symm.trans (L.sourceParent_leaf k)
  let a := (L.leafAt k).val
  have hSlot : (Fin.cast ((congrArg L.sourceArity hp).trans L.sourceArity_center) (L.sourceSlot e)) = a := by
    apply Fin.ext
    change (L.sourceSlot e).val = (L.leafAt k).val.val
    rw [← hke,L.sourceSlot_leaf]
  rw [L.portInterval_center hp, ← L.portInterval_congr hv i, ← L.portInterval_congr hv j,
    L.portInterval_leaf,L.portInterval_leaf,hSlot]
  have hA : L.sourceArity e.succ = L.blockArity a :=
    (congrArg L.sourceArity hv).trans (L.sourceArity_leaf k)
  have hB : (L.first a).val ≤ (L.last a).val := L.first_le_last a
  refine Prod.ext ?_ ?_
  · change (L.first a).val+i.val = (L.first a).val
    rw [hi,add_zero]
  · change (L.first a).val+j.val = (L.last a).val
    have hJ := hj.trans hA
    unfold blockArity at hJ
    omega

variable (X : Fin (n+2) → O) (Y : Fin (m+2) → O) (d : Domain (m+1))
local notation "T" => L.observedTree X Y d

private theorem leftmostExternal_portIndex (hT : (T).Valid) (x : (T).InputFlag) :
    (L.externalParentIndex X Y d ((T).leftmostExternal hT x)).val =
      (L.portInterval x.1 x.2).1 := by
  have H (N : ℕ) : ∀ y : (T).InputFlag, (T).edges-y.1.val = N →
      (L.externalParentIndex X Y d ((T).leftmostExternal hT y)).val =
        (L.portInterval y.1 y.2).1 := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro y hN
      rw [leftmostExternal]
      split
      · rename_i h
        let e := h.choose
        have hLt : (T).edges-e.succ.val < N := (externalRecMeasure hT y e h.choose_spec).trans_eq hN
        have h₀ := ih _ hLt ((T).firstFlag hT e.succ) rfl
        have hlast : (((T).lastFlag hT e.succ).2).val+1 = L.sourceArity e.succ :=
          congrArg Fin.val (lastFlag_succ_eq (T) hT e.succ)
        have hP := congrArg Prod.fst (L.portInterval_child_endpoints e
          ((T).firstFlag hT e.succ).2 ((T).lastFlag hT e.succ).2 rfl hlast)
        have hQ := congrArg (fun x : (T).InputFlag ↦ (L.portInterval x.1 x.2).1) h.choose_spec
        exact h₀.trans (hP.trans hQ)
      · rfl
  exact H _ x rfl

private theorem rightmostExternal_portIndex (hT : (T).Valid) (x : (T).InputFlag)
    (hExt : ∀ y : (T).ExternalInput, (L.portInterval y.val.1 y.val.2).1 = (L.portInterval y.val.1 y.val.2).2) :
    (L.externalParentIndex X Y d ((T).rightmostExternal hT x)).val =
      (L.portInterval x.1 x.2).2 := by
  have H (N : ℕ) : ∀ y : (T).InputFlag, (T).edges-y.1.val = N →
      (L.externalParentIndex X Y d ((T).rightmostExternal hT y)).val =
        (L.portInterval y.1 y.2).2 := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro y hN
      rw [rightmostExternal]
      split
      · rename_i h
        let e := h.choose
        have hLt : (T).edges-e.succ.val < N := (externalRecMeasure hT y e h.choose_spec).trans_eq hN
        have h₀ := ih _ hLt ((T).lastFlag hT e.succ) rfl
        have hlast : (((T).lastFlag hT e.succ).2).val+1 = L.sourceArity e.succ :=
          congrArg Fin.val (lastFlag_succ_eq (T) hT e.succ)
        have hP := congrArg Prod.snd (L.portInterval_child_endpoints e
          ((T).firstFlag hT e.succ).2 ((T).lastFlag hT e.succ).2 rfl hlast)
        have hQ := congrArg (fun x : (T).InputFlag ↦ (L.portInterval x.1 x.2).2) h.choose_spec
        exact h₀.trans (hP.trans hQ)
      · rename_i h
        exact hExt ⟨y,fun ⟨e,he⟩ ↦ h ⟨e,he⟩⟩
  exact H _ x rfl

/-- Each recovery anchor uses the left endpoint of its actual flag interval. -/
theorem recoveryFlagIndex_eq_portInterval (hT : (T).Valid) (x : (T).InputFlag) :
    ((T).recoveryFlagIndex hT x).val = (L.portInterval x.1 x.2).1 := by
  have hJ := congrArg Fin.val
    (L.externalParentIndex_eq_recovery X Y d hT ((T).leftmostExternal hT x))
  exact hJ.symm.trans (L.leftmostExternal_portIndex X Y d hT x)

/-- The measured full width uses the right endpoint of the last flag. -/
private theorem recoveryWidthIndex_eq_portInterval (hT : (T).Valid) (v : Fin ((T).edges+1))
    (hExt : ∀ y : (T).ExternalInput, (L.portInterval y.val.1 y.val.2).1 = (L.portInterval y.val.1 y.val.2).2) :
    ((T).recoveryWidthIndex hT v).val = (L.portInterval v ((T).lastFlag hT v).2).2 := by
  have hJ := congrArg Fin.val
    (L.externalParentIndex_eq_recovery X Y d hT ((T).rightmostExternal hT ((T).lastFlag hT v)))
  exact hJ.symm.trans (L.rightmostExternal_portIndex X Y d hT _ hExt)

end JainFirst.NativeInterface.V2.ComponentBlockLayout
