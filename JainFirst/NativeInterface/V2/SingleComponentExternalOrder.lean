module

public import JainFirst.NativeInterface.V2.SingleComponentPortIntervals
public import JainFirst.NativeInterface.V2.SingleComponentClusterLabels
import all JainFirst.NativeInterface.V2.SingleComponentPortIntervals
import all JainFirst.NativeInterface.V2.SingleComponentTree
import all JainFirst.NativeInterface.V2.SingleComponentBlockLayout
import all JainFirst.NativeInterface.V2.AffineExternalIntervals
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.TreeLimitExternalOrder
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence

/-! The observed-component tree's external inputs are exactly the original
finite marks, in their original order. -/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.ComponentBlockLayout

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ} (L : ComponentBlockLayout n m)
variable (X : Fin (n+2) → O) (Y : Fin (m+2) → O) (d : Domain (m+1))
local notation "T" => L.observedTree X Y d

private theorem sourceParent_eq_center (e : Fin L.edgeCount) (he : L.rootCount ≤ e.val) :
    L.sourceParent e = L.center := by
  simp [sourceParent,not_lt_of_ge he]

private theorem sourceParent_extra_or_center (e : Fin L.edgeCount) :
    L.sourceParent e = 0 ∨ L.sourceParent e = L.center := by
  unfold sourceParent
  split <;> simp

private theorem one_le_rootCount (h : 0 < L.exteriorCount) : 0 < L.rootCount := by
  simp [rootCount,h.ne']

private theorem center_ne_zero (h : 0 < L.rootCount) : L.center ≠ 0 := by
  intro hE
  have hv : L.rootCount = 0 := congrArg Fin.val hE
  exact h.ne' hv

private theorem root_slot_external (h₀ : 0 < L.rootCount)
    (i : Fin (L.sourceArity (0 : Fin (L.edgeCount+1)))) (hi : i.val ≠ L.leftCount) :
    (⟨0,i⟩ : (T).InputFlag) ∉ range (T).nodalInput := by
  rintro ⟨e,he⟩
  have hp : L.sourceParent e = 0 := congrArg Sigma.fst he
  have hs : (L.sourceSlot e).val = i.val :=
    congrArg (fun z : (T).InputFlag ↦ z.2.val) he
  by_cases h : e.val < L.rootCount
  · exact hi (hs.symm.trans (L.sourceSlot_extra e h))
  · rw [L.sourceParent_eq_center e (Nat.le_of_not_gt h)] at hp
    exact L.center_ne_zero h₀ hp

private theorem center_slot_external (i : Fin (L.sourceArity L.center))
    (hi : L.first (Fin.cast L.sourceArity_center i) = L.last (Fin.cast L.sourceArity_center i)) :
    (⟨L.center,i⟩ : (T).InputFlag) ∉ range (T).nodalInput := by
  rintro ⟨e,he⟩
  have hp : L.sourceParent e = L.center := congrArg Sigma.fst he
  have hs : (L.sourceSlot e).val = i.val :=
    congrArg (fun z : (T).InputFlag ↦ z.2.val) he
  by_cases h : e.val < L.rootCount
  · rw [L.sourceParent_extra h] at hp
    exact L.center_ne_zero ((Nat.zero_le e.val).trans_lt h) hp.symm
  · let j := L.edgeLeafNumber e (Nat.le_of_not_gt h)
    have hje : L.leafEdge j = e := L.leafEdge_number _ _
    have hI : (L.leafAt j).val = Fin.cast L.sourceArity_center i := by
      apply Fin.ext
      rw [← L.sourceSlot_leaf j,hje]
      exact hs
    have H := (L.leafAt j).property
    rw [hI,hi] at H
    exact (lt_irrefl _ H)

private theorem leaf_slot_external (j : Fin L.leafCount) (i : Fin (L.sourceArity (L.leafVertex j))) :
    (⟨L.leafVertex j,i⟩ : (T).InputFlag) ∉ range (T).nodalInput := by
  rintro ⟨e,he⟩
  have hp : L.sourceParent e = L.leafVertex j := congrArg Sigma.fst he
  rcases L.sourceParent_extra_or_center e with h | h
  · have hV : 0 = L.rootCount+(j.val+1) := congrArg Fin.val (h.symm.trans hp)
    omega
  · have hV : L.rootCount = L.rootCount+(j.val+1) := congrArg Fin.val (h.symm.trans hp)
    omega

/-- The parent index represented by an original external input. -/
def externalParentIndex (x : (T).ExternalInput) : Fin (n+1) :=
  ⟨(L.portInterval x.val.1 x.val.2).1,
    lt_of_le_of_lt ((L.portInterval_bounds _ _).1.trans (L.portInterval_bounds _ _).2)
      (Nat.lt_succ_self n)⟩

private theorem portInterval_at_path {a v : Fin ((T).edges+1)}
    (P : (T).DownPath a v) (i : Fin ((T).arity v)) :
    (L.portInterval a (P.firstSlot i)).1 ≤ (L.portInterval v i).1 ∧
      (L.portInterval v i).2 ≤ (L.portInterval a (P.firstSlot i)).2 := by
  induction P with
  | nil a => exact ⟨le_rfl,le_rfl⟩
  | cons e he P ih =>
    have hC := L.portInterval_child e (P.firstSlot i)
    change (L.portInterval _ (Fin.cast (congrArg L.sourceArity he) (L.sourceSlot e))).1 ≤ _ ∧
      _ ≤ (L.portInterval _ (Fin.cast (congrArg L.sourceArity he) (L.sourceSlot e))).2
    rw [L.portInterval_congr he]
    exact ⟨hC.1.trans (ih i).1,(ih i).2.trans hC.2⟩

theorem externalParentIndex_lt (hT : (T).Valid) {x y : (T).ExternalInput}
    (h : (T).recoveryExternalIndex hT x < (T).recoveryExternalIndex hT y) :
    L.externalParentIndex X Y d x < L.externalParentIndex X Y d y := by
  have hNe : x.val ≠ y.val := fun E ↦ h.ne (congrArg ((T).recoveryExternalIndex hT) (Subtype.ext E))
  obtain ⟨a,P,Q,hSep⟩ := externalFlagPaths_separate T hT _ _ _ _ x.property y.property hNe
  have hOrder := (T).firstSlot_lt_of_recoveryExternalIndex_lt hT P Q hSep h
  have hP := L.portInterval_at_path X Y d P x.val.2
  have hQ := L.portInterval_at_path X Y d Q y.val.2
  have hExt := L.portInterval_order a (P.firstSlot x.val.2) (Q.firstSlot y.val.2) hOrder
  exact ((L.portInterval_bounds x.val.1 x.val.2).1.trans hP.2).trans_lt (hExt.trans_le hQ.1)

theorem externalParentIndex_surjective :
    Surjective (L.externalParentIndex X Y d) := by
  intro k
  let a := L.leftCount
  let b := (L.last (Fin.last m)).val
  have hAB : a ≤ b := L.leftCount_le_last
  have hK := k.isLt
  have hB := (L.last (Fin.last m)).isLt
  by_cases h1 : k.val < a
  · have hEx : 0 < L.exteriorCount := by
      change 0 < a + L.rightCount
      omega
    have hRoot : 0 < L.rootCount := L.one_le_rootCount hEx
    let i : Fin (L.sourceArity (0 : Fin (L.edgeCount+1))) :=
      ⟨k.val,by
        rw [L.sourceArity_extra hRoot]
        change k.val < a+1+L.rightCount
        omega⟩
    let x : (T).ExternalInput := ⟨⟨0,i⟩,L.root_slot_external X Y d hRoot i h1.ne⟩
    refine ⟨x,Fin.ext ?_⟩
    change (L.portInterval (0 : Fin (L.edgeCount+1)) i).1 = k.val
    rw [L.portInterval_extra hRoot]
    simp only [rootPortInterval, ite_eq_left (show i.val < L.leftCount from h1)]
    rfl
  by_cases h2 : b < k.val
  · have hEx : 0 < L.exteriorCount := by
      change 0 < a+(n-b)
      omega
    have hRoot : 0 < L.rootCount := L.one_le_rootCount hEx
    let i : Fin (L.sourceArity (0 : Fin (L.edgeCount+1))) :=
      ⟨k.val-(b-a),by
        rw [L.sourceArity_extra hRoot]
        change k.val-(b-a) < a+1+(n-b)
        omega⟩
    have hI : a < i.val := by change a < k.val-(b-a); omega
    let x : (T).ExternalInput := ⟨⟨0,i⟩,L.root_slot_external X Y d hRoot i hI.ne'⟩
    refine ⟨x,Fin.ext ?_⟩
    change (L.portInterval (0 : Fin (L.edgeCount+1)) i).1 = k.val
    rw [L.portInterval_extra hRoot]
    have hShort : ¬i.val < L.leftCount := not_lt_of_ge hI.le
    have hEq : i.val ≠ L.leftCount := hI.ne'
    simp only [rootPortInterval, ite_eq_right hShort, ite_eq_right hEq]
    change k.val-(b-a)+(b-a) = k.val
    omega
  obtain ⟨j,hL,hR⟩ := L.covers k (Nat.le_of_not_gt h1) (Nat.le_of_not_gt h2)
  rcases lt_or_eq_of_le (L.first_le_last j) with hb | hb
  · let l := L.leafAt.symm ⟨j,hb⟩
    have hJ : (L.leafAt l).val = j := congrArg Subtype.val (L.leafAt.apply_symm_apply _)
    let i : Fin (L.sourceArity (L.leafVertex l)) :=
      ⟨k.val-(L.first j).val,by
        rw [L.sourceArity_leaf l,hJ]
        unfold blockArity
        have hL' : (L.first j).val ≤ k.val := hL
        have hR' : k.val ≤ (L.last j).val := hR
        omega⟩
    let x : (T).ExternalInput := ⟨⟨L.leafVertex l,i⟩,L.leaf_slot_external X Y d l i⟩
    refine ⟨x,Fin.ext ?_⟩
    change (L.portInterval (L.leafVertex l) i).1 = k.val
    rw [L.portInterval_leaf,hJ]
    change (L.first j).val+(k.val-(L.first j).val) = k.val
    have hL' : (L.first j).val ≤ k.val := hL
    omega
  · have hk : k = L.first j := le_antisymm (hb ▸ hR) hL
    let i := Fin.cast L.sourceArity_center.symm j
    have hi : Fin.cast L.sourceArity_center i = j := Fin.ext rfl
    let x : (T).ExternalInput := ⟨⟨L.center,i⟩,L.center_slot_external X Y d i (by rwa [hi])⟩
    refine ⟨x,Fin.ext ?_⟩
    change (L.portInterval L.center i).1 = k.val
    rw [L.portInterval_center rfl]
    exact congrArg Fin.val hk.symm

theorem externalParentIndex_injective (hT : (T).Valid) :
    Injective (L.externalParentIndex X Y d) := by
  intro x y h
  rcases lt_trichotomy ((T).recoveryExternalIndex hT x) ((T).recoveryExternalIndex hT y) with H | H | H
  · exact ((L.externalParentIndex_lt X Y d hT H).ne h).elim
  · exact ((T).recoveryExternalIndex hT).injective H
  · exact ((L.externalParentIndex_lt X Y d hT H).ne h.symm).elim

theorem observedTree_sewnArity (hT : (T).Valid) : (T).sewnArity = n+1 := by
  let J : (T).ExternalInput ≃ Fin (n+1) := Equiv.ofBijective (L.externalParentIndex X Y d)
    ⟨L.externalParentIndex_injective X Y d hT,L.externalParentIndex_surjective X Y d⟩
  have h := Fintype.card_congr (((T).recoveryExternalIndex hT).symm.trans J)
  simpa only [Fintype.card_fin] using h

/-- The explicit external index is literally the canonical fully sewn
parent's index, with the sewn arity transported along its proved equality. -/
theorem externalParentIndex_eq_recovery (hT : (T).Valid) (x : (T).ExternalInput) :
    L.externalParentIndex X Y d x =
      Fin.cast (L.observedTree_sewnArity X Y d hT) ((T).recoveryExternalIndex hT x) := by
  let J := (T).recoveryExternalIndex hT
  let hA := L.observedTree_sewnArity X Y d hT
  let E (i : Fin (T).sewnArity) := Fin.cast hA.symm (L.externalParentIndex X Y d (J.symm i))
  have hE : StrictMono E := by
    intro i j hij
    apply L.externalParentIndex_lt X Y d hT
    rw [J.apply_symm_apply,J.apply_symm_apply]
    exact hij
  have H := congrFun hE.eq_id (J x)
  change Fin.cast hA.symm (L.externalParentIndex X Y d (J.symm (J x))) = J x at H
  rw [J.symm_apply_apply] at H
  exact Fin.ext (congrArg (fun i : Fin (T).sewnArity ↦ i.val) H)

end JainFirst.NativeInterface.V2.ComponentBlockLayout
