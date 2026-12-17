module

public import JainFirst.NativeInterface.V2.SingleComponentExternalOrder
import all JainFirst.NativeInterface.V2.SingleComponentExternalOrder
import all JainFirst.NativeInterface.V2.SingleComponentPortIntervals
import all JainFirst.NativeInterface.V2.SingleComponentTree
import all JainFirst.NativeInterface.V2.SingleComponentBlockLayout
import all JainFirst.NativeInterface.V2.SingleComponentClusterLabels
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.Floer.V4.Coherence

/-! The observed-component tree has the original parent label list and the
original ordered pair at each persistent external input. -/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

namespace ComponentBlockLayout

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ} (L : ComponentBlockLayout n m)
variable (X : Fin (n+2) → O) (Y : Fin (m+2) → O) (d : Domain (m+1))
local notation "T" => L.observedTree X Y d

private theorem external_extra_slot_ne {v : Fin (L.edgeCount+1)} (hv : v.val < L.rootCount)
    (i : Fin (L.sourceArity v)) (hi : (⟨v,i⟩ : (T).InputFlag) ∉ range (T).nodalInput) :
    i.val ≠ L.leftCount := by
  intro h
  have hv₀ : v = 0 := Fin.ext (by
    change v.val = 0
    have hRoot := L.rootCount_le_one
    omega)
  let e : Fin L.edgeCount := ⟨0,by unfold edgeCount; omega⟩
  have he : e.val < L.rootCount := (Nat.zero_le _).trans_lt hv
  have hP := (L.sourceParent_extra he).trans hv₀.symm
  have hS := (L.sourceSlot_extra e he).trans h.symm
  exact hi ⟨e,dependentFin_ext (T).arity hP hS⟩

private theorem external_center_slot_single (i : Fin (L.sourceArity L.center))
    (hi : (⟨L.center,i⟩ : (T).InputFlag) ∉ range (T).nodalInput) :
    L.first (Fin.cast L.sourceArity_center i) = L.last (Fin.cast L.sourceArity_center i) := by
  by_contra hne
  let a := Fin.cast L.sourceArity_center i
  let j := L.leafAt.symm ⟨a,lt_of_le_of_ne (L.first_le_last a) hne⟩
  let e := L.leafEdge j
  have hP := L.sourceParent_leaf j
  have hJ : (L.leafAt j).val = a := congrArg Subtype.val (L.leafAt.apply_symm_apply _)
  have hS : (L.sourceSlot e).val = i.val :=
    (L.sourceSlot_leaf j).trans (congrArg Fin.val hJ)
  exact hi ⟨e,dependentFin_ext (T).arity hP hS⟩

/-- Every external input of the constructed tree has a singleton interval
in the parent list. -/
theorem external_portInterval_singleton (x : (T).ExternalInput) :
    (L.portInterval x.val.1 x.val.2).1 = (L.portInterval x.val.1 x.val.2).2 := by
  rcases x with ⟨⟨v,i⟩,hi⟩
  by_cases hv : v.val < L.rootCount
  · have hN := L.external_extra_slot_ne X Y d hv i hi
    rw [L.portInterval_extra hv]
    change (L.rootPortInterval i.val).1 = (L.rootPortInterval i.val).2
    by_cases H : i.val < L.leftCount <;> simp [rootPortInterval,H,hN]
  by_cases hc : v = L.center
  · subst v
    rw [L.portInterval_center (rfl : L.center = L.center)]
    exact congrArg Fin.val (L.external_center_slot_single X Y d i hi)
  have hf : L.rootCount < v.val := lt_of_le_of_ne (Nat.le_of_not_gt hv)
    (fun h ↦ hc (Fin.ext h.symm))
  obtain ⟨j,rfl⟩ : ∃ j, L.leafVertex j = v := ⟨L.leafNumber v hf,L.leafVertex_number v hf⟩
  rw [L.portInterval_leaf]

/-- Both labels at an external input are those at its actual parent index. -/
theorem observedTree_external_inputLabels
    (hLeft : ∀ i : Fin (m+1), X (L.first i).castSucc = Y i.castSucc)
    (hRight : ∀ i : Fin (m+1), X (L.last i).succ = Y i.succ)
    (x : (T).ExternalInput) :
    (T).inputLabels x.val =
      (X (L.externalParentIndex X Y d x).castSucc,X (L.externalParentIndex X Y d x).succ) := by
  rcases x with ⟨⟨v,i⟩,hi⟩
  let x : (T).ExternalInput := ⟨⟨v,i⟩,hi⟩
  let j := L.externalParentIndex X Y d x
  change (L.sourceLabels X Y v i.castSucc,L.sourceLabels X Y v i.succ) = (X j.castSucc,X j.succ)
  by_cases hv : v.val < L.rootCount
  · have hvN := L.external_extra_slot_ne X Y d hv i hi
    rw [L.sourceLabels_extra X Y hv,L.sourceLabels_extra X Y hv]
    have hJ : j.val = (L.rootPortInterval i.val).1 := by
      change (L.portInterval v i).1 = _
      rw [L.portInterval_extra hv]
    rcases lt_or_gt_of_ne hvN with h | h
    · have hJ' : j.val = i.val := by rwa [rootPortInterval,ite_eq_left h] at hJ
      refine Prod.ext (congrArg X (Fin.ext ?_)) (congrArg X (Fin.ext ?_))
      · simpa [outerRootLabelIndex,h.le] using hJ'.symm
      · have h' : i.val+1 ≤ L.leftCount := h
        simpa [outerRootLabelIndex,h'] using hJ'.symm
    · have hJ' : j.val = i.val+((L.last (Fin.last m)).val-L.leftCount) := by
        rwa [rootPortInterval,ite_eq_right (not_lt_of_ge h.le),ite_eq_right h.ne'] at hJ
      refine Prod.ext (congrArg X (Fin.ext ?_)) (congrArg X (Fin.ext ?_))
      · simpa [outerRootLabelIndex,h.not_ge] using hJ'.symm
      · have h' : ¬i.val+1 ≤ L.leftCount := by omega
        simp [outerRootLabelIndex,h']
        omega
  by_cases hc : v = L.center
  · subst v
    let a := Fin.cast L.sourceArity_center i
    have hJ : j = L.first a := Fin.ext (congrArg Prod.fst (L.portInterval_center rfl i))
    let hR := L.external_center_slot_single X Y d i hi
    rw [L.sourceLabels_center X Y rfl,L.sourceLabels_center X Y rfl,hJ]
    refine Prod.ext ?_ ?_
    · exact (congrArg Y (Fin.ext rfl)).trans (hLeft a).symm
    · rw [hR]
      exact (congrArg Y (Fin.ext rfl)).trans (hRight a).symm
  have hf : L.rootCount < v.val := lt_of_le_of_ne (Nat.le_of_not_gt hv)
    (fun h ↦ hc (Fin.ext h.symm))
  obtain ⟨l,rfl⟩ : ∃ l, L.leafVertex l = v := ⟨L.leafNumber v hf,L.leafVertex_number v hf⟩
  let a := (L.leafAt l).val
  have hJ : j.val = (L.first a).val+i.val := congrArg Prod.fst (L.portInterval_leaf l i)
  rw [L.sourceLabels_leaf X Y l,L.sourceLabels_leaf X Y l]
  refine Prod.ext (congrArg X (Fin.ext ?_)) (congrArg X (Fin.ext ?_))
  · exact hJ.symm
  · change (L.first a).val+(i.val+1) = j.val+1
    omega

private theorem affineParentExternalIndex_unit_recovery (U : DomainTree O) (hU : U.Valid) (b : ℕ) :
    U.affineParentExternalIndex hU (U.unitSewingParameter b) (U.unitSewingParameter_positive b) =
      U.recoveryExternalIndex hU := by
  cases U
  rfl

/-- Sewing the observed-component tree gives the original ordered parent label list. -/
theorem observedTree_parentLabels (hT : (T).Valid)
    (hLeft : ∀ i : Fin (m+1), X (L.first i).castSucc = Y i.castSucc)
    (hRight : ∀ i : Fin (m+1), X (L.last i).succ = Y i.succ)
    (i : Fin ((T).sewnArity+1)) :
    (T).affineParentLabels hT (T).bodyCount i =
      X (Fin.cast (congrArg (·+1) (L.observedTree_sewnArity X Y d hT)) i) := by
  let J := (T).recoveryExternalIndex hT
  let hAr := L.observedTree_sewnArity X Y d hT
  have H (j : Fin (T).sewnArity) :
      ((T).affineParentLabels hT (T).bodyCount j.castSucc,(T).affineParentLabels hT (T).bodyCount j.succ) =
        (X (Fin.cast hAr j).castSucc,X (Fin.cast hAr j).succ) := by
    let x := J.symm j
    have hJ : (T).recoveryExternalIndex hT x = j := J.apply_symm_apply j
    have hI := L.externalParentIndex_eq_recovery X Y d hT x
    rw [hJ] at hI
    have hT₀ := (T).affineParentExternalIndex_labels hT ((T).unitSewingParameter (T).bodyCount)
      ((T).unitSewingParameter_positive (T).bodyCount) x
    have hI' : (T).affineParentExternalIndex hT ((T).unitSewingParameter (T).bodyCount)
       ((T).unitSewingParameter_positive (T).bodyCount) x = j := by
      rw [affineParentExternalIndex_unit_recovery]
      exact hJ
    rw [hI'] at hT₀
    exact hT₀.trans ((L.observedTree_external_inputLabels X Y d hLeft hRight x).trans
      (congrArg (fun k : Fin (n+1) ↦ (X k.castSucc,X k.succ)) hI))
  have hn : 0 < (T).sewnArity := lt_of_lt_of_le (by decide : 0 < 2) ((T).sewnArity_stable hT)
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (congrArg Prod.fst (H ⟨0,hn⟩)).trans (congrArg X (Fin.ext rfl))
  · exact (congrArg Prod.snd (H j)).trans (congrArg X (Fin.ext rfl))

end ComponentBlockLayout

/-- Both endpoints of every finite cluster give the observed ordered nodal
label pair, including the final cluster next to the wrapped output side. -/
theorem componentLimit_blockEndLabels {O : Type} {n m : ℕ}
    {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)}
    {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
    (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π) :
    let L := componentLimit_blockLayout hm hφ
    (∀ i, X (L.first i).castSucc = Y i.castSucc) ∧
    (∀ i, X (L.last i).succ = Y i.succ) := by
  let L := componentLimit_blockLayout hm hφ
  obtain ⟨hL,hR⟩ := componentLimit_clusterBoundaryLabels hm hφ
  have hL' : ∀ i, X (L.first i).castSucc = Y i.castSucc := hL
  refine ⟨hL',fun i ↦ ?_⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact hR.trans (congrArg Y (Fin.ext rfl))
  · have h := L.adjacent j.castSucc j.succ rfl
    have he : (L.last j.castSucc).succ = (L.first j.succ).castSucc := Fin.ext h
    rw [he,hL']
    exact congrArg Y (Fin.ext rfl)

end JainFirst.NativeInterface.V2
