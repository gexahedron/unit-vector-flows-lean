module

public import JainFirst.NativeInterface.V2.SingleComponentRecoveredBody
public import JainFirst.NativeInterface.V2.SingleComponentCompressionEstimates
import all JainFirst.NativeInterface.V2.SingleComponentRecoveredBody
import all JainFirst.NativeInterface.V2.SingleComponentCompressionEstimates
import all JainFirst.NativeInterface.V2.SingleComponentTreeLabels
import all JainFirst.NativeInterface.V2.SingleComponentTree
import all JainFirst.NativeInterface.V2.SingleComponentLandmarks
import all JainFirst.NativeInterface.V2.SingleComponentPortIntervals
import all JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.NativeInterface.V2.AffineRecoveryFrameMeasurements
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.Floer.V4.Coherence
import Mathlib.Topology.Algebra.Order.Field

/-! Every edge incident to the observed component has the required
calibrated gap ratios. Other bodies may drift arbitrarily inside their
fixed extremal frames. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.SingleComponentRecovery

open Floer DomainTree MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {O : Type} {n m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)}
  {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "L" => (layout hm hφ)
local notation "T" => (tree hm hφ)
local notation "v" => ComponentBlockLayout.center (layout hm hφ)
local notation "hT" => (valid hm hφ)
local notation "hA" => (parentArity hm hφ)
local notation "hC" => (centerArity hm hφ)
local notation "P" => (typedParent hm hφ)

private theorem recoveryObservedCoordinate_tendsto (i : Fin ((T).arity v)) :
    Tendsto (fun k ↦ (T).recoveryLocalCoordinate hT (P k) v i) atTop
      (𝓝 (finiteCoordinate ((T).domain v) i)) := by
  rw [center_coordinate hm hφ i]
  apply centerPulledCoordinate_tendsto hm hφ
  rw [centerFlagIndex hm hφ i]
  exact cluster_firstFiniteClusterIndex _ _ (Fin.cast hC i)

/-- The full observed width is measured by its first and last cluster
endpoints and tends to the prescribed unbroken body width. -/
theorem recoveryObservedFullWidth_tendsto :
    Tendsto (fun k ↦ (T).recoveryFullWidth hT (P k) v) atTop
      (𝓝 (finiteCoordinate d (Fin.last m) - finiteCoordinate d 0)) := by
  let i := (T).recoveryWidthIndex hT v
  have H := centerPulledCoordinate_tendsto hm hφ (j := i) (Fin.last m) (by
    rw [centerWidthIndex hm hφ]
    exact cluster_lastFiniteClusterIndex _ _ (Fin.last m))
  have hFirst : (T).firstFiniteCoordinate hT v = finiteCoordinate d 0 :=
    center_coordinate hm hφ ((T).firstFlag hT v).2
  have H' := H.sub_const (finiteCoordinate d 0)
  apply H'.congr
  intro k
  rw [(T).recoveryFullWidth_eq_pulledSpan hT (P k) v,hFirst]

private theorem leaf_flag_in_cluster (j : Fin (L).leafCount)
    (i : Fin ((T).arity ((L).leafVertex j))) :
    π (Fin.cast hA ((T).recoveryFlagIndex hT ⟨(L).leafVertex j,i⟩)).succ = ((L).leafAt j).val.succ := by
  let a := (L).leafAt j
  let b := Fin.cast hA ((T).recoveryFlagIndex hT ⟨(L).leafVertex j,i⟩)
  have hb : b.val = ((L).first a.val).val + i.val := by
    change ((T).recoveryFlagIndex hT ⟨(L).leafVertex j,i⟩).val = _
    rw [(L).recoveryFlagIndex_eq_portInterval X Y d hT,(L).portInterval_leaf]
  have hAr : (T).arity ((L).leafVertex j) = (L).blockArity a.val := (L).sourceArity_leaf j
  change (T).arity ((L).leafVertex j) = ((L).last a.val).val + 1 - ((L).first a.val).val at hAr
  have hi := i.isLt.trans_le hAr.le
  have hL : ((L).first a.val).val ≤ ((L).last a.val).val := (L).first_le_last a.val
  apply mem_finiteClusterIndices.mp
  apply (componentLimit_mem_finiteClusterIndices_iff hm hφ a.val b).mpr
  change ((L).first a.val).val ≤ b.val ∧ b.val ≤ ((L).last a.val).val
  rw [hb]
  omega

theorem recoveryLeafDilation_tendsto (j : Fin (L).leafCount) :
    Tendsto (fun k ↦ (T).recoveryEdgeDilation hT (P k) ((L).leafEdge j)) atTop (𝓝 0) := by
  let w := (L).leafVertex j
  let a := (L).leafAt j
  let e := (L).leafEdge j
  have hC' : e.succ = w := (L).leafEdge_succ j
  have hP' : (T).parent e = v := (L).sourceParent_leaf j
  let l := (T).firstFlag hT w
  let r := (T).lastFlag hT w
  have hL := centerPulledCoordinate_tendsto hm hφ (j := (T).recoveryFlagIndex hT l) a.val
    (leaf_flag_in_cluster hm hφ j l.2)
  have hR := centerPulledCoordinate_tendsto hm hφ (j := (T).recoveryFlagIndex hT r) a.val
    (leaf_flag_in_cluster hm hφ j r.2)
  have H := (hR.sub hL).div_const (inputWidth ((T).domain w) (arity_pos hT w))
  rw [sub_self,zero_div] at H
  refine H.congr (fun k ↦ ?_)
  change _ = (T).recoveryComponentScale hT (P k) e.succ / (T).recoveryComponentScale hT (P k) ((T).parent e)
  rw [hC',hP', (T).recoveryComponentScale_ratio_eq_span hT]

private theorem recoveryLeafFullWidth_eq (j : Fin (L).leafCount) (k : ℕ) :
    (T).recoveryFullWidth hT (P k) ((L).leafVertex j) =
      inputWidth ((T).domain ((L).leafVertex j)) (arity_pos hT ((L).leafVertex j)) := by
  let w := (L).leafVertex j
  let a := ((T).lastFlag hT w).2
  have hI : (T).recoveryWidthIndex hT w = (T).recoveryFlagIndex hT ⟨w,a⟩ := by
    apply Fin.ext
    rw [(L).recoveryWidthIndex_eq_portInterval X Y d hT w ((L).external_portInterval_singleton X Y d),
      (L).recoveryFlagIndex_eq_portInterval X Y d hT,(L).portInterval_leaf]
  rw [(T).recoveryFullWidth_eq_pulledSpan hT, hI]
  change (T).recoveryLocalCoordinate hT (P k) w a - (T).firstFiniteCoordinate hT w = _
  rw [recoveryLocalCoordinate_last]
  rfl

private theorem leftmost_nodal_root_index (e : Fin (T).edges) (he : e.val < (L).rootCount) :
    Fin.cast hA ((T).recoveryFlagIndex hT ((T).nodalInput e)) = (L).first 0 := by
  have hp : ((T).parent e).val < (L).rootCount := by
    rw [show (T).parent e = 0 from (L).sourceParent_extra he]
    exact (Nat.zero_le _).trans_lt he
  apply Fin.ext
  change ((T).recoveryFlagIndex hT ⟨(T).parent e,(T).slot e⟩).val = _
  rw [(L).recoveryFlagIndex_eq_portInterval X Y d hT,(L).portInterval_extra hp,
    show ((T).slot e).val = (L).leftCount from (L).sourceSlot_extra e he]
  simp [ComponentBlockLayout.rootPortInterval,ComponentBlockLayout.leftCount]

private theorem centered_nodeCoordinate (e : Fin (T).edges) (he : e.val < (L).rootCount) (k : ℕ) :
    (T).recoveryPulledCoordinate hT (P k) v ((T).recoveryFlagIndex hT ((T).nodalInput e)) =
      finiteCoordinate d 0 := by
  rw [centerPulledCoordinate hm hφ, leftmost_nodal_root_index hm hφ e he, ComponentCalibration.coordinate_first]

private theorem outer_root_index_exterior (e : Fin (T).edges) (he : e.val < (L).rootCount)
    (j : Fin ((T).arity ((T).parent e))) (hj : j ≠ (T).slot e) :
    Fin.cast hA ((T).recoveryFlagIndex hT ⟨(T).parent e,j⟩) < (L).first 0 ∨
      (L).last (Fin.last m) < Fin.cast hA ((T).recoveryFlagIndex hT ⟨(T).parent e,j⟩) := by
  have hp : ((T).parent e).val < (L).rootCount := by
    rw [show (T).parent e = 0 from (L).sourceParent_extra he]
    exact (Nat.zero_le _).trans_lt he
  let k := Fin.cast hA ((T).recoveryFlagIndex hT ⟨(T).parent e,j⟩)
  have hK : k.val = ((L).rootPortInterval j.val).1 := by
    change ((T).recoveryFlagIndex hT ⟨(T).parent e,j⟩).val = _
    rw [(L).recoveryFlagIndex_eq_portInterval X Y d hT,(L).portInterval_extra hp]
  have hne : j.val ≠ (L).leftCount := fun h ↦ hj (Fin.ext (h.trans ((L).sourceSlot_extra e he).symm))
  rcases lt_or_gt_of_ne hne with h | h
  · left
    change k.val < (L).leftCount
    simpa only [ComponentBlockLayout.rootPortInterval, ite_eq_left h, hK] using h
  · right
    change ((L).last (Fin.last m)).val < k.val
    have hLR := (L).leftCount_le_last
    rw [hK,ComponentBlockLayout.rootPortInterval,ite_eq_right (not_lt_of_ge h.le),ite_eq_right h.ne']
    omega

private theorem outer_root_inverseObservedGap_tendsto (e : Fin (T).edges)
    (he : e.val < (L).rootCount)
    (i : Fin ((T).arity ((T).parent e))) (hi : i ≠ (T).slot e) :
    Tendsto (fun k ↦ ((T).recoveryPulledCoordinate hT (P k) v ((T).recoveryFlagIndex hT ((T).nodalInput e)) -
      (T).recoveryPulledCoordinate hT (P k) v ((T).recoveryFlagIndex hT ⟨(T).parent e,i⟩))⁻¹) atTop (𝓝 0) := by
  let a := (T).recoveryFlagIndex hT ⟨(T).parent e,i⟩
  let g (k : ℕ) := (T).recoveryPulledCoordinate hT (P k) v a
  have H := outer_root_index_exterior hm hφ e he i hi
  have hπ := (componentLimit_finiteMark_maps_output_iff hm hφ (Fin.cast hA a)).mpr H
  have hE := centerPulledCoordinate_escapes hm hφ (j := a) hπ
  have hN := centered_nodeCoordinate hm hφ e he
  rcases H with H | H
  · have hG : Tendsto g atTop atBot := hE.1 H
    have hGt : Tendsto (fun k ↦ finiteCoordinate d 0 - g k) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro b
      filter_upwards [Filter.tendsto_atBot.1 hG (finiteCoordinate d 0-b)] with k hk
      linarith
    apply (tendsto_inv_atTop_zero.comp hGt).congr
    intro k
    rw [Function.comp_apply,hN]
  · have hG : Tendsto g atTop atTop := hE.2 ((L).first_le_last _ |>.trans_lt H)
    have hGt : Tendsto (fun k ↦ finiteCoordinate d 0 - g k) atTop atBot := by
      apply Filter.tendsto_atBot.2
      intro b
      filter_upwards [Filter.tendsto_atTop.1 hG (finiteCoordinate d 0-b)] with k hk
      linarith
    apply (tendsto_inv_atBot_zero.comp hGt).congr
    intro k
    rw [Function.comp_apply,hN]

private theorem localCoordinate_of_vertex_eq {a b : Fin ((T).edges+1)} (h : a = b)
    (i : Fin ((T).arity a)) (k : ℕ) :
    (T).recoveryLocalCoordinate hT (P k) a i =
      (T).recoveryLocalCoordinate hT (P k) b (Fin.cast (congrArg (T).arity h) i) := by
  cases h
  rfl

/-- Every gap at the incoming root slot, or at an outgoing observed slot,
dominates the recovered edge dilation in the limit. -/
theorem recoveryDilation_div_incidentGap_tendsto (e : Fin (T).edges)
    (i : Fin ((T).arity ((T).parent e))) (hi : i ≠ (T).slot e) :
    Tendsto (fun k ↦ (T).recoveryEdgeDilation hT (P k) e /
      ((T).recoveryLocalCoordinate hT (P k) ((T).parent e) ((T).slot e) -
        (T).recoveryLocalCoordinate hT (P k) ((T).parent e) i)) atTop (𝓝 0) := by
  by_cases he : e.val < (L).rootCount
  · have hC' : e.succ = v := (L).extra_edge_succ e he
    apply (outer_root_inverseObservedGap_tendsto hm hφ e he i hi).congr
    intro k
    let j := (T).recoveryFlagIndex hT ((T).nodalInput e)
    let l := (T).recoveryFlagIndex hT ⟨(T).parent e,i⟩
    let δ := (T).recoveryEdgeDilation hT (P k) e
    have hδ : δ ≠ 0 := (div_pos ((T).recoveryComponentScale_pos hT (P k) e.succ)
      ((T).recoveryComponentScale_pos hT (P k) ((T).parent e))).ne'
    have H := (T).recoveryPulledCoordinate_sub_eq_ratio hT (P k) ((T).parent e) v j l
    have hS : (T).recoveryComponentScale hT (P k) v /
        (T).recoveryComponentScale hT (P k) ((T).parent e) = δ := by rw [← hC']; rfl
    rw [hS] at H
    change ((T).recoveryPulledCoordinate hT (P k) v j - (T).recoveryPulledCoordinate hT (P k) v l)⁻¹ =
      δ / ((T).recoveryPulledCoordinate hT (P k) ((T).parent e) j -
        (T).recoveryPulledCoordinate hT (P k) ((T).parent e) l)
    rw [H,div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ hδ,one_mul]
  let j := (L).edgeLeafNumber e (Nat.le_of_not_gt he)
  have hE : (L).leafEdge j = e := (L).leafEdge_number _ _
  have hY : (T).parent e = v :=
    (congrArg (T).parent hE).symm.trans ((L).sourceParent_leaf j)
  have hδ := recoveryLeafDilation_tendsto hm hφ j
  rw [hE] at hδ
  let j₀ := Fin.cast (congrArg (T).arity hY) ((T).slot e)
  let j₁ := Fin.cast (congrArg (T).arity hY) i
  have hs := recoveryObservedCoordinate_tendsto hm hφ j₀
  have hi' := recoveryObservedCoordinate_tendsto hm hφ j₁
  have hIdx : j₀ ≠ j₁ := fun E ↦ hi (Fin.ext (congrArg (fun j : Fin ((T).arity v) ↦ j.val) E.symm))
  have hne : finiteCoordinate ((T).domain v) j₀ - finiteCoordinate ((T).domain v) j₁ ≠ 0 :=
    sub_ne_zero.mpr ((coordinate_strictMono _).injective.ne hIdx)
  have H := hδ.div (hs.sub hi') hne
  rw [zero_div] at H
  apply H.congr
  intro k
  rw [localCoordinate_of_vertex_eq hm hφ hY ((T).slot e) k, localCoordinate_of_vertex_eq hm hφ hY i k]
  rfl

private theorem recoveryLocalGap_abs_le_width (v₀ : Fin ((T).edges+1))
    (i j : Fin ((T).arity v₀)) (k : ℕ) :
    |(T).recoveryLocalCoordinate hT (P k) v₀ i - (T).recoveryLocalCoordinate hT (P k) v₀ j| ≤
      inputWidth ((T).domain v₀) (arity_pos hT v₀) := by
  let a := ((T).firstFlag hT v₀).2
  let b := ((T).lastFlag hT v₀).2
  let x := (T).recoveryLocalCoordinate hT (P k) v₀
  have hFirst (i : Fin ((T).arity v₀)) : a ≤ i := Nat.zero_le _
  have hLast (i : Fin ((T).arity v₀)) : i ≤ b := by
    have h : b.val+1 = (T).arity v₀ := congrArg Fin.val (lastFlag_succ_eq (T) hT v₀)
    have hit := i.isLt
    change i.val ≤ b.val
    omega
  have hInc := ((T).recoveryLocalCoordinate_strictMono hT (P k) v₀).monotone
  have hW : x b - x a = inputWidth ((T).domain v₀) (arity_pos hT v₀) := by
    change (T).recoveryLocalCoordinate hT (P k) v₀ b - (T).recoveryLocalCoordinate hT (P k) v₀ a = _
    rw [recoveryLocalCoordinate_last,recoveryLocalCoordinate_first]
    rfl
  change |x i - x j| ≤ _
  rw [← hW]
  apply abs_le.mpr
  have hi₁ := hInc (hFirst i)
  have hi₂ := hInc (hLast i)
  have hj₁ := hInc (hFirst j)
  have hj₂ := hInc (hLast j)
  constructor <;> linarith

private theorem edgeDilation_pos (e : Fin (T).edges) (k : ℕ) :
    0 < (T).recoveryEdgeDilation hT (P k) e :=
  div_pos ((T).recoveryComponentScale_pos hT (P k) _) ((T).recoveryComponentScale_pos hT (P k) _)

/-- All actual sewing edges around the singled-out component shrink. -/
theorem recoveryDilation_tendsto (e : Fin (T).edges) :
    Tendsto (fun k ↦ (T).recoveryEdgeDilation hT (P k) e) atTop (𝓝 0) := by
  let w := (T).parent e
  let s := (T).slot e
  let i : Fin ((T).arity w) := ⟨0, (by decide : 0 < 2).trans_le ((hT).1 w)⟩
  let j : Fin ((T).arity w) := ⟨1, (by decide : 1 < 2).trans_le ((hT).1 w)⟩
  have hij : j ≠ i := fun h ↦ (Nat.succ_ne_zero 0) (congrArg Fin.val h)
  have H : ∃ z : Fin ((T).arity w), z ≠ s := by
    by_cases hi : i = s
    · exact ⟨j, fun h ↦ hij (h.trans hi.symm)⟩
    · exact ⟨i,hi⟩
  obtain ⟨z,hz⟩ := H
  let g (k : ℕ) := (T).recoveryLocalCoordinate hT (P k) w s - (T).recoveryLocalCoordinate hT (P k) w z
  have hG : ∃ C : ℝ, ∀ᶠ k in atTop, |g k| ≤ C :=
    ⟨inputWidth ((T).domain w) (arity_pos hT w),
      Eventually.of_forall (recoveryLocalGap_abs_le_width hm hφ w s z)⟩
  have H := tendsto_zero_mul_bounded (recoveryDilation_div_incidentGap_tendsto hm hφ e z hz) hG
  apply H.congr
  intro k
  have hNe : g k ≠ 0 := sub_ne_zero.mpr
    (((T).recoveryLocalCoordinate_strictMono hT (P k) w).injective.ne (fun he ↦ hz he.symm))
  exact div_mul_cancel₀ _ hNe

theorem recoveryDilation_div_successorGap_tendsto (e : Fin (T).edges) :
    Tendsto (fun k ↦ (T).recoveryEdgeDilation hT (P k) e / (T).recoveryEdgeGap hT (P k) e)
      atTop (𝓝 0) := by
  let w := (T).parent e
  let s := (T).slot e
  by_cases hs : ((T).slot e).val+1 < (T).arity ((T).parent e)
  · let j : Fin ((T).arity w) := ⟨((T).slot e).val+1,hs⟩
    have hj : j ≠ s := fun h ↦ (Nat.ne_of_gt (Nat.lt_succ_self _)) (congrArg Fin.val h)
    have H := (recoveryDilation_div_incidentGap_tendsto hm hφ e j hj).neg
    rw [neg_zero] at H
    apply H.congr
    intro k
    rw [← div_neg, neg_sub]
    simp only [recoveryEdgeGap,coordinateGap,dite_eq_left hs]
    rfl
  · simpa only [recoveryEdgeGap,coordinateGap,dite_eq_right hs,div_one] using recoveryDilation_tendsto hm hφ e

theorem recoveryEdgeGap_bounded (e : Fin (T).edges) :
    ∃ C : ℝ, ∀ᶠ k in atTop, |(T).recoveryEdgeGap hT (P k) e| ≤ C := by
  refine ⟨max 1 (inputWidth ((T).domain ((T).parent e)) (arity_pos hT ((T).parent e))),?_⟩
  apply Eventually.of_forall
  intro k
  rw [abs_of_pos ((T).recoveryEdgeGap_pos hT (P k) e)]
  exact (T).recoveryEdgeGap_le_width hT (P k) e

theorem recoveryChildFullWidth_bounded (e : Fin (T).edges) :
    ∃ C : ℝ, ∀ᶠ k in atTop, |(T).recoveryFullWidth hT (P k) e.succ| ≤ C := by
  by_cases he : e.val < (L).rootCount
  · let w := finiteCoordinate d (Fin.last m) - finiteCoordinate d 0
    have hC' : e.succ = v := (L).extra_edge_succ e he
    rw [hC']
    refine ⟨w+1,?_⟩
    have hW : ∀ᶠ k in atTop, (T).recoveryFullWidth hT (P k) v < w+1 :=
      (recoveryObservedFullWidth_tendsto hm hφ).eventually (Iio_mem_nhds (lt_add_of_pos_right w zero_lt_one))
    filter_upwards [hW] with k hk
    rw [abs_of_pos ((T).recoveryFullWidth_pos hT (P k) v)]
    exact hk.le
  let j := (L).edgeLeafNumber e (Nat.le_of_not_gt he)
  have hE : (L).leafEdge j = e := (L).leafEdge_number _ _
  have hY : e.succ = (L).leafVertex j := (congrArg Fin.succ hE).symm.trans ((L).leafEdge_succ j)
  rw [hY]
  refine ⟨|inputWidth ((T).domain ((L).leafVertex j)) (arity_pos hT ((L).leafVertex j))|,?_⟩
  exact Eventually.of_forall fun k ↦ le_of_eq (congrArg abs (recoveryLeafFullWidth_eq hm hφ j k))

end JainFirst.NativeInterface.V2.SingleComponentRecovery
