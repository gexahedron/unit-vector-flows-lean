module

public import JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.AffineRecoveryRealization
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeBranchBounds
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The target chart reads each component's marks inside its full-width
interval. The calibrated anchor marks of each child also lie in the
parent interval. These inclusions use the exact external-flag ordering.
-/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

def recoveryFirstIndex (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) : Fin T.sewnArity :=
  T.recoveryFlagIndex hT (T.firstFlag hT v)

def recoveryLastIndex (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) : Fin T.sewnArity :=
  T.recoveryFlagIndex hT (T.lastFlag hT v)

/-- All the descendant measurements made in a component's frame lie
between its first and rightmost external marks. -/
def recoveryWidthInterval (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) : Set (Fin T.sewnArity) :=
  Icc (T.recoveryFirstIndex hT v) (T.recoveryWidthIndex hT v)

theorem recoveryFirstIndex_lt_last (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) :
    T.recoveryFirstIndex hT v < T.recoveryLastIndex hT v :=
  (T.recoveryFlagIndex_strictMono hT v) (firstFlag_slot_lt_lastFlag_slot T hT v)

theorem recoveryFirstIndex_lt_width (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) :
    T.recoveryFirstIndex hT v < T.recoveryWidthIndex hT v :=
  recoveryWidthIndex_gt_first T hT v

private theorem leftmostExternal_descends (T : DomainTree O) (hT : T.Valid) (x : T.InputFlag) :
    Nonempty (T.DownPath x.1 (T.leftmostExternal hT x).val.1) := by
  rw [leftmostExternal]
  split
  · rename_i h
    let e := h.choose
    obtain ⟨P⟩ := leftmostExternal_descends T hT (T.firstFlag hT e.succ)
    exact ⟨.cons e (congrArg Sigma.fst h.choose_spec) P⟩
  · exact ⟨.nil x.1⟩
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

theorem recoveryExternalIndex_mem_widthInterval (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges+1)) (x : T.ExternalInput) (P : T.DownPath v x.val.1) :
    T.recoveryExternalIndex hT x ∈ T.recoveryWidthInterval hT v := by
  let q := T.unitSewingParameter 0
  let hq := T.unitSewingParameter_positive 0
  let d := T.affineParentDomain hT q hq
  let J := T.affineParentExternalIndex hT q hq
  let L := T.leftmostExternal hT (T.firstFlag hT v)
  let R := T.rightmostExternal hT (T.lastFlag hT v)
  let c := finiteCoordinate (T.domain x.val.1) x.val.2
  let a := T.firstFiniteCoordinate hT v
  let W := T.assembledWidth hT q.1 v
  let E := T.affinePathCoefficients hT q.1 v
  have hh : P.coordinate hT q.1 c ∈ Icc a (a+W) :=
    P.coordinate_mem_subtreeInterval hT q.1 (fun e ↦ (hq e).le)
      (finiteCoordinate_mem_subtreeInterval T hT q.1 (fun e ↦ (hq e).le) _ _)
  have hMono : Monotone (T.absoluteCoordinate hT q.1 v) := by
    intro i j hij
    change E.1*i+E.2 ≤ E.1*j+E.2
    exact add_le_add_left (mul_le_mul_of_nonneg_left hij (affinePathScale_pos T hT q.1 hq v).le) _
  change J L ≤ J x ∧ J x ≤ J R
  have hx : finiteCoordinate d (J x) = T.absoluteCoordinate hT q.1 v (P.coordinate hT q.1 c) :=
    (T.affineExternalCoordinate_eq hT q hq x).symm.trans (P.absolute_coordinate hT q.1 c)
  have hl : finiteCoordinate d (J L) = T.absoluteCoordinate hT q.1 v a := by
    rw [← T.affineExternalCoordinate_eq hT q hq L]
    exact leftmostExternal_absoluteCoordinate T hT q.1 (T.firstFlag hT v)
  have hr : finiteCoordinate d (J R) = T.absoluteCoordinate hT q.1 v (a+W) := by
    rw [← T.affineExternalCoordinate_eq hT q hq R]
    change T.absoluteFlagCoordinate hT q.1 (T.rightmostExternal hT (T.lastFlag hT v)).val = _
    rw [rightmostExternal_absoluteCoordinate, lastFlagRightCoordinate]
    rfl
  constructor
  · apply (coordinate_strictMono d).le_iff_le.1
    rw [hl,hx]
    exact hMono hh.1
  · apply (coordinate_strictMono d).le_iff_le.1
    rw [hx,hr]
    exact hMono hh.2

theorem recoveryFlagIndex_mem_widthInterval (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges+1)) (i : Fin (T.arity v)) :
    T.recoveryFlagIndex hT ⟨v,i⟩ ∈ T.recoveryWidthInterval hT v := by
  obtain ⟨P⟩ := leftmostExternal_descends T hT ⟨v,i⟩
  exact T.recoveryExternalIndex_mem_widthInterval hT v _ P

theorem recoveryFirstIndex_mem_widthInterval (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) :
    T.recoveryFirstIndex hT v ∈ T.recoveryWidthInterval hT v :=
  T.recoveryFlagIndex_mem_widthInterval hT v (T.firstFlag hT v).2

theorem recoveryLastIndex_mem_widthInterval (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) :
    T.recoveryLastIndex hT v ∈ T.recoveryWidthInterval hT v :=
  T.recoveryFlagIndex_mem_widthInterval hT v (T.lastFlag hT v).2

theorem recoveryChildFirst_mem_widthInterval (T : DomainTree O) (hT : T.Valid) (e : Fin T.edges) :
    T.recoveryFirstIndex hT e.succ ∈ T.recoveryWidthInterval hT (T.parent e) := by
  obtain ⟨P⟩ := leftmostExternal_descends T hT (T.firstFlag hT e.succ)
  exact T.recoveryExternalIndex_mem_widthInterval hT (T.parent e) _ (.cons e rfl P)

theorem recoveryChildLast_mem_widthInterval (T : DomainTree O) (hT : T.Valid) (e : Fin T.edges) :
    T.recoveryLastIndex hT e.succ ∈ T.recoveryWidthInterval hT (T.parent e) := by
  obtain ⟨P⟩ := leftmostExternal_descends T hT (T.lastFlag hT e.succ)
  exact T.recoveryExternalIndex_mem_widthInterval hT (T.parent e) _ (.cons e rfl P)

theorem affineNormalizedBodyParent_recover_local (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)
    (v : Fin (T.edges+1)) (i : Fin (T.arity v)) :
    T.recoveryLocalCoordinate hT (T.affineNormalizedBodyParent hT p).val v i =
      finiteCoordinate (T.bodyDomains hT p.2 v) i := by
  let d := (T.affineNormalizedBodyParent hT p).val
  obtain ⟨_,hBody⟩ := T.affineNormalizedBodyParent_recover_scales_bodies hT p hp
  change T.recoveryBodyCoordinates hT d = p.2 at hBody
  have H := T.bodyDomains_recoveryBodyCoordinates hT d
  rw [hBody] at H
  rw [← T.recoveryBody_finiteCoordinate hT d v i, ← H]

/-- The recovered full width reads the actual moving subtree width on
the positive chart. -/
theorem affineNormalizedBodyParent_recover_width (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) (v : Fin (T.edges+1)) :
    T.recoveryFullWidth hT (T.affineNormalizedBodyParent hT p).val v =
      T.movingAssembledWidth hT (fun q : SewingParameters T.edges T.bodyCount ↦ T.bodyDomains hT q.2)
        Prod.fst v p := by
  let d := (T.affineNormalizedBodyParent hT p).val
  obtain ⟨hScale,hBody⟩ := T.affineNormalizedBodyParent_recover_scales_bodies hT p hp
  have h : ∀ e, T.recoverySewingScale hT d e < 1/4 := fun e ↦
    (hScale e).symm ▸ oneNodeScale_lt (p.1 e)
  have hpEq : T.recoveryParameters hT d = p := T.affineNormalizedBodyParent_recover_coordinates hT p hp
  have hD := T.bodyDomains_recoveryBodyCoordinates hT d
  rw [hBody] at hD
  have H := recovery_actualWidth T hT d h v
  rw [hpEq,← hD] at H
  exact H.symm

end JainFirst.NativeInterface.V2.DomainTree

