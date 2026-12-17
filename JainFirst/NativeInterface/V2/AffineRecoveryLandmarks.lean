module

public import JainFirst.NativeInterface.V2.AffineNormalizedSewingRecovery
public import JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineNormalizedSewingRecovery
import all JainFirst.NativeInterface.V2.AffineNormalizedMarkCoordinates
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
Explicit real measurements on an arbitrary parent. The ordered original
external flags select its marks. Two anchors fix the local affine frame at
each vertex, while the rightmost external mark measures the full width.
-/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- The canonical external flag positions in the affine parent. -/
def recoveryExternalIndex (T : DomainTree O) (hT : T.Valid) : T.ExternalInput ≃ Fin T.sewnArity :=
  T.affineParentExternalIndex hT (T.unitSewingParameter 0) (T.unitSewingParameter_positive 0)

def recoveryFlagIndex (T : DomainTree O) (hT : T.Valid) (x : T.InputFlag) : Fin T.sewnArity :=
  T.recoveryExternalIndex hT (T.leftmostExternal hT x)

def recoveryWidthIndex (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) : Fin T.sewnArity :=
  T.recoveryExternalIndex hT (T.rightmostExternal hT (T.lastFlag hT v))

def recoveryExternalCoordinate (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) (x : T.ExternalInput) : ℝ :=
  finiteCoordinate d (T.recoveryExternalIndex hT x)

def recoveryFlagCoordinate (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) (x : T.InputFlag) : ℝ :=
  finiteCoordinate d (T.recoveryFlagIndex hT x)

def recoveryComponentScale (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) (v : Fin (T.edges+1)) : ℝ :=
  (T.recoveryFlagCoordinate hT d (T.lastFlag hT v) -
    T.recoveryFlagCoordinate hT d (T.firstFlag hT v)) / inputWidth (T.domain v) (arity_pos hT v)

def recoveryPulledCoordinate (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) (j : Fin T.sewnArity) : ℝ :=
  T.firstFiniteCoordinate hT v +
    (finiteCoordinate d j - T.recoveryFlagCoordinate hT d (T.firstFlag hT v)) / T.recoveryComponentScale hT d v

def recoveryLocalCoordinate (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) (i : Fin (T.arity v)) : ℝ :=
  T.recoveryPulledCoordinate hT d v (T.recoveryFlagIndex hT ⟨v,i⟩)

def recoveryFullWidth (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) (v : Fin (T.edges+1)) : ℝ :=
  (finiteCoordinate d (T.recoveryWidthIndex hT v) -
    T.recoveryFlagCoordinate hT d (T.firstFlag hT v)) / T.recoveryComponentScale hT d v

def recoveryEdgeDilation (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) (e : Fin T.edges) : ℝ :=
  T.recoveryComponentScale hT d e.succ / T.recoveryComponentScale hT d (T.parent e)

def recoveryEdgeGap (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) (e : Fin T.edges) : ℝ :=
  coordinateGap (T.recoveryLocalCoordinate hT d (T.parent e)) (T.slot e)

def recoverySewingScale (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) (e : Fin T.edges) : ℝ :=
  let g := T.recoveryEdgeGap hT d e
  T.recoveryEdgeDilation hT d e * (g + T.recoveryFullWidth hT d e.succ) / (2*g)

theorem recoveryFlagIndex_strictMono (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) :
    StrictMono (fun i : Fin (T.arity v) ↦ T.recoveryFlagIndex hT ⟨v,i⟩) := by
  let p := T.unitSewingParameter 0
  let hp := T.unitSewingParameter_positive 0
  let d := (stableNormalizedDomain (T.sewnArity_stable hT) (T.affineParentDomain hT p hp)).val
  let E := T.affinePathCoefficients hT p.1 v
  have hE : 0 < E.1 := affinePathScale_pos T hT p.1 hp v
  have hS := T.normalizedParentScale_pos hT p.1 (fun e ↦ (hp e).le)
  intro i j hij
  apply (coordinate_strictMono d).lt_iff_lt.1
  change T.normalizedParentFlagCoordinate hT p hp ⟨v,i⟩ < T.normalizedParentFlagCoordinate hT p hp ⟨v,j⟩
  rw [normalizedParentFlagCoordinate_eq, normalizedParentFlagCoordinate_eq]
  have hX : T.absoluteFlagCoordinate hT p.1 ⟨v,i⟩ < T.absoluteFlagCoordinate hT p.1 ⟨v,j⟩ := by
    change E.1 * finiteCoordinate (T.domain v) i + E.2 < E.1 * finiteCoordinate (T.domain v) j + E.2
    exact add_lt_add_left (mul_lt_mul_of_pos_left ((coordinate_strictMono _) hij) hE) _
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hX _) hS) _

private theorem firstFlag_slot_lt_lastFlag_slot (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) :
    (T.firstFlag hT v).2 < (T.lastFlag hT v).2 := by
  change 0 < T.arity v - 1
  have h := hT.1 v
  omega

theorem recoveryComponentScale_pos (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) : 0 < T.recoveryComponentScale hT d v := by
  apply div_pos _ (inputWidth_pos_of_stable (T.domain v) (hT.1 v) _)
  exact sub_pos.mpr ((coordinate_strictMono d) ((T.recoveryFlagIndex_strictMono hT v)
    (firstFlag_slot_lt_lastFlag_slot T hT v)))

theorem recoveryLocalCoordinate_strictMono (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) : StrictMono (T.recoveryLocalCoordinate hT d v) := by
  intro i j hij
  unfold recoveryLocalCoordinate recoveryPulledCoordinate
  apply add_lt_add_right
  apply div_lt_div_of_pos_right _ (T.recoveryComponentScale_pos hT d v)
  exact sub_lt_sub_right ((coordinate_strictMono d) ((T.recoveryFlagIndex_strictMono hT v) hij)) _

private theorem recoveryLocalCoordinate_first (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) :
    T.recoveryLocalCoordinate hT d v (T.firstFlag hT v).2 = T.firstFiniteCoordinate hT v := by
  let y := T.recoveryFlagCoordinate hT d (T.firstFlag hT v)
  change T.firstFiniteCoordinate hT v + (y-y) / T.recoveryComponentScale hT d v = _
  simp only [sub_self, zero_div, add_zero]

private theorem recoveryLocalCoordinate_last (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) :
    T.recoveryLocalCoordinate hT d v (T.lastFlag hT v).2 = finiteCoordinate (T.domain v) (T.lastFlag hT v).2 := by
  let w := inputWidth (T.domain v) (arity_pos hT v)
  let x := T.recoveryFlagCoordinate hT d (T.lastFlag hT v) - T.recoveryFlagCoordinate hT d (T.firstFlag hT v)
  have hw : 0 < w := inputWidth_pos_of_stable _ (hT.1 v) _
  have hx : 0 < x := sub_pos.mpr ((coordinate_strictMono d) ((T.recoveryFlagIndex_strictMono hT v)
    (firstFlag_slot_lt_lastFlag_slot T hT v)))
  have hf : T.firstFiniteCoordinate hT v + w = finiteCoordinate (T.domain v) (T.lastFlag hT v).2 := by
    change T.firstFiniteCoordinate hT v + (finiteCoordinate (T.domain v) (T.lastFlag hT v).2 -
      T.firstFiniteCoordinate hT v) = _
    ring
  change T.firstFiniteCoordinate hT v + x / (x / w) = _
  rw [← hf]
  field_simp [hw.ne', hx.ne']

private theorem recoveryWidthIndex_gt_first (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) :
    T.recoveryFlagIndex hT (T.firstFlag hT v) < T.recoveryWidthIndex hT v := by
  let p := T.unitSewingParameter 0
  let hp := T.unitSewingParameter_positive 0
  let d := (stableNormalizedDomain (T.sewnArity_stable hT) (T.affineParentDomain hT p hp)).val
  have hw : 0 < T.normalizedParentFullWidth hT p hp v := by
    rw [normalizedParentFullWidth_eq]
    exact assembledWidth_pos T hT p.1 (fun e ↦ (hp e).le) v
  have hS : 0 < T.normalizedParentComponentScale hT p hp v := by
    rw [normalizedParentComponentScale_eq]
    exact mul_pos (T.normalizedParentScale_pos hT p.1 (fun e ↦ (hp e).le)) (affinePathScale_pos T hT p.1 hp v)
  apply (coordinate_strictMono d).lt_iff_lt.1
  apply sub_pos.mp
  apply (div_pos_iff_of_pos_right hS).1
  exact hw

theorem recoveryFullWidth_pos (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) : 0 < T.recoveryFullWidth hT d v :=
  div_pos (sub_pos.mpr ((coordinate_strictMono d) (recoveryWidthIndex_gt_first T hT v)))
    (T.recoveryComponentScale_pos hT d v)

theorem recoveryEdgeGap_pos (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) (e : Fin T.edges) :
    0 < T.recoveryEdgeGap hT d e := by
  unfold recoveryEdgeGap coordinateGap
  split
  · exact sub_pos.mpr ((T.recoveryLocalCoordinate_strictMono hT d _) (Nat.lt_succ_self _))
  · exact one_pos

theorem recoverySewingScale_pos (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) (e : Fin T.edges) :
    0 < T.recoverySewingScale hT d e := by
  have hg := T.recoveryEdgeGap_pos hT d e
  have hs : 0 < T.recoveryEdgeDilation hT d e :=
    div_pos (T.recoveryComponentScale_pos hT d _) (T.recoveryComponentScale_pos hT d _)
  exact div_pos (mul_pos hs (add_pos hg (T.recoveryFullWidth_pos hT d e.succ))) (mul_pos two_pos hg)

private theorem leftmostExternal_nodalInput (T : DomainTree O) (hT : T.Valid) (e : Fin T.edges) :
    T.leftmostExternal hT (T.nodalInput e) = T.leftmostExternal hT (T.firstFlag hT e.succ) := by
  have h : ∃ f, T.nodalInput f = T.nodalInput e := ⟨e,rfl⟩
  rw [leftmostExternal, dite_eq_left h, nodalInput_injective hT h.choose_spec]

private theorem rightmostExternal_nodalInput (T : DomainTree O) (hT : T.Valid) (e : Fin T.edges) :
    T.rightmostExternal hT (T.nodalInput e) = T.rightmostExternal hT (T.lastFlag hT e.succ) := by
  have h : ∃ f, T.nodalInput f = T.nodalInput e := ⟨e,rfl⟩
  rw [rightmostExternal, dite_eq_left h, nodalInput_injective hT h.choose_spec]

end JainFirst.NativeInterface.V2.DomainTree

