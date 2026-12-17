module

public import JainFirst.NativeInterface.V2.AffineExternalIntervals
public import JainFirst.NativeInterface.V2.AffineNormalizedParentSmooth
public import JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineExternalIntervals
import all JainFirst.NativeInterface.V2.AffineNormalizedParentSmooth
import all JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineMovingPaths
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineBodyMarkOrder
import all JainFirst.NativeInterface.V2.TreeLimitExternalOrder
import all JainFirst.NativeInterface.V2.AffineNormalizedMarkCoordinates
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreeBranchBounds
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
Computing finite coordinates at the common ancestor removes the common
root dilation. The endpoint span stays positive even when the whole
interval collapses in the root frame.
-/

open Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

namespace DownPath

private theorem withDomains_firstSlot_val {a v : Fin (T.edges+1)} (P : T.DownPath a v)
    (d : ∀ w, Domain (T.arity w)) (i : Fin (T.arity v)) :
    ((P.withDomains d).firstSlot i).val = (P.firstSlot i).val := by
  cases P <;> rfl

private def bodyCoordinate (T : DomainTree O) (hT : T.Valid)
    {a v : Fin (T.edges+1)} (P : T.DownPath a v) (i : Fin (T.arity v))
    (p : SewingParameters T.edges T.bodyCount) : ℝ :=
  let d := T.bodyDomains hT p.2
  (P.withDomains d).coordinate (withComponentDomains_valid hT d) p.1 (finiteCoordinate (d v) i)

private theorem contDiffAt_bodyCoordinate (T : DomainTree O) (hT : T.Valid)
    {a v : Fin (T.edges+1)} (P : T.DownPath a v) (i : Fin (T.arity v))
    (p : SewingParameters T.edges T.bodyCount) (hw : ∀ w, 0 < T.movingAssembledWidth hT
      (fun q : SewingParameters T.edges T.bodyCount ↦ T.bodyDomains hT q.2) Prod.fst w p) :
    ContDiffAt ℝ ∞ (bodyCoordinate T hT P i) p := by
  induction P with
  | nil w =>
    exact contDiffAt_finiteCoordinate ((affineBody_angleFamily_smooth T hT w).contDiffAt) i
  | cons e he Q ih =>
    let j : Fin (T.arity e.succ) := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 e.succ)⟩
    have hP := contDiffAt_finiteCoordinate ((affineBody_angleFamily_smooth T hT (T.parent e)).contDiffAt (x := p))
      (T.slot e)
    have hC := contDiffAt_finiteCoordinate ((affineBody_angleFamily_smooth T hT e.succ).contDiffAt (x := p)) j
    have hs := contDiffAt_movingEdgeDilation T hT (fun q : SewingParameters T.edges T.bodyCount ↦ T.bodyDomains hT q.2) Prod.fst p
      (affineBody_angleFamily_smooth T hT) (sewingCoordinate_smooth T T.bodyCount) hw e
    exact hP.add (hs.mul ((ih i).sub hC))

end DownPath

namespace ExternalIntervalFrame

variable {l r : Fin T.sewnArity} {hT : T.Valid} (F : T.ExternalIntervalFrame hT l r)

include F in
theorem index_lt : l < r := by
  simpa only [Equiv.apply_symm_apply] using
    T.recoveryExternalIndex_lt_of_firstSlot_lt hT F.leftPath F.rightPath F.separated

private def pathTo (i : Fin T.sewnArity) (hi : i ∈ Icc l r) :
    T.DownPath F.origin ((T.recoveryExternalIndex hT).symm i).val.1 :=
  if hl : i = l then hl.symm ▸ F.leftPath
  else if hr : i = r then hr.symm ▸ F.rightPath
  else Classical.choice (F.path_nonempty i hi)

private theorem pathTo_left (hi : l ∈ Icc l r) : F.pathTo l hi = F.leftPath := by
  rw [pathTo, dite_eq_left rfl]

private theorem pathTo_right (hi : r ∈ Icc l r) : F.pathTo r hi = F.rightPath := by
  rw [pathTo, dite_eq_right F.index_lt.ne', dite_eq_left rfl]

/-- A parent mark in the interval, measured in the actual ancestor frame. -/
def coordinate (i : Fin T.sewnArity) (hi : i ∈ Icc l r)
    (p : SewingParameters T.edges T.bodyCount) : ℝ :=
  let x := (T.recoveryExternalIndex hT).symm i
  (F.pathTo i hi).bodyCoordinate T hT x.val.2 p

def span (i j : Fin T.sewnArity) (hi : i ∈ Icc l r) (hj : j ∈ Icc l r)
    (p : SewingParameters T.edges T.bodyCount) : ℝ :=
  F.coordinate j hj p - F.coordinate i hi p

def width (p : SewingParameters T.edges T.bodyCount) : ℝ :=
  F.span l r ⟨le_rfl,F.index_lt.le⟩ ⟨F.index_lt.le,le_rfl⟩ p

/-- The local outer span is positive throughout the closed parameter cone. -/
theorem width_pos (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) : 0 < F.width p := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let x := (T.recoveryExternalIndex hT).symm l
  let y := (T.recoveryExternalIndex hT).symm r
  unfold width span coordinate
  rw [F.pathTo_left, F.pathTo_right]
  have h : (F.leftPath.withDomains d).firstSlot x.val.2 < (F.rightPath.withDomains d).firstSlot y.val.2 := by
    change ((F.leftPath.withDomains d).firstSlot x.val.2).val <
      ((F.rightPath.withDomains d).firstSlot y.val.2).val
    rw [DownPath.withDomains_firstSlot_val,DownPath.withDomains_firstSlot_val]
    exact F.separated
  exact sub_pos.mpr ((F.leftPath.withDomains d).coordinate_lt_of_firstSlot_lt
    (F.rightPath.withDomains d) hU p.1 hp x.val.2 y.val.2 h)

theorem contDiffAt_coordinate (i : Fin T.sewnArity) (hi : i ∈ Icc l r)
    (p : SewingParameters T.edges T.bodyCount) (hw : ∀ w, 0 < T.movingAssembledWidth hT
      (fun q : SewingParameters T.edges T.bodyCount ↦ T.bodyDomains hT q.2) Prod.fst w p) :
    ContDiffAt ℝ ∞ (F.coordinate i hi) p :=
  DownPath.contDiffAt_bodyCoordinate T hT (F.pathTo i hi) _ p hw

theorem contDiffAt_span (i j : Fin T.sewnArity) (hi : i ∈ Icc l r) (hj : j ∈ Icc l r)
    (p : SewingParameters T.edges T.bodyCount) (hw : ∀ w, 0 < T.movingAssembledWidth hT
      (fun q : SewingParameters T.edges T.bodyCount ↦ T.bodyDomains hT q.2) Prod.fst w p) :
    ContDiffAt ℝ ∞ (F.span i j hi hj) p :=
  (F.contDiffAt_coordinate j hj p hw).sub (F.contDiffAt_coordinate i hi p hw)

theorem contDiffAt_width (p : SewingParameters T.edges T.bodyCount) (hw : ∀ w, 0 < T.movingAssembledWidth hT
      (fun q : SewingParameters T.edges T.bodyCount ↦ T.bodyDomains hT q.2) Prod.fst w p) :
    ContDiffAt ℝ ∞ F.width p := F.contDiffAt_span _ _ _ _ p hw

/-- The common factor from the local interval frame to the normalized
full parent. It is the same for every pair of marks in this interval. -/
def scale (p : SewingParameters T.edges T.bodyCount) : ℝ :=
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  U.normalizedParentScale hU p.1 * (U.affinePathCoefficients hU p.1 F.origin).1

theorem scale_pos (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) : 0 < F.scale p := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  exact mul_pos (U.normalizedParentScale_pos hU p.1 (fun e ↦ (hp e).le))
    (affinePathScale_pos U hU p.1 hp F.origin)

theorem parent_span_eq (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)
    (i j : Fin T.sewnArity) (hi : i ∈ Icc l r) (hj : j ∈ Icc l r) :
    finiteCoordinate (T.affineNormalizedBodyParent hT p).val j -
      finiteCoordinate (T.affineNormalizedBodyParent hT p).val i = F.scale p * F.span i j hi hj p := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let A := U.normalizedParentScale hU p.1
  let E := U.affinePathCoefficients hU p.1 F.origin
  let R := triangleCayleyCoordinate normalizedTriangle 1
  let c := T.firstFiniteCoordinate hT 0
  let q := T.unitSewingParameter T.bodyCount
  let hq := T.unitSewingParameter_positive T.bodyCount
  have hI := affineBodyExternalIndex_eq_recoveryExternalIndex T hT q hq
  have hC (i : Fin T.sewnArity) (hi : i ∈ Icc l r) :
      finiteCoordinate (T.affineNormalizedBodyParent hT p).val i =
        R + A * (U.absoluteCoordinate hU p.1 F.origin (F.coordinate i hi p) - c) := by
    let x := (T.recoveryExternalIndex hT).symm i
    rw [← affineNormalizedBodyFiniteCoordinate_eq T hT p hp i]
    unfold affineNormalizedBodyFiniteCoordinate externalFlagAtIndex
    rw [hI]
    change R + A * (U.absoluteCoordinate hU p.1 x.val.1 (finiteCoordinate (d x.val.1) x.val.2) - c) = _
    rw [(F.pathTo i hi).withDomains d |>.absolute_coordinate hU p.1 (finiteCoordinate (d x.val.1) x.val.2)]
    rfl
  rw [hC j hj,hC i hi]
  change R + A * (E.1 * F.coordinate j hj p + E.2-c) -
      (R + A * (E.1 * F.coordinate i hi p + E.2-c)) =
    (A*E.1) * (F.coordinate j hj p-F.coordinate i hi p)
  ring

end ExternalIntervalFrame

end JainFirst.NativeInterface.V2.DomainTree

