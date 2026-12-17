module

public import JainFirst.NativeInterface.V2.TreeLimitExternalOrder
public import JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.TreeLimitExternalOrder
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.Disc

/-!
Calibrate every witness by the two finite anchors and the output.
The comparison with the given component automorphism tends uniformly to
the identity on the closed disc. The real affine measurements therefore
recover all finite cluster limits.
-/

open Filter Function Metric Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace DomainTree

variable {O : Type}

private def recoveryAffine (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) : BoundaryAffine :=
  BoundaryAffine.between (T.recoveryComponentScale hT d v) (T.firstFiniteCoordinate hT v)
    (T.recoveryFlagCoordinate hT d (T.firstFlag hT v)) (T.recoveryComponentScale_pos hT d v)

private def recoveryGauge (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) : DiscAutomorphism :=
  ((outputFrame (T.domain v)).trans (recoveryAffine T hT d v).gauge).trans (outputFrame d).symm

private theorem recoveryGauge_output (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) :
    (recoveryGauge T hT d v).toFun ((T.domain v).puncture 0) = d.puncture 0 := by
  change (outputFrame d).invFun ((recoveryAffine T hT d v).gauge.toFun
    ((outputFrame (T.domain v)).toFun ((T.domain v).puncture 0))) = _
  rw [outputFrame_output, BoundaryAffine.gauge_one, ← outputFrame_output d]
  exact (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0))

private theorem recoveryGauge_pulled (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) (i : Fin T.sewnArity) :
    (recoveryGauge T hT d v).invFun (d.puncture i.succ) =
      (outputFrame (T.domain v)).invFun (realBoundaryPoint (T.recoveryPulledCoordinate hT d v i)) := by
  let L := outputFrame (T.domain v)
  let R := outputFrame d
  let B := recoveryAffine T hT d v
  let A := recoveryGauge T hT d v
  let x := T.recoveryPulledCoordinate hT d v i
  let z := L.invFun (realBoundaryPoint x)
  have hz : z ∈ closedDisc := L.mapsTo_closed_inv (realBoundaryPoint_mem_closed x)
  have hx : B.apply x = finiteCoordinate d i := by
    let s := T.recoveryComponentScale hT d v
    let a := T.firstFiniteCoordinate hT v
    let b := T.recoveryFlagCoordinate hT d (T.firstFlag hT v)
    change (BoundaryAffine.between s a b _).apply (a + (finiteCoordinate d i - b) / s) = _
    have hs : s ≠ 0 := (T.recoveryComponentScale_pos hT d v).ne'
    rw [BoundaryAffine.between_apply]
    field_simp [hs]
    ring
  have hA : A.toFun z = d.puncture i.succ := by
    change R.invFun (B.gauge.toFun (L.toFun z)) = _
    rw [L.inverse.2 (realBoundaryPoint_mem_closed x), BoundaryAffine.gauge_real, hx, outputFrame_inv_input]
  rw [← hA]
  exact A.inverse.1 hz

private def recoveryAnchorIndex (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges+1)) : Fin 3 → Fin (T.sewnArity+1) :=
  ![0, (T.recoveryFlagIndex hT (T.firstFlag hT v)).succ, (T.recoveryFlagIndex hT (T.lastFlag hT v)).succ]

private theorem recoveryGauge_anchor (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) (i : Fin 3) :
    (recoveryGauge T hT d v).toFun ((T.domain v).puncture (frameIndex (hT.1 v) i)) =
      d.puncture (recoveryAnchorIndex T hT v i) := by
  let A := recoveryGauge T hT d v
  let m := T.domain v
  have hFirst : frameIndex (hT.1 v) 1 = (T.firstFlag hT v).2.succ := Fin.ext rfl
  have hLast : frameIndex (hT.1 v) 2 = (T.lastFlag hT v).2.succ := (lastFlag_succ_eq T hT v).symm
  fin_cases i
  · exact recoveryGauge_output T hT d v
  · change A.toFun (m.puncture (frameIndex (hT.1 v) 1)) = d.puncture (recoveryAnchorIndex T hT v 1)
    rw [hFirst]
    let j := T.recoveryFlagIndex hT (T.firstFlag hT v)
    have h := recoveryGauge_pulled T hT d v j
    change A.invFun (d.puncture j.succ) =
      (outputFrame m).invFun (realBoundaryPoint (T.recoveryLocalCoordinate hT d v (T.firstFlag hT v).2)) at h
    rw [recoveryLocalCoordinate_first] at h
    change A.invFun (d.puncture j.succ) =
      (outputFrame m).invFun (realBoundaryPoint (finiteCoordinate m (T.firstFlag hT v).2)) at h
    rw [outputFrame_inv_input] at h
    rw [← h]
    exact A.inverse.2 (sphere_subset_closedBall (d.puncture_mem_discBoundary _))
  · change A.toFun (m.puncture (frameIndex (hT.1 v) 2)) = d.puncture (recoveryAnchorIndex T hT v 2)
    rw [hLast]
    let j := T.recoveryFlagIndex hT (T.lastFlag hT v)
    have h := recoveryGauge_pulled T hT d v j
    change A.invFun (d.puncture j.succ) =
      (outputFrame m).invFun (realBoundaryPoint (T.recoveryLocalCoordinate hT d v (T.lastFlag hT v).2)) at h
    rw [recoveryLocalCoordinate_last, outputFrame_inv_input] at h
    rw [← h]
    exact A.inverse.2 (sphere_subset_closedBall (d.puncture_mem_discBoundary _))

end DomainTree

open DomainTree

namespace TreeLimitMarkClusters

variable {O : Type} {T : DomainTree O}
variable {ds : ℕ → Domain T.sewnArity} {φ : Fin (T.edges+1) → ℕ → DiscAutomorphism}

private theorem recoveryAnchor_cluster (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid)
    (v : Fin (T.edges+1)) (i : Fin 3) :
    C.cluster v (recoveryAnchorIndex T hT v i) = frameIndex (hT.1 v) i := by
  have hJ : C.externalIndex hT = T.recoveryExternalIndex hT :=
    C.externalIndex_eq_affine hT (T.unitSewingParameter 0) (T.unitSewingParameter_positive 0)
  fin_cases i
  · exact C.output v
  · have h := C.cluster_leftmostExternal hT (T.firstFlag hT v)
    rw [hJ] at h
    exact h
  · have h := C.cluster_leftmostExternal hT (T.lastFlag hT v)
    rw [hJ, lastFlag_succ_eq] at h
    exact h

/-- The calibrated pullbacks converge to the same marks as the given
tree-limit witness. -/
private theorem calibratedPuncture_tendsto (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid)
    (v : Fin (T.edges+1)) (j : Fin (T.sewnArity+1)) :
    Tendsto (fun k ↦ (recoveryGauge T hT (ds k) v).invFun ((ds k).puncture j)) atTop
      (𝓝 ((T.domain v).puncture (C.cluster v j))) := by
  let A (k : ℕ) := recoveryGauge T hT (ds k) v
  let f (k : ℕ) := (A k).trans (φ v k).symm
  let m := T.domain v
  let p (i : Fin 3) := m.puncture (frameIndex (hT.1 v) i)
  let y (k : ℕ) (i : Fin 3) := (φ v k).invFun ((ds k).puncture (recoveryAnchorIndex T hT v i))
  have hp : Injective p := (V4.polygonDomain_puncture_injective m).comp (frameIndex_strictMono (hT.1 v)).injective
  have hy (i : Fin 3) : Tendsto (fun k ↦ y k i) atTop (𝓝 (p i)) := by
    have H := C.limit v (recoveryAnchorIndex T hT v i)
    rw [recoveryAnchor_cluster C hT v i] at H
    exact H
  have hMatch (k : ℕ) (i : Fin 3) : (f k).toFun (p i) = y k i :=
    congrArg (φ v k).invFun (recoveryGauge_anchor T hT (ds k) v i)
  have hJet := V4.discAutomorphism_tendsto_jets_of_three_matches (S := closedDisc) (K := closedDisc)
    f (fun _ ↦ p) y p hp (fun _ ↦ tendsto_const_nhds) hy
    (fun _ i ↦ sphere_subset_closedBall (m.puncture_mem_discBoundary (frameIndex (hT.1 v) i)))
    hMatch Subset.rfl (V4.uniqueDiffOn_closedBall_of_pos (0 : ℂ) one_pos)
    (isCompact_closedBall 0 1) Subset.rfl 0
  have hUniform : TendstoUniformlyOn (fun k ↦ (f k).toFun) id atTop closedDisc := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hJet
  let z (k : ℕ) := (A k).invFun ((ds k).puncture j)
  have hpj (k : ℕ) : (ds k).puncture j ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary j)
  have hZ (k : ℕ) : z k ∈ closedDisc := (A k).mapsTo_closed_inv (hpj k)
  have hEq (k : ℕ) : (f k).toFun (z k) = (φ v k).invFun ((ds k).puncture j) :=
    congrArg (φ v k).invFun ((A k).inverse.2 (hpj k))
  apply (C.limit v j).congr_dist
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUniform ε hε] with k hk
  have H := hk (z k) (hZ k)
  rw [hEq] at H
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
  exact H

/-- A parent mark in a finite cluster has the corresponding real limit
in the calibrated component frame. -/
theorem recoveryPulledCoordinate_tendsto (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid)
    (v : Fin (T.edges+1)) (j : Fin T.sewnArity) (i : Fin (T.arity v)) (h : C.cluster v j.succ = i.succ) :
    Tendsto (fun k ↦ T.recoveryPulledCoordinate hT (ds k) v j) atTop
      (𝓝 (finiteCoordinate (T.domain v) i)) := by
  have H := calibratedPuncture_tendsto C hT v j.succ
  rw [h] at H
  let m := T.domain v
  let R := outputFrame m
  have HH := (outputFrame_toFun_continuous m).continuousAt.tendsto.comp H
  change Tendsto (fun k ↦ R.toFun ((recoveryGauge T hT (ds k) v).invFun ((ds k).puncture j.succ)))
    atTop (𝓝 (R.toFun (m.puncture i.succ))) at HH
  rw [outputFrame_input m i] at HH
  apply tendsto_real_of_tendsto_realBoundaryPoint
  refine HH.congr (fun k ↦ ?_)
  rw [recoveryGauge_pulled T hT (ds k) v j]
  exact R.inverse.2 (realBoundaryPoint_mem_closed _)

end TreeLimitMarkClusters

end JainFirst.NativeInterface.V2

