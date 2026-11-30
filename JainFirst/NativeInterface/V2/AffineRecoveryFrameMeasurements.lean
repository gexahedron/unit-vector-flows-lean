module

public import JainFirst.NativeInterface.V2.AffineRecoveryCalibration
import all JainFirst.NativeInterface.V2.AffineRecoveryCalibration
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.Coherence

/-! Measurements in one observed affine frame control body convergence
and relative edge scales even when other component bodies drift. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

/-- Differences measured in two original frames differ by the ratio of
the respective calibrated scales. -/
theorem recoveryPulledCoordinate_sub_eq_ratio (d : Domain T.sewnArity)
    (v w : Fin (T.edges+1)) (i j : Fin T.sewnArity) :
    T.recoveryPulledCoordinate hT d v i - T.recoveryPulledCoordinate hT d v j =
      (T.recoveryComponentScale hT d w / T.recoveryComponentScale hT d v) *
        (T.recoveryPulledCoordinate hT d w i - T.recoveryPulledCoordinate hT d w j) := by
  let sv := T.recoveryComponentScale hT d v
  let sw := T.recoveryComponentScale hT d w
  have hv := (T.recoveryComponentScale_pos hT d v).ne'
  have hw := (T.recoveryComponentScale_pos hT d w).ne'
  unfold recoveryPulledCoordinate
  field_simp [hv,hw]
  ring

/-- The relative dilation is exactly the observed span of the calibrated
endpoints divided by their fixed component span. -/
private theorem recoveryComponentScale_ratio_eq_span (d : Domain T.sewnArity)
    (v w : Fin (T.edges+1)) :
    T.recoveryComponentScale hT d v / T.recoveryComponentScale hT d w =
      (T.recoveryPulledCoordinate hT d w (T.recoveryFlagIndex hT (T.lastFlag hT v)) -
        T.recoveryPulledCoordinate hT d w (T.recoveryFlagIndex hT (T.firstFlag hT v))) /
        inputWidth (T.domain v) (arity_pos hT v) := by
  let a := T.recoveryFlagCoordinate hT d (T.firstFlag hT v)
  let b := T.recoveryFlagCoordinate hT d (T.lastFlag hT v)
  let a₀ := T.firstFiniteCoordinate hT w
  let b₀ := T.recoveryFlagCoordinate hT d (T.firstFlag hT w)
  let s := T.recoveryComponentScale hT d w
  let W := inputWidth (T.domain v) (arity_pos hT v)
  have hs : s ≠ 0 := (T.recoveryComponentScale_pos hT d w).ne'
  have hw : W ≠ 0 := (inputWidth_pos_of_stable (T.domain v) (hT.1 v) _).ne'
  change (b-a)/W/s = ((a₀+(b-b₀)/s)-(a₀+(a-b₀)/s))/W
  field_simp [hs,hw]
  ring

theorem recoveryFullWidth_eq_pulledSpan (d : Domain T.sewnArity) (v : Fin (T.edges+1)) :
    T.recoveryFullWidth hT d v =
      T.recoveryPulledCoordinate hT d v (T.recoveryWidthIndex hT v) - T.firstFiniteCoordinate hT v := by
  unfold recoveryFullWidth recoveryPulledCoordinate
  ring

/-- Only the observed body's local coordinates need to converge for its
recovered representative to converge. -/
theorem recoveryBodyDomain_tendsto_of_localCoordinates (v : Fin (T.edges+1))
    (ds : ℕ → Domain T.sewnArity)
    (h : ∀ i, Tendsto (fun k ↦ T.recoveryLocalCoordinate hT (ds k) v i) atTop
      (𝓝 (finiteCoordinate (T.domain v) i))) :
    Tendsto (fun k ↦ T.recoveryBodyDomains hT (ds k) v) atTop (𝓝 (T.domain v)) := by
  have hI : IsInducing (fun d : Domain (T.arity v) ↦ d.angle) := ⟨rfl⟩
  apply hI.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact tendsto_const_nhds
  · have H := (continuous_boundaryCayleyAngle.continuousAt.tendsto.comp
      (h j)).const_add ((T.domain v).angle 0)
    rw [finiteCoordinate_reads_angle] at H
    exact H

private theorem inputGap_le_max_one_width {n : ℕ} (d : Domain n) (hn : 1 ≤ n) (i : Fin n) :
    inputGap d i ≤ max 1 (inputWidth d hn) := by
  rw [inputGap_eq_coordinateGap]
  unfold coordinateGap
  split
  · rename_i h
    let j : Fin n := ⟨i.val+1,h⟩
    have hj : j ≤ last hn := by
      change j.val ≤ n-1
      have := j.isLt
      omega
    have hi₀ : (⟨0, by omega⟩ : Fin n) ≤ i := Nat.zero_le _
    have hW : finiteCoordinate d (last hn) - finiteCoordinate d (⟨0, by omega⟩ : Fin n) =
        inputWidth d hn := rfl
    exact (sub_le_sub ((coordinate_strictMono d).monotone hj)
      ((coordinate_strictMono d).monotone hi₀)).trans (hW ▸ le_max_right _ _)
  · exact le_max_left _ _

/-- Recovered successor gaps stay bounded by the fixed original component
width or the unit terminal gap. -/
theorem recoveryEdgeGap_le_width (d : Domain T.sewnArity) (e : Fin T.edges) :
    T.recoveryEdgeGap hT d e ≤ max 1 (inputWidth (T.domain (T.parent e)) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 (T.parent e)))) := by
  rw [← recoveryBody_gap T hT d e, ← recoveryBody_width T hT d (T.parent e)]
  exact inputGap_le_max_one_width _ _ _

end JainFirst.NativeInterface.V2.DomainTree
