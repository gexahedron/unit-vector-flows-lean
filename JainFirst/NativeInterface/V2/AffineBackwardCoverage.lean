module

public import JainFirst.NativeInterface.V2.AffineRecoveryRealization
public import JainFirst.NativeInterface.V2.AffineRecoveryCalibration
import all JainFirst.NativeInterface.V2.AffineRecoveryRealization
import all JainFirst.NativeInterface.V2.AffineRecoveryCalibration
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineBodyCoordinates
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence

/-!
Arbitrary normalized parent sequences with a conformal tree limit lift
eventually to the actual normalized affine chart. Recovered body angles
converge to the limiting component angles. At each node the recovered
dilation, and hence the sewing parameter, tends to zero.
-/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice DomainTree

set_option backward.isDefEq.respectTransparency false

namespace TreeLimitMarkClusters

variable {O : Type} {T : DomainTree O}
variable {ds : ℕ → Domain T.sewnArity} {φ : Fin (T.edges+1) → ℕ → DiscAutomorphism}

private theorem externalIndex_eq_recovery (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) :
    C.externalIndex hT = T.recoveryExternalIndex hT :=
  C.externalIndex_eq_affine hT (T.unitSewingParameter 0) (T.unitSewingParameter_positive 0)

theorem recoveryLocalCoordinate_tendsto (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid)
    (v : Fin (T.edges+1)) (i : Fin (T.arity v)) :
    Tendsto (fun k ↦ T.recoveryLocalCoordinate hT (ds k) v i) atTop (𝓝 (finiteCoordinate (T.domain v) i)) := by
  have H := C.cluster_leftmostExternal hT (⟨v,i⟩ : T.InputFlag)
  rw [C.externalIndex_eq_recovery hT] at H
  exact C.recoveryPulledCoordinate_tendsto hT v (T.recoveryFlagIndex hT ⟨v,i⟩) i H

theorem recoveryFullWidth_tendsto (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) (v : Fin (T.edges+1)) :
    Tendsto (fun k ↦ T.recoveryFullWidth hT (ds k) v) atTop
      (𝓝 (inputWidth (T.domain v) ((by decide : 1 ≤ 2).trans (hT.1 v)))) := by
  let j := T.recoveryWidthIndex hT v
  let l := (T.lastFlag hT v).2
  let a := T.firstFiniteCoordinate hT v
  have H := C.cluster_rightmostExternal hT (T.lastFlag hT v)
  rw [C.externalIndex_eq_recovery hT] at H
  have h := C.recoveryPulledCoordinate_tendsto hT v j l H
  change Tendsto (fun k ↦ a + T.recoveryFullWidth hT (ds k) v) atTop
    (𝓝 (finiteCoordinate (T.domain v) l)) at h
  refine (h.sub_const a).congr fun k ↦ ?_
  exact add_sub_cancel_left _ _

private theorem recoveryEdgeDilation_eq_pullSpan (T : DomainTree O) (hT : T.Valid)
    (d : Domain T.sewnArity) (e : Fin T.edges) :
    T.recoveryEdgeDilation hT d e =
      (T.recoveryPulledCoordinate hT d (T.parent e) (T.recoveryFlagIndex hT (T.lastFlag hT e.succ)) -
        T.recoveryPulledCoordinate hT d (T.parent e) (T.recoveryFlagIndex hT (T.firstFlag hT e.succ))) /
          inputWidth (T.domain e.succ) (arity_pos hT e.succ) := by
  let L := T.recoveryFlagCoordinate hT d (T.firstFlag hT e.succ)
  let R := T.recoveryFlagCoordinate hT d (T.lastFlag hT e.succ)
  let b := T.recoveryFlagCoordinate hT d (T.firstFlag hT (T.parent e))
  let a := T.firstFiniteCoordinate hT (T.parent e)
  let S := T.recoveryComponentScale hT d (T.parent e)
  let W := inputWidth (T.domain e.succ) (arity_pos hT e.succ)
  have hs : S ≠ 0 := (T.recoveryComponentScale_pos hT d (T.parent e)).ne'
  have hw : W ≠ 0 := (inputWidth_pos_of_stable (T.domain e.succ) (hT.1 e.succ) _).ne'
  change ((R-L)/W)/S = ((a+(R-b)/S)-(a+(L-b)/S))/W
  field_simp [hs,hw]
  ring

theorem recoveryEdgeDilation_tendsto (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) (e : Fin T.edges) :
    Tendsto (fun k ↦ T.recoveryEdgeDilation hT (ds k) e) atTop (𝓝 0) := by
  let L := T.recoveryFlagIndex hT (T.firstFlag hT e.succ)
  let R := T.recoveryFlagIndex hT (T.lastFlag hT e.succ)
  have hL := C.cluster_leftmostExternal hT (T.firstFlag hT e.succ)
  have hR := C.cluster_leftmostExternal hT (T.lastFlag hT e.succ)
  rw [C.externalIndex_eq_recovery hT] at hL hR
  change C.cluster e.succ L.succ = _ at hL
  change C.cluster e.succ R.succ = _ at hR
  have hl : C.cluster e.succ L.succ ≠ 0 := by rw [hL]; exact Fin.succ_ne_zero _
  have hr : C.cluster e.succ R.succ ≠ 0 := by rw [hR]; exact Fin.succ_ne_zero _
  have H₁ := C.recoveryPulledCoordinate_tendsto hT (T.parent e) L (T.slot e) (C.child_parent e L.succ hl)
  have H₂ := C.recoveryPulledCoordinate_tendsto hT (T.parent e) R (T.slot e) (C.child_parent e R.succ hr)
  have H := (H₂.sub H₁).div_const (inputWidth (T.domain e.succ) (arity_pos hT e.succ))
  rw [sub_self,zero_div] at H
  exact H.congr fun k ↦ (recoveryEdgeDilation_eq_pullSpan T hT (ds k) e).symm

theorem recoveryEdgeGap_tendsto (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) (e : Fin T.edges) :
    Tendsto (fun k ↦ T.recoveryEdgeGap hT (ds k) e) atTop
      (𝓝 (inputGap (T.domain (T.parent e)) (T.slot e))) := by
  rw [inputGap_eq_coordinateGap]
  by_cases h : (T.slot e).val+1 < T.arity (T.parent e)
  · simp only [recoveryEdgeGap, coordinateGap, dite_eq_left h]
    exact (C.recoveryLocalCoordinate_tendsto hT _ ⟨(T.slot e).val+1,h⟩).sub
      (C.recoveryLocalCoordinate_tendsto hT _ (T.slot e))
  · simp only [recoveryEdgeGap, coordinateGap, dite_eq_right h]
    exact tendsto_const_nhds

theorem recoverySewingScale_tendsto (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) (e : Fin T.edges) :
    Tendsto (fun k ↦ T.recoverySewingScale hT (ds k) e) atTop (𝓝 0) := by
  have hg := C.recoveryEdgeGap_tendsto hT e
  have hw := C.recoveryFullWidth_tendsto hT e.succ
  have hs := C.recoveryEdgeDilation_tendsto hT e
  have hz : 2 * inputGap (T.domain (T.parent e)) (T.slot e) ≠ 0 :=
    (mul_pos two_pos (inputGap_pos _ _)).ne'
  have H := (hs.mul (hg.add hw)).div (hg.const_mul 2) hz
  rw [zero_mul,zero_div] at H
  exact H

theorem recoveryBodyDomains_tendsto (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) :
    Tendsto (fun k ↦ T.recoveryBodyDomains hT (ds k)) atTop (𝓝 T.domain) := by
  apply tendsto_pi_nhds.mpr
  intro v
  have hI : IsInducing (fun d : Domain (T.arity v) ↦ d.angle) := ⟨rfl⟩
  apply hI.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact tendsto_const_nhds
  · have h := (continuous_boundaryCayleyAngle.continuousAt.tendsto.comp
      (C.recoveryLocalCoordinate_tendsto hT v j)).const_add ((T.domain v).angle 0)
    rw [finiteCoordinate_reads_angle] at h
    exact h

theorem recoveryParameters_tendsto (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) :
    Tendsto (fun k ↦ T.recoveryParameters hT (ds k)) atTop (𝓝 ((fun _ ↦ 0), T.bodyCenter hT)) := by
  have hBody := (T.continuous_bodyCoordinates hT).continuousAt.tendsto.comp (C.recoveryBodyDomains_tendsto hT)
  have hSew : Tendsto (fun k ↦ (T.recoveryParameters hT (ds k)).1) atTop (𝓝 (fun _ ↦ 0)) := by
    apply tendsto_pi_nhds.mpr
    intro e
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((C.recoverySewingScale_tendsto hT e).const_mul 4)
    simp only [mul_zero,sub_zero] at h
    have H := ((Real.continuousAt_log one_ne_zero).tendsto.comp h).neg
    change Tendsto (fun k ↦ -Real.log (1 - 4 * T.recoverySewingScale hT (ds k) e)) atTop (𝓝 0)
    simpa only [Function.comp_apply,Real.log_one,neg_zero] using H
  exact hSew.prodMk_nhds hBody

end TreeLimitMarkClusters

namespace DomainTree

variable {O : Type}

/-- Backward coverage of the actual normalized chart at the original tree.
A given conformal witness determines eventual exact parent equality, and
the recovered parameter sequence tends to the chart's designated corner. -/
theorem affineNormalizedBodySewingPatch_recovers (T : DomainTree O) (hT : T.Valid)
    (ds : ℕ → Domain T.sewnArity) (hds : ∀ k, ds k ∈ NormalizedDomain T.sewnArity)
    (h : ∃ φ, TreeConformalLimit (T.affineNormalizedBodySewingPatch hT 0).parentLabels ds T φ) :
    ∃ seq : ℕ → SewingParameters T.edges T.bodyCount,
      (∀ᶠ k in atTop, SewingPositive (seq k) ∧
        (T.affineNormalizedBodySewingPatch hT 0).parentDomain (seq k) = ds k) ∧
      Tendsto seq atTop (𝓝 ((fun _ ↦ 0), T.bodyCenter hT)) := by
  obtain ⟨φ,hφ⟩ := h
  let C := hφ.markClusters
  let seq (k : ℕ) := T.recoveryParameters hT (ds k)
  refine ⟨seq, ?_, C.recoveryParameters_tendsto hT⟩
  have hScale (e : Fin T.edges) : ∀ᶠ k in atTop, T.recoverySewingScale hT (ds k) e < 1/4 :=
    (C.recoverySewingScale_tendsto hT e).eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [eventually_all.2 hScale] with k hk
  refine ⟨T.recoveryParameters_positive hT (ds k) hk, ?_⟩
  exact T.affineNormalizedBodyParent_recovery hT (ds k) (hds k) hk

end DomainTree

end JainFirst.NativeInterface.V2

