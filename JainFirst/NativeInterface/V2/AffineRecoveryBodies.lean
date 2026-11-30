module

public import JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
public import JainFirst.NativeInterface.V2.AffineBodyCoordinates
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineBodyCoordinates
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.NormalizedDomainChart
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence

/-!
Reconstruct each component polygon from the actual pulled real marks.
Its three frame angles agree with the given representative. The fixed
body chart therefore takes the recovered coordinates to these polygons.
-/

open Filter Function Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

private theorem componentBodyChart_recovers_frame {n : ℕ} (hn : 2 ≤ n) (d e : Domain n)
    (h : ∀ i, d.angle (frameIndex hn i) = e.angle (frameIndex hn i)) :
    componentBodyChart d hn (componentBodyCenter e hn) = e := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      have hFrame : frameTriangle hn d = frameTriangle hn e :=
        domain_eq_of_angles (funext h)
      have hNormalizer : stableNormalizer hn d = stableNormalizer hn e := congrArg triangleNormalizer hFrame
      have hOutput : d.angle 0 = e.angle 0 := h 0
      change representativeDomain d (normalizedDomainFromCoordinates (normalizedDomainCoordinates (stableNormalizedDomain hn e))) = e
      rw [normalizedCoordinates_right_inv]
      have hR : representativeDomain d (stableNormalizedDomain hn e) =
          representativeDomain e (stableNormalizedDomain hn e) := by
        apply domain_eq_of_angles
        funext i
        change anchoredAngle (stableNormalizer hn d).symm (d.angle 0) ((stableNormalizedDomain hn e).val.angle i) =
          anchoredAngle (stableNormalizer hn e).symm (e.angle 0) ((stableNormalizedDomain hn e).val.angle i)
        rw [hNormalizer,hOutput]
      rw [hR]
      exact representativeDomain_self e

namespace DomainTree

variable {O : Type}

private theorem finiteCoordinate_reads_angle {n : ℕ} (d : Domain n) (i : Fin n) :
    d.angle 0 + boundaryCayleyAngle (finiteCoordinate d i) = d.angle i.succ := by
  change d.angle 0 + boundaryCayleyAngle (boundaryCayleyCoordinate (d.angle i.succ - d.angle 0)) = _
  rw [boundaryCayleyAngle_coordinate (angle_gap_mem d i)]
  ring

private def recoveryBodyAngle (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) : Fin (T.arity v+1) → ℝ :=
  Fin.cases ((T.domain v).angle 0)
    (fun i ↦ (T.domain v).angle 0 + boundaryCayleyAngle (T.recoveryLocalCoordinate hT d v i))

private theorem recoveryBodyAngle_first (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) :
    recoveryBodyAngle T hT d v (T.firstFlag hT v).2.succ = (T.domain v).angle (T.firstFlag hT v).2.succ := by
  change (T.domain v).angle 0 + boundaryCayleyAngle (T.recoveryLocalCoordinate hT d v (T.firstFlag hT v).2) = _
  rw [recoveryLocalCoordinate_first]
  exact finiteCoordinate_reads_angle (T.domain v) (T.firstFlag hT v).2

private theorem recoveryBodyAngle_last (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) :
    recoveryBodyAngle T hT d v (T.lastFlag hT v).2.succ = (T.domain v).angle (T.lastFlag hT v).2.succ := by
  change (T.domain v).angle 0 + boundaryCayleyAngle (T.recoveryLocalCoordinate hT d v (T.lastFlag hT v).2) = _
  rw [recoveryLocalCoordinate_last]
  exact finiteCoordinate_reads_angle (T.domain v) (T.lastFlag hT v).2

private theorem lastFlag_succ_eq (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1)) :
    (T.lastFlag hT v).2.succ = Fin.last (T.arity v) := by
  apply Fin.ext
  change T.arity v - 1 + 1 = T.arity v
  have h := hT.1 v
  omega

/-- The actual local polygons read from normalized parent landmarks. -/
def recoveryBodyDomains (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) : Domain (T.arity v) where
  angle := recoveryBodyAngle T hT d v
  angle_nonneg i := by
    refine Fin.cases ((T.domain v).angle_nonneg 0) (fun j ↦ ?_) i
    exact add_nonneg ((T.domain v).angle_nonneg 0) (boundaryCayleyAngle_mem _).1.le
  angle_lt i := by
    refine Fin.cases ((T.domain v).angle_lt 0) (fun j ↦ ?_) i
    have hJ : j ≤ (T.lastFlag hT v).2 := by
      change j.val ≤ T.arity v - 1
      have h := j.isLt
      omega
    have H := add_le_add_right (strictMono_boundaryCayleyAngle.monotone
      ((T.recoveryLocalCoordinate_strictMono hT d v).monotone hJ)) ((T.domain v).angle 0)
    change recoveryBodyAngle T hT d v j.succ ≤ recoveryBodyAngle T hT d v (T.lastFlag hT v).2.succ at H
    rw [recoveryBodyAngle_last] at H
    exact H.trans_lt ((T.domain v).angle_lt _)
  ordered := by
    intro i j
    refine Fin.cases ?_ (fun l ↦ ?_) i
    · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun r _ ↦ ?_) j
      exact lt_add_of_pos_right _ (boundaryCayleyAngle_mem _).1
    · refine Fin.cases (fun h ↦ ((Fin.zero_le _).not_gt h).elim) (fun r h ↦ ?_) j
      exact add_lt_add_right (strictMono_boundaryCayleyAngle
        ((T.recoveryLocalCoordinate_strictMono hT d v) (Fin.succ_lt_succ_iff.mp h))) _

theorem recoveryBody_finiteCoordinate (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) (i : Fin (T.arity v)) :
    finiteCoordinate (T.recoveryBodyDomains hT d v) i = T.recoveryLocalCoordinate hT d v i := by
  change boundaryCayleyCoordinate ((T.domain v).angle 0 +
    boundaryCayleyAngle (T.recoveryLocalCoordinate hT d v i) - (T.domain v).angle 0) = _
  rw [add_sub_cancel_left, boundaryCayleyCoordinate_angle]

theorem recoveryBody_width (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity)
    (v : Fin (T.edges+1)) :
    inputWidth (T.recoveryBodyDomains hT d v) ((by decide : 1 ≤ 2).trans (hT.1 v)) = inputWidth (T.domain v) ((by decide : 1 ≤ 2).trans (hT.1 v)) := by
  change finiteCoordinate (T.recoveryBodyDomains hT d v) (T.lastFlag hT v).2 -
    finiteCoordinate (T.recoveryBodyDomains hT d v) (T.firstFlag hT v).2 = _
  rw [recoveryBody_finiteCoordinate, recoveryBody_finiteCoordinate, recoveryLocalCoordinate_last, recoveryLocalCoordinate_first]
  rfl

theorem recoveryBody_gap (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) (e : Fin T.edges) :
    inputGap (T.recoveryBodyDomains hT d (T.parent e)) (T.slot e) = T.recoveryEdgeGap hT d e := by
  rw [inputGap_eq_coordinateGap]
  unfold recoveryEdgeGap
  congr 1
  exact funext (T.recoveryBody_finiteCoordinate hT d (T.parent e))

/-- The coordinate block recovering the actual local polygons. -/
def recoveryBodyCoordinates (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) : Fin T.bodyCount → ℝ :=
  T.bodyCoordinates hT (T.recoveryBodyDomains hT d)

theorem bodyDomains_recoveryBodyCoordinates (T : DomainTree O) (hT : T.Valid) (d : Domain T.sewnArity) :
    T.bodyDomains hT (T.recoveryBodyCoordinates hT d) = T.recoveryBodyDomains hT d := by
  funext v
  let e := T.recoveryBodyDomains hT d v
  have hB : (fun i ↦ T.recoveryBodyCoordinates hT d (T.bodyIndex ⟨v,i⟩)) =
      componentBodyCenter e (hT.1 v) := by
    funext i
    exact congrArg
      (fun x : Σ w, Fin (T.arity w - 2) ↦ componentBodyCenter (T.recoveryBodyDomains hT d x.1) (hT.1 x.1) x.2)
      (T.bodyIndex.symm_apply_apply ⟨v,i⟩)
  rw [bodyDomains,hB]
  apply componentBodyChart_recovers_frame
  intro i
  have hFirst : frameIndex (hT.1 v) 1 = (T.firstFlag hT v).2.succ := Fin.ext rfl
  have hLast : frameIndex (hT.1 v) 2 = (T.lastFlag hT v).2.succ := (lastFlag_succ_eq T hT v).symm
  fin_cases i
  · rfl
  · change (T.domain v).angle (frameIndex (hT.1 v) 1) = e.angle (frameIndex (hT.1 v) 1)
    rw [hFirst]
    exact (recoveryBodyAngle_first T hT d v).symm
  · change (T.domain v).angle (frameIndex (hT.1 v) 2) = e.angle (frameIndex (hT.1 v) 2)
    rw [hLast]
    exact (recoveryBodyAngle_last T hT d v).symm

end DomainTree

end JainFirst.NativeInterface.V2

