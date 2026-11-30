module

public import JainFirst.NativeInterface.V2.AffineRelativeReadback
public import JainFirst.NativeInterface.V2.AffineBodyCoordinatesSmooth
public import JainFirst.NativeInterface.V2.AffineRecoveryRealization
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.AffineBodyCoordinatesSmooth
import all JainFirst.NativeInterface.V2.AffineRecoveryIntervals
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineRecoveryRealization
import all JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.AffineMovingPaths
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineNormalizedParentSmooth
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.StableNormalizationSmooth
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence

/-!
At a shared mixed-corner limit the canceled readback is regular. The
outer span has a positive limit in its source ancestor. The target width
has a finite positive limit, forcing the canceled denominator to stay
positive. The recovered body angles and sewing logarithms then extend
smoothly through the corner.
-/

open Filter Function Set Topology
open scoped Topology ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open DomainTree MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

private def anglesFromCoordinates {n : ℕ} (θ : ℝ) (xs : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cases θ (fun j ↦ θ + boundaryCayleyAngle (xs j))

private def domainFromAnchoredCoordinates {n : ℕ} (d : Domain n) (hn : 1 ≤ n)
    (xs : Fin n → ℝ) (hxs : StrictMono xs) (hl : xs (last hn) = finiteCoordinate d (last hn)) : Domain n where
  angle := anglesFromCoordinates (d.angle 0) xs
  angle_nonneg i := by
    refine Fin.cases (d.angle_nonneg 0) (fun j ↦ ?_) i
    exact add_nonneg (d.angle_nonneg 0) (boundaryCayleyAngle_mem _).1.le
  angle_lt i := by
    refine Fin.cases (d.angle_lt 0) (fun j ↦ ?_) i
    have hJ : j ≤ last hn := by
      change j.val ≤ n-1
      have h := j.isLt
      omega
    have H := add_le_add_right (strictMono_boundaryCayleyAngle.monotone (hxs.monotone hJ)) (d.angle 0)
    change anglesFromCoordinates (d.angle 0) xs j.succ ≤ d.angle 0 + boundaryCayleyAngle (xs (last hn)) at H
    rw [hl, finiteCoordinate_reads_angle] at H
    exact H.trans_lt (d.angle_lt _)
  ordered := by
    intro i j
    refine Fin.cases ?_ (fun l ↦ ?_) i
    · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun r _ ↦ ?_) j
      exact lt_add_of_pos_right _ (boundaryCayleyAngle_mem _).1
    · refine Fin.cases (fun h ↦ ((Fin.zero_le _).not_gt h).elim) (fun r h ↦ ?_) j
      exact add_lt_add_right (strictMono_boundaryCayleyAngle (hxs (Fin.succ_lt_succ_iff.mp h))) _

namespace AffineChartPair

variable {O : Type} (C : AffineChartPair O)

private theorem relativeLocalCoordinate_last (v : Fin (C.target.edges+1)) (p : C.SourceParameter)
    (hs : C.slope v p ≠ 0) :
    C.relativeLocalCoordinate v (last (arity_pos C.target_valid v)) p =
      finiteCoordinate (C.target.domain v) (last (arity_pos C.target_valid v)) := by
  let a := C.target.firstFiniteCoordinate C.target_valid v
  let b := finiteCoordinate (C.target.domain v) (last (arity_pos C.target_valid v))
  let S := C.slope v p
  let W := C.referenceWidth v
  let x := C.relativeSpan v (C.target.recoveryFirstIndex C.target_valid v) (C.target.recoveryLastIndex C.target_valid v)
    (C.target.recoveryFirstIndex_mem_widthInterval C.target_valid v)
    (C.target.recoveryLastIndex_mem_widthInterval C.target_valid v) p
  have hX : S * W = x := div_mul_cancel₀ _ (C.referenceWidth_pos v).ne'
  change a + x/S = b
  rw [← hX, mul_comm S W, mul_div_cancel_right₀ _ hs]
  change a + (b-a) = b
  ring

private def relativeBodyDomains (p : C.SourceParameter) (v : Fin (C.target.edges+1)) : Domain (C.target.arity v) :=
  if h : C.slope v p ≠ 0 ∧ StrictMono (fun i ↦ C.relativeLocalCoordinate v i p)
  then domainFromAnchoredCoordinates (C.target.domain v) (arity_pos C.target_valid v)
    (fun i ↦ C.relativeLocalCoordinate v i p) h.2 (C.relativeLocalCoordinate_last v p h.1)
  else C.target.domain v

private theorem relativeBodyDomains_angle (p : C.SourceParameter) (v : Fin (C.target.edges+1))
    (hs : C.slope v p ≠ 0) (hm : StrictMono (fun i ↦ C.relativeLocalCoordinate v i p)) :
    (C.relativeBodyDomains p v).angle = anglesFromCoordinates ((C.target.domain v).angle 0)
      (fun i ↦ C.relativeLocalCoordinate v i p) := by
  rw [relativeBodyDomains, dite_eq_left ⟨hs,hm⟩]
  rfl

private theorem relativeGap_pos (p : C.SourceParameter) (e : Fin C.target.edges)
    (hm : StrictMono (fun i ↦ C.relativeLocalCoordinate (C.target.parent e) i p)) :
    0 < C.relativeGap e p := by
  unfold relativeGap coordinateGap
  split
  · exact sub_pos.mpr (hm (Nat.lt_succ_self _))
  · exact one_pos

/-- The open region where the canceled inverse has the correct finite
coordinate order and its sewing logarithms are defined. -/
def Regular (p : C.SourceParameter) : Prop :=
  C.SourceWidthsPositive p ∧
    (∀ v, 0 < C.slope v p) ∧
    (∀ v, StrictMono (fun i ↦ C.relativeLocalCoordinate v i p)) ∧
    ∀ e, C.relativeSewingScale e p < 1/4

theorem isOpen_regular : IsOpen {p | C.Regular p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hw : ∀ᶠ q in 𝓝 p, C.SourceWidthsPositive q :=
    (C.source.isOpen_movingAssembledWidth_positive C.source_valid
      (fun q : C.SourceParameter ↦ C.source.bodyDomains C.source_valid q.2) Prod.fst
      (affineBody_angleFamily_smooth C.source C.source_valid)
      (sewingCoordinate_smooth C.source C.source.bodyCount)).mem_nhds hp.1
  have hs : ∀ᶠ q in 𝓝 p, ∀ v, 0 < C.slope v q := by
    rw [eventually_all]
    intro v
    exact (C.contDiffAt_slope v p hp.1).continuousAt.tendsto.eventually (Ioi_mem_nhds (hp.2.1 v))
  have hm : ∀ᶠ q in 𝓝 p, ∀ v, StrictMono (fun i ↦ C.relativeLocalCoordinate v i q) := by
    rw [eventually_all]
    intro v
    change ∀ᶠ q in 𝓝 p, ∀ i j : Fin (C.target.arity v), i < j →
      C.relativeLocalCoordinate v i q < C.relativeLocalCoordinate v j q
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i < j
    · have hi := (C.contDiffAt_relativeLocalCoordinate v i p hp.1 (hp.2.1 v).ne').continuousAt.tendsto
      have hj := (C.contDiffAt_relativeLocalCoordinate v j p hp.1 (hp.2.1 v).ne').continuousAt.tendsto
      exact (hi.eventually_lt hj (hp.2.2.1 v hij)).mono (fun _ h _ ↦ h)
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  have hr : ∀ᶠ q in 𝓝 p, ∀ e, C.relativeSewingScale e q < 1/4 := by
    rw [eventually_all]
    intro e
    have h := C.contDiffAt_relativeSewingScale e p hp.1 (fun v ↦ (hp.2.1 v).ne')
      (C.relativeGap_pos p e (hp.2.2.1 _)).ne'
    exact h.continuousAt.tendsto.eventually (Iio_mem_nhds (hp.2.2.2 e))
  exact hw.and (hs.and (hm.and hr))

/-- The signed transition reads the actual target body and sewing parameters
from the relative ancestor coordinates. -/
def transition (p : C.SourceParameter) : C.TargetParameter :=
  (fun e ↦ -Real.log (1 - 4 * C.relativeSewingScale e p),
    C.target.bodyCoordinates C.target_valid (C.relativeBodyDomains p))

theorem contDiffOn_transition : ContDiffOn ℝ ∞ C.transition {p | C.Regular p} := by
  refine (contDiffOn_pi.mpr fun e ↦ ?_).prodMk ?_
  · intro p hp
    have h := C.contDiffAt_relativeSewingScale e p hp.1 (fun v ↦ (hp.2.1 v).ne')
      (C.relativeGap_pos p e (hp.2.2.1 _)).ne'
    have hR : ContDiffAt ℝ ∞ (fun q ↦ 1 - 4 * C.relativeSewingScale e q) p :=
      contDiffAt_const.sub (contDiffAt_const.mul h)
    have hp' : 0 < 1 - 4 * C.relativeSewingScale e p := by linarith [hp.2.2.2 e]
    exact (hR.log hp'.ne').neg.contDiffWithinAt
  apply C.target.contDiffOn_bodyCoordinates_of_angles C.target_valid
  intro v
  have hAng : ContDiffOn ℝ ∞ (fun p ↦ anglesFromCoordinates ((C.target.domain v).angle 0)
      (fun i ↦ C.relativeLocalCoordinate v i p)) {p | C.Regular p} := by
    apply contDiffOn_pi.mpr
    intro i
    refine Fin.cases contDiffOn_const (fun j ↦ ?_) i
    intro p hp
    have h := C.contDiffAt_relativeLocalCoordinate v j p hp.1 (hp.2.1 v).ne'
    exact (contDiffAt_const.add (contDiff_boundaryCayleyAngle.contDiffAt.comp p h)).contDiffWithinAt
  refine hAng.congr (fun p hp ↦ ?_)
  exact C.relativeBodyDomains_angle p v (hp.2.1 v).ne' (hp.2.2.1 v)

private theorem relativeBodyDomains_eq_positive (p : C.SourceParameter) (hp : SewingPositive p) :
    C.relativeBodyDomains p = C.target.recoveryBodyDomains C.target_valid (C.parentAtTargetArity p) := by
  funext v
  have hs := (C.slope_pos_of_positive v p hp).ne'
  have hm : StrictMono (fun i ↦ C.relativeLocalCoordinate v i p) := by
    intro i j h
    dsimp only
    rw [← C.relativeLocalCoordinate_eq v i p hp, ← C.relativeLocalCoordinate_eq v j p hp]
    exact (C.target.recoveryLocalCoordinate_strictMono C.target_valid (C.parentAtTargetArity p) v) h
  apply domain_eq_of_angles
  rw [C.relativeBodyDomains_angle p v hs hm]
  funext i
  refine Fin.cases rfl (fun j ↦ ?_) i
  change (C.target.domain v).angle 0 + boundaryCayleyAngle (C.relativeLocalCoordinate v j p) =
    (C.target.domain v).angle 0 +
      boundaryCayleyAngle (C.target.recoveryLocalCoordinate C.target_valid (C.parentAtTargetArity p) v j)
  rw [C.relativeLocalCoordinate_eq v j p hp]

theorem transition_eq_recovery (p : C.SourceParameter) (hp : SewingPositive p) :
    C.transition p = C.target.recoveryParameters C.target_valid (C.parentAtTargetArity p) := by
  refine Prod.ext (funext fun e ↦ ?_) ?_
  · change -Real.log (1 - 4 * C.relativeSewingScale e p) =
      -Real.log (1 - 4 * C.target.recoverySewingScale C.target_valid (C.parentAtTargetArity p) e)
    rw [C.relativeSewingScale_eq e p hp]
  · change C.target.bodyCoordinates C.target_valid (C.relativeBodyDomains p) =
      C.target.recoveryBodyCoordinates C.target_valid (C.parentAtTargetArity p)
    rw [C.relativeBodyDomains_eq_positive p hp]
    rfl

private theorem cast_parent_mem_normalized {n m : ℕ} (h : n = m)
    (d : Domain n) (hd : d ∈ NormalizedDomain n) : (show Domain m from h ▸ d) ∈ NormalizedDomain m := by
  subst m
  exact hd

theorem parentAtTargetArity_normalized (p : C.SourceParameter) :
    C.parentAtTargetArity p ∈ NormalizedDomain C.target.sewnArity :=
  cast_parent_mem_normalized C.arity_eq _ (C.source.affineNormalizedBodyParent C.source_valid p).property

set_option maxHeartbeats 1300000 in
theorem transition_positive_parent (p : C.SourceParameter) (hp : SewingPositive p) (h : C.Regular p) :
    SewingPositive (C.transition p) ∧
      (C.target.affineNormalizedBodyParent C.target_valid (C.transition p)).val = C.parentAtTargetArity p := by
  have hr (e : Fin C.target.edges) :
      C.target.recoverySewingScale C.target_valid (C.parentAtTargetArity p) e < 1/4 := by
    rw [C.relativeSewingScale_eq e p hp]
    exact h.2.2.2 e
  rw [C.transition_eq_recovery p hp]
  exact ⟨C.target.recoveryParameters_positive C.target_valid _ hr,
    C.target.affineNormalizedBodyParent_recovery C.target_valid _ (C.parentAtTargetArity_normalized p) hr⟩

theorem transition_eq_of_parent_eq (p : C.SourceParameter) (q : C.TargetParameter)
    (hp : SewingPositive p) (hq : SewingPositive q)
    (he : C.parentAtTargetArity p = (C.target.affineNormalizedBodyParent C.target_valid q).val) :
    C.transition p = q := by
  rw [C.transition_eq_recovery p hp,he]
  exact C.target.affineNormalizedBodyParent_recover_coordinates C.target_valid q hq

end AffineChartPair

end JainFirst.NativeInterface.V2

