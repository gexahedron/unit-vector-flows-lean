module

public import JainFirst.NativeInterface.V2.AffineRecoveryBodies
public import JainFirst.NativeInterface.V2.AffineBodyCoordinatesSmooth
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineBodyCoordinatesSmooth
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.StableNormalizationSmooth
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The shared normalized-parent readback formulas are smooth in all finite
coordinates where their positive sewing logarithms are defined.
-/

open Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffOn_finiteCoordinate_of_angles {n : ℕ} {D : E → Domain n} {S : Set E}
    (hD : ContDiffOn ℝ ∞ (fun x ↦ (D x).angle) S) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ finiteCoordinate (D x) i) S := by
  have h := ((contDiff_apply ℝ (fun _ : Fin (n+1) ↦ ℝ) i.succ).comp_contDiffOn hD).sub
    ((contDiff_apply ℝ (fun _ : Fin (n+1) ↦ ℝ) 0).comp_contDiffOn hD)
  intro x hx
  exact (contDiffAt_boundaryCayleyCoordinate (angle_gap_mem (D x) i)).comp_contDiffWithinAt x (h x hx)

private theorem contDiffOn_recoveryComponentScale (T : DomainTree O) (hT : T.Valid)
    {D : E → Domain T.sewnArity} {S : Set E} (hD : ContDiffOn ℝ ∞ (fun x ↦ (D x).angle) S)
    (v : Fin (T.edges + 1)) :
    ContDiffOn ℝ ∞ (fun x ↦ T.recoveryComponentScale hT (D x) v) S := by
  unfold recoveryComponentScale recoveryFlagCoordinate
  exact ((contDiffOn_finiteCoordinate_of_angles hD _).sub (contDiffOn_finiteCoordinate_of_angles hD _)).div_const _

private theorem contDiffOn_recoveryLocalCoordinate (T : DomainTree O) (hT : T.Valid)
    {D : E → Domain T.sewnArity} {S : Set E} (hD : ContDiffOn ℝ ∞ (fun x ↦ (D x).angle) S)
    (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) :
    ContDiffOn ℝ ∞ (fun x ↦ T.recoveryLocalCoordinate hT (D x) v i) S := by
  unfold recoveryLocalCoordinate recoveryPulledCoordinate recoveryFlagCoordinate
  refine contDiffOn_const.add (((contDiffOn_finiteCoordinate_of_angles hD _).sub
    (contDiffOn_finiteCoordinate_of_angles hD _)).div (contDiffOn_recoveryComponentScale T hT hD v) ?_)
  exact fun x _ ↦ (T.recoveryComponentScale_pos hT (D x) v).ne'

/-- The recovered sewing scales vary smoothly with the supplied marked angles. -/
theorem contDiffOn_recoverySewingScale_of_angles (T : DomainTree O) (hT : T.Valid)
    {D : E → Domain T.sewnArity} {S : Set E} (hD : ContDiffOn ℝ ∞ (fun x ↦ (D x).angle) S)
    (e : Fin T.edges) :
    ContDiffOn ℝ ∞ (fun x ↦ T.recoverySewingScale hT (D x) e) S := by
  have hWidth : ContDiffOn ℝ ∞ (fun x ↦ T.recoveryFullWidth hT (D x) e.succ) S := by
    unfold recoveryFullWidth recoveryFlagCoordinate
    exact ((contDiffOn_finiteCoordinate_of_angles hD _).sub (contDiffOn_finiteCoordinate_of_angles hD _)).div
      (contDiffOn_recoveryComponentScale T hT hD e.succ)
      (fun x _ ↦ (T.recoveryComponentScale_pos hT (D x) e.succ).ne')
  have hDilation : ContDiffOn ℝ ∞ (fun x ↦ T.recoveryEdgeDilation hT (D x) e) S := by
    unfold recoveryEdgeDilation
    exact (contDiffOn_recoveryComponentScale T hT hD e.succ).div
      (contDiffOn_recoveryComponentScale T hT hD (T.parent e))
      (fun x _ ↦ (T.recoveryComponentScale_pos hT (D x) (T.parent e)).ne')
  have hGap : ContDiffOn ℝ ∞ (fun x ↦ T.recoveryEdgeGap hT (D x) e) S := by
    unfold recoveryEdgeGap coordinateGap
    by_cases h : (T.slot e).val + 1 < T.arity (T.parent e)
    · simp only [dite_eq_left h]
      exact (contDiffOn_recoveryLocalCoordinate T hT hD (T.parent e) ⟨_, h⟩).sub
        (contDiffOn_recoveryLocalCoordinate T hT hD (T.parent e) (T.slot e))
    · simp only [dite_eq_right h]
      exact contDiffOn_const
  unfold recoverySewingScale
  exact (hDilation.mul (hGap.add hWidth)).div (contDiffOn_const.mul hGap)
    (fun x _ ↦ (mul_pos (by norm_num) (T.recoveryEdgeGap_pos hT (D x) e)).ne')

/-- The recovered body coordinate block is smooth with the supplied marked angles. -/
theorem contDiffOn_recoveryBodyCoordinates_of_angles (T : DomainTree O) (hT : T.Valid)
    {D : E → Domain T.sewnArity} {S : Set E} (hD : ContDiffOn ℝ ∞ (fun x ↦ (D x).angle) S) :
    ContDiffOn ℝ ∞ (fun x ↦ T.recoveryBodyCoordinates hT (D x)) S := by
  apply contDiffOn_bodyCoordinates_of_angles T hT
  intro v
  apply contDiffOn_pi.mpr
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact contDiffOn_const
  · exact contDiffOn_const.add
      (contDiff_boundaryCayleyAngle.comp_contDiffOn (contDiffOn_recoveryLocalCoordinate T hT hD v i))

/-- Both parameter blocks are smooth on the marked domains for which the
readback sewing scales lie in the affine sewing range. -/
theorem contDiffOn_recoveryCoordinates_of_angles (T : DomainTree O) (hT : T.Valid)
    {D : E → Domain T.sewnArity} {S : Set E} (hD : ContDiffOn ℝ ∞ (fun x ↦ (D x).angle) S)
    (hr : ∀ x ∈ S, ∀ e, T.recoverySewingScale hT (D x) e < 1 / 4) :
    ContDiffOn ℝ ∞
      (fun x ↦ ((fun e ↦ -Real.log (1 - 4 * T.recoverySewingScale hT (D x) e)),
        T.recoveryBodyCoordinates hT (D x))) S := by
  refine (contDiffOn_pi.mpr fun e ↦ ?_).prodMk (contDiffOn_recoveryBodyCoordinates_of_angles T hT hD)
  have h : ContDiffOn ℝ ∞ (fun x ↦ 1 - 4 * T.recoverySewingScale hT (D x) e) S :=
    contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_recoverySewingScale_of_angles T hT hD e))
  exact (h.log fun x hx ↦ (show 0 < 1 - 4 * T.recoverySewingScale hT (D x) e by linarith [hr x hx e]).ne').neg

/-- The inverse formulas extend smoothly to a neighborhood of every
parameter in the strictly admissible scale range. -/
theorem contDiffAt_recoveryCoordinates_of_angles (T : DomainTree O) (hT : T.Valid)
    {D : E → Domain T.sewnArity} {x : E} (hD : ContDiff ℝ ∞ (fun y ↦ (D y).angle))
    (hr : ∀ e, T.recoverySewingScale hT (D x) e < 1 / 4) :
    ContDiffAt ℝ ∞
      (fun y ↦ ((fun e ↦ -Real.log (1 - 4 * T.recoverySewingScale hT (D y) e)),
        T.recoveryBodyCoordinates hT (D y))) x := by
  let S := {y : E | ∀ e, T.recoverySewingScale hT (D y) e < 1 / 4}
  have hS : IsOpen S := by
    have hEq : S = ⋂ e : Fin T.edges, {y | T.recoverySewingScale hT (D y) e < 1 / 4} := by
      ext y
      simp only [S, mem_iInter, mem_ofPred_eq]
    rw [hEq]
    exact isOpen_iInter_of_finite fun e ↦ isOpen_lt
      (contDiffOn_univ.mp (contDiffOn_recoverySewingScale_of_angles T hT hD.contDiffOn e)).continuous continuous_const
  exact (contDiffOn_recoveryCoordinates_of_angles T hT hD.contDiffOn (fun _ hy ↦ hy) x hr).contDiffAt
    (hS.mem_nhds hr)

end JainFirst.NativeInterface.V2.DomainTree
