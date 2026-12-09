module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopUnaryFibre
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamUnary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacent
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamUnary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumEndpoints
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase

/-! The far sectors of the same full selected source profile have the
literal equations and marked discs of the physical inserted seams. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision FirstUnaryMorseBoundary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "R" => sharedCommonCutoffRadius
local notation "A" => sharedUnarySourceParameter R

def SharedTopFar (upper : Bool) (s : ℝ) : Prop :=
  if upper then R + 1 ≤ s else s ≤ -R - 1

theorem sharedTopFar_coefficient (upper : Bool) (s : ℝ) (h : SharedTopFar upper s) :
    A s = sharedBinaryCoefficient (sharedTopExteriorFlag upper) := by
  cases upper
  · exact sharedUnarySourceParameter_left _ s sharedCommonCutoffRadius_pos.le h
  · exact sharedUnarySourceParameter_right _ s sharedCommonCutoffRadius_pos.le h

private theorem far_nonzero (upper : Bool) (s : ℝ) (h : SharedTopFar upper s) : s ≠ 0 := by
  have hR := sharedCommonCutoffRadius_pos
  cases upper
  · change s ≤ -R - 1 at h
    exact ne_of_lt (by linarith only [h, hR])
  · change R + 1 ≤ s at h
    exact ne_of_gt (by linarith only [h, hR])

private theorem sourcePhase_antipodal_not {s : ℝ} (hs : s ≠ 0) : sourcePhase s ≠ (-1 : Circle) := by
  intro h
  have hi := congrArg (fun w : Circle ↦ (w : ℂ).im) h
  change 2 * s / (s ^ 2 + 1) = 0 at hi
  exact hs (by linarith only [(div_eq_zero_iff.mp hi).resolve_right (phaseDen_pos s).ne'])

def sharedTopFarPhase (upper : Bool) (s : ℝ) (h : SharedTopFar upper s) : MinimumPhase :=
  ⟨sourcePhase s, sourcePhase_ne_one s, sourcePhase_antipodal_not (far_nonzero upper s h)⟩

theorem sharedTopFarPhase_sector (upper : Bool) (s : ℝ) (h : SharedTopFar upper s) :
    phaseSector (sharedTopFarPhase upper s h) = upper := by
  have hR := sharedCommonCutoffRadius_pos
  cases upper
  · change s ≤ -R - 1 at h
    by_contra hc
    have he : phaseSector (sharedTopFarPhase false s h) = true := Bool.eq_true_of_not_eq_false hc
    have hp := (phaseSector_eq_true_iff _).1 he
    change 0 < 2 * s / (s ^ 2 + 1) at hp
    exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (by linarith only [h, hR]) (phaseDen_pos s).le) hp
  · change R + 1 ≤ s at h
    apply (phaseSector_eq_true_iff _).2
    change 0 < 2 * s / (s ^ 2 + 1)
    exact div_pos (by linarith only [h, hR]) (phaseDen_pos s)

/-- This far point of the common selected unary profile is the literal
two-marked quotient and the two whole physical rays in the seam model. -/
def sharedCommonTopSeam {i : Fin 3} (upper : Bool) (u : SharedUnaryConfiguration A 3 3 i)
    (h : SharedTopFar upper u.phase) : SharedTopSeamUnary i upper where
  phase := sharedTopFarPhase upper u.phase h
  side := sharedTopFarPhase_sector upper u.phase h
  disc := u.disc
  markedDomain := u.markedDomain
  input := sharedTopFar_coefficient upper u.phase h ▸ u.input
  output := u.output

theorem sharedCommonTopSeam_disc {i : Fin 3} (upper : Bool) (u : SharedUnaryConfiguration A 3 3 i)
    (h : SharedTopFar upper u.phase) :
    (sharedCommonTopSeam upper u h).disc = u.disc := by
  rw [sharedCommonTopSeam]

theorem sharedCommonTopSeam_ray {i : Fin 3} (upper : Bool) (u : SharedUnaryConfiguration A 3 3 i)
    (h : SharedTopFar upper u.phase) :
    (sharedCommonTopSeam upper u h).input.curve = u.input.curve :=
  cast_ray_curve _ u.input

/-- Native Gromov convergence on the exact common chosen top
configurations. Each actual representative is in the literal input
quotient of that term of the sequence. -/
theorem sharedCommonTopSeam_converges (i : Fin 3) (upper : Bool)
    (u : ℕ → SharedUnaryConfiguration A 3 3 i)
    (hf : ∀ n, SharedTopFar upper (u n).phase)
    (h : Tendsto (fun n ↦ sourcePhase (u n).phase) atTop (𝓝 (1 : Circle))) :
    ∃ d : ℕ → MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i),
      (∀ n, Quotient.mk _ (d n) = (u n).disc) ∧
      TwoMarkedDiscGromovConverges (fun n ↦ (d n).map.val) (fun n j ↦ (d n).mark j)
        (sharedSeamDisc (SharedSeamHead upper) i upper) := by
  let v (n : ℕ) := sharedCommonTopSeam upper (u n) (hf n)
  let w (n : ℕ) := (sharedTopSeamUnaryEquiv i upper (v n)).val
  have hw (n : ℕ) : phaseSector (w n) = upper := (v n).side
  have hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle)) := h
  refine ⟨fun n ↦ sharedSeamMarkedDisc (SharedSeamHead upper) i (w n), ?_,
    sharedSeamGromovConverges _ i w upper (Eventually.of_forall hw) hlim⟩
  intro n
  let e := sharedTopSeamUnaryEquiv i upper
  exact (sharedTopSeamModel_nativeDisc i upper (e (v n))).trans
    ((congrArg SharedTopSeamUnary.disc (e.symm_apply_apply (v n))).trans
      (sharedCommonTopSeam_disc upper (u n) (hf n)))

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
