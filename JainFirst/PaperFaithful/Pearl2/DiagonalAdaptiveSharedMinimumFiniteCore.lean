module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumNativeRays
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumNativeLimit
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumNativeRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumUnaryPhase
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryZeroRay
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags

/-! The common selector preserves both whole physical exterior rays
and the marked quotient on the exact finite-break neighborhood. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMorseBoundary FirstUnaryMarkCollision MiddleUnary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2950000

local notation "A" => sharedUnarySourceParameter sharedCommonCutoffRadius
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow

/-- Near its finite Morse break the actual decorated configuration agrees
with the original chosen minimum configuration at every physical time. -/
theorem sharedCommonMinimum_finiteCore (i : Fin 3) (u : SharedUnaryConfiguration A 0 0 i)
    (w : MinimumPhase) (hw : w.val = sourcePhase (-u.phase))
    (hcore : |u.phase| ≤ sharedCommonCutoffRadius) :
    Quotient.mk _ (fromPhase i w).disc = sharedUnarySwapOrbit u.disc ∧
      (fromPhase i w).input.curve = u.input.curve ∧ (fromPhase i w).output.curve = u.output.curve := by
  have hq : DiscModuli.eval 0 u.disc = Incidence.axialBoundary i w.val := by
    rw [minimumInput_eval, at_minimum, hw]
  have hzero := sharedUnarySourceParameter_core sharedCommonCutoffRadius u.phase hcore
  refine ⟨sharedMinimumRepresentative u w hw, ?_, ?_⟩
  · rw [fromPhase_input_actual]
    funext t
    have h := u.input.eqOn_flow t.property
    rw [extendCurve_apply _ _ t.property] at h
    symm
    calc
      _ = sharedBinaryInputFamily (A u.phase) t.val ((sharedBinaryMove (A u.phase)).symm
        (DiscModuli.eval 0 u.disc)) := h
      _ = Φ t.val (Incidence.axialBoundary i w.val) := by
        rw [hzero, sharedBinaryInputFamily_zero_parameter, sharedBinaryMove_inverse, neg_zero,
          sharedBinaryMove_zero]
        exact congrArg (Φ t.val) hq
      _ = _ := rfl
  · rw [fromPhase_output_actual]
    funext t
    have h := HalfTrajectory.eqOn_flow trineAdaptiveField_adapted isPreconnected_Iic u.output t.property
    rw [extendCurve_apply _ _ t.property] at h
    symm
    calc
      _ = Φ t.val (DiscModuli.eval 1 u.disc) := h
      _ = Φ t.val p₀ := congrArg (Φ t.val) (minimumOutput_eval u)
      _ = _ := rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
