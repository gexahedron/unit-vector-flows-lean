module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopUnaryFibre
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase

/-! The same radius retains the whole minimum phase incidence. The
negative argument is the change from output-first to input-first order. -/

public noncomputable section

open Filter Function Set TauCeti

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open HighUnary MiddleUnary TopUnary FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "H" => trineHomeomorphSO3

private theorem at_minimum (i : Fin 3) (w : Circle) :
    basedBoundary i p₀ w = Incidence.axialBoundary i w := by
  apply (H).injective
  rw [basedBoundary_frame, trineShearMorsePoint_zero]
  change H ((H).symm 1) * H (Incidence.axialBoundary i w) = H (Incidence.axialBoundary i w)
  rw [Homeomorph.apply_symm_apply, one_mul]

private theorem sourcePhase_eq_antipodal (r : ℝ) : sourcePhase r = (-1 : Circle) ↔ r = 0 := by
  constructor
  · intro h
    have he := congrArg (fun w : Circle ↦ (w : ℂ).im / (1 - (w : ℂ).re)) h
    change (sourcePhase r : ℂ).im / (1 - (sourcePhase r : ℂ).re) =
      ((-1 : Circle) : ℂ).im / (1 - ((-1 : Circle) : ℂ).re) at he
    rw [phase_parameter_recover] at he
    simpa using he
  · rintro rfl
    apply Circle.ext
    apply Complex.ext <;> norm_num [sourcePhase, MiddleUnary.phaseValue]

private theorem originalInput_stable (i : Fin 3) (r : ℝ) :
    basedBoundary i p₀ (sourcePhase r) ∈ (Φ).stableSet p₀ ↔ r ≠ 0 := by
  rw [at_minimum, trineAdaptive_same_stable, axial_stable_minimum_iff]
  exact (sourcePhase_eq_antipodal r).not

/-- Every original minimum phase remains available and the antipodal
phase stays the exact finite Morse break for this same chosen profile. -/
theorem sharedCommonMinimumPhase_stable (i : Fin 3) (r : ℝ) :
    (sharedBinaryMove (sharedUnarySourceParameter sharedCommonCutoffRadius (-r))).symm
      (basedBoundary i p₀ (sourcePhase r)) ∈ (Φ).stableSet p₀ ↔ r ≠ 0 := by
  by_cases h : |r| ≤ sharedCommonCutoffRadius
  · have hn : |-r| ≤ sharedCommonCutoffRadius := by simpa only [abs_neg] using h
    rw [sharedUnarySourceParameter_core _ _ hn, sharedBinaryMove_inverse, neg_zero, sharedBinaryMove_zero]
    exact originalInput_stable i r
  · have hFar := sharedCommonMinimum_collars i r (lt_of_not_ge h).le
    have hP := hFar _ (sharedUnarySourceParameter_mem sharedCommonCutoffRadius (-r))
    have hn : r ≠ 0 := by
      intro he
      exact h (by rw [he, abs_zero]; exact sharedCommonCutoffRadius_pos.le)
    exact ⟨fun _ ↦ hn, fun _ ↦ hP⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
