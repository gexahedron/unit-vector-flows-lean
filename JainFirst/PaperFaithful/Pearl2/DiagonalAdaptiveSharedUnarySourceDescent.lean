module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryInputRays
public import JainFirst.Floer.UnaryStripTransport
public import JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryInputRays
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-! An undecorated two-marked source does not retain the normalization
needed for the ordered opposite far fields. -/

public noncomputable section

open Bundle Complex Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.UnaryStrip
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "I⁺" => Ici (0 : ℝ)

private theorem sourcePhase_cayley_neg (s : ℝ) :
    (sourcePhase s : ℂ) = (((-s : ℝ) : ℂ) - I) / (((-s : ℝ) : ℂ) + I) := by
  change (⟨(s ^ 2 - 1) / (s ^ 2 + 1), 2 * s / (s ^ 2 + 1)⟩ : ℂ) = _
  have hD : (s ^ 2 + 1 : ℝ) ≠ 0 := (phaseDen_pos s).ne'
  have hC : ((s : ℂ) ^ 2 + 1 : ℂ) ≠ 0 := by exact_mod_cast hD
  have hI : (-((s : ℂ)) + I : ℂ) ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have he (x y : ℝ) : (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [he]
  push_cast
  field_simp [hC, hI]
  ring_nf
  rw [I_sq]
  ring

theorem sharedUnaryTranslation_marks (s t : ℝ) :
    (translateDisc (s - t)).toFun (sourcePhase s : ℂ) = (sourcePhase t : ℂ) := by
  rw [sourcePhase_cayley_neg, sourcePhase_cayley_neg, translateDisc_cayley _ (by simp)]
  push_cast
  rw [show -(s : ℂ) + ((s : ℂ) - (t : ℂ)) = -(t : ℂ) by ring]

/-- The two bare ordered marks have one source automorphism orbit. -/
theorem sharedUnaryUndecoratedSource_orbit (s t : ℝ) :
    ∃ f : DiscAutomorphism, f.toFun 1 = 1 ∧ f.toFun (sourcePhase s : ℂ) = (sourcePhase t : ℂ) :=
  ⟨translateDisc (s - t), translateDisc_one _, sharedUnaryTranslation_marks s t⟩

/-- The coefficient remains detectable in the actual vector field.
The two solutions with the same far orbit are compared backwards to
their time-zero trine points. -/
theorem sharedBinaryInputField_injective : Injective sharedBinaryInputField := by
  intro a b h
  let γ (c t : ℝ) := sharedBinaryInputFamily c t p₃
  have hsolve (c : ℝ) : IsMIntegralCurveOn (fun t ↦ (t, γ c t))
      (timeDependentSuspensionField (sharedBinaryInputField c)) I⁺ := by
    apply SharedBinaryInputRay.lift_solution
    intro t _
    exact (sharedBinaryInputCurve_solves c t p₃).hasMFDerivWithinAt
  have hb := hsolve b
  rw [← h] at hb
  have hAnchor : γ a 1 = γ b 1 :=
    (sharedBinaryInputFamily_far a le_rfl _).trans (sharedBinaryInputFamily_far b le_rfl _).symm
  have he := (hsolve a).eqOn_of_isPreconnected hb isPreconnected_Ici (show (1 : ℝ) ∈ I⁺ from zero_le_one)
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (contMDiff_timeDependentSuspensionField ((sharedBinaryInputField_smooth a).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞))).contMDiffAt) (Prod.ext rfl hAnchor)
  have h0 := congrArg Prod.snd (he (show (0 : ℝ) ∈ I⁺ from le_rfl))
  change sharedBinaryInputFamily a 0 p₃ = sharedBinaryInputFamily b 0 p₃ at h0
  rw [sharedBinaryInputFamily_zero, sharedBinaryInputFamily_zero] at h0
  exact sharedBinaryRoot_injective h0

/-- Invariance under every automorphism carrying the two ordered
bare marks would force a single actual coefficient. -/
theorem sharedUnaryField_eq_of_undecorated_descent (A : ℝ → ℝ)
    (h : ∀ (s t : ℝ) (f : DiscAutomorphism), f.toFun 1 = 1 →
      f.toFun (sourcePhase s : ℂ) = (sourcePhase t : ℂ) →
      sharedBinaryInputField (A s) = sharedBinaryInputField (A t)) :
    ∀ s t, A s = A t := by
  intro s t
  obtain ⟨f, hf, hmark⟩ := sharedUnaryUndecoratedSource_orbit s t
  exact sharedBinaryInputField_injective (h s t f hf hmark)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
