module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryInputRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all TauCeti.Geometry.Manifold.Flow.Eulerian

/-! Shear parameter zero recovers the original field and its whole raw ray. -/

public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I⁺" => Ici (0 : ℝ)

theorem sharedBinaryInputFamily_zero_parameter (t : ℝ) (q : TrineLevel) :
    sharedBinaryInputFamily 0 t q = Φ t q := by
  change sharedBinaryMove (0 * topCommonTimeCut t) (Φ t q) = _
  rw [zero_mul, sharedBinaryMove_zero]

theorem sharedBinaryInputField_zero_parameter (t : ℝ) (q : TrineLevel) :
    sharedBinaryInputField 0 t q = trineAdaptiveField q := by
  obtain ⟨x, rfl⟩ := (sharedBinaryInputFamily 0 t).surjective q
  have he : (fun u ↦ sharedBinaryInputFamily 0 u x) = fun u ↦ Φ u x :=
    funext fun u ↦ sharedBinaryInputFamily_zero_parameter u x
  rw [sharedBinaryInputField, eulerianField_apply_apply, Manifold.curveVelocity_apply,
    he, (trineAdaptiveField_adapted.isMIntegralCurve_flow x t).mfderiv,
    sharedBinaryInputFamily_zero_parameter]
  exact one_smul ℝ _

/-- On the unchanged region the two PDE presentations are identical
on the entire physical ray, including its origin and limit. -/
def sharedBinaryZeroRayEquiv (q limit : TrineLevel) :
    SharedBinaryInputRay 0 q limit ≃ ForwardEdge trineAdaptiveField q limit where
  toFun u :=
    ⟨u.curve, u.nodeValue, by
      intro t ht
      exact (sharedBinaryInputField_zero_parameter t _ ▸ u.solves t ht), u.endLimit⟩
  invFun u :=
    ⟨u.curve, u.nodeValue, by
      intro t ht
      exact ((sharedBinaryInputField_zero_parameter t _).symm ▸ u.integralCurve t ht), u.endLimit⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

theorem sharedBinaryZeroRayEquiv_curve (q limit : TrineLevel) (u : SharedBinaryInputRay 0 q limit) :
    (sharedBinaryZeroRayEquiv q limit u).curve = u.curve := by
  rw [sharedBinaryZeroRayEquiv]
  rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
