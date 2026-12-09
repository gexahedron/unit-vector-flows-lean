module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumSelectedCut
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumNeck
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeckLimits
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

/-! At the fixed minimum the two cut maps are exact on each physical finite
interval, and the one-marked leaf already equals the native seam component. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

theorem sharedMinimumNeck_left_is_binary {upper : Bool} {i : Fin 3} {L : Ici (0 : ℝ)}
    (u : SharedMinimumNeckFibre upper i L) (t : Icc (0 : ℝ) L.val) :
    u.edge t = (sharedMinimumY.input (nodeSlot upper)).curve ⟨t.val, t.property.1⟩ :=
  (u.edge_eq t).trans (sharedMinimumY_input_curve (nodeSlot upper) ⟨t.val, t.property.1⟩).symm

theorem sharedMinimumNeck_right_is_nullary {upper : Bool} {i : Fin 3} {L : Ici (0 : ℝ)}
    (u : SharedMinimumNeckFibre upper i L) (t : Iic (0 : ℝ)) (ht : L.val + t.val ∈ Icc 0 L.val) :
    u.edge ⟨L.val + t.val, ht⟩ = (TriangleNullaryCarrier.normalizedRaw i).output.curve t := by
  rw [u.edge_eq, ← sharedTopNeckRight_limit_is_nullary]
  change p₀ = trineAdaptiveField_adapted.flow t.val p₀
  exact (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 0) t.val).symm

/-- The whole marked native leaf at the length-zero seam is the same
actual map attached to the selected constant root. -/
theorem sharedMinimumNeck_matches_nativeSeam (i : Fin 3) (upper : Bool) :
    (target i upper).tree.component 1 = .disc (triangleNormalizedDisc i p₀).map := by
  rw [(target_components i upper).2, TriangleNullaryCarrier.normalizedRaw_map, trineShearMorsePoint_zero]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
