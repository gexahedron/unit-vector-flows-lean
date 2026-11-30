module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNeckConvergence
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBinarySelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNeckConvergence

/-! The finite neck matches the actual binary and nullary cut operations. -/

public noncomputable section

open Filter Set TauCeti
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false

def topCurvatureInsertedMap (a : TopCollisionBinaryY) (upper : Bool) : C(Ici (0 : ℝ), TrineLevel) :=
  ⟨a.orderedRays upper (nodeSlot upper), by
    rw [topCollisionBinaryY_inserted_ray]
    exact topAttachmentCurve_smooth.continuous.comp continuous_subtype_val⟩

def topCurvatureOutputMap {B : IntegralTrineRelativeSecondHomology} (a : TopCollisionNullaryRaw B) :
    C(Iic (0 : ℝ), TrineLevel) :=
  ⟨a.output.curve, by
    rw [topCollisionNullaryRay_unique]
    exact topCollisionNullaryRayMap.continuous⟩

/-- The two direct observations of a long finite edge converge to the exact
physical rays on the two selected pieces, with their boundary parameters. -/
theorem topCurvatureMorseCollar_limits {B : IntegralTrineRelativeSecondHomology}
    (a : TopCollisionBinaryY) (d : TopCollisionNullaryRaw B) (upper : Bool) :
    Tendsto (fun L ↦ (topCollisionNeckInputMap L, topCollisionNeckOutputMap L)) atTop
      (𝓝 (topCurvatureInsertedMap a upper, topCurvatureOutputMap d)) := by
  have ha : topCurvatureInsertedMap a upper = topCollisionInputRayMap := by
    apply ContinuousMap.ext
    intro t
    exact congrFun (topCollisionBinaryY_inserted_ray a upper) t
  have hd : topCurvatureOutputMap d = topCollisionNullaryRayMap := by
    apply ContinuousMap.ext
    intro t
    exact congrFun (topCollisionNullaryRay_unique d.output) t
  rw [ha, hd]
  exact topCollisionNeckEndMaps_tendsto

/-- Each finite connector satisfies both exact node attachment equations. -/
theorem topCurvatureMorseCollar_endpoints {B : IntegralTrineRelativeSecondHomology}
    (a : TopCollisionBinaryY) (d : TopCollisionNullaryRaw B) {L : ℝ} (hL : 2 < L) :
    timeDependentFlowOf (topCollisionMorseNeckField L) 0 L a.node =
      d.disc.map.val.eval (d.disc.mark 0) := by
  rw [a.node_eq, d.eval_eq, topCollisionMorseNeckFlow_end hL]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
