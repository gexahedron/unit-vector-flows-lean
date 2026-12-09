module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionMorseNeck
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNullaryCarrier
import Mathlib.Topology.UniformSpace.CompactConvergence
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentLength
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNullaryRay
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopStableCollision

/-! The exact finite neck converges to the two physical cut half-rays. -/

public noncomputable section

open Filter Metric Set
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary

set_option backward.isDefEq.respectTransparency false

private theorem neckCurve_continuous (L : Ioi (2 : ℝ)) :
    Continuous (topCollisionMorseNeckCurve L.val) :=
  continuous_iff_continuousAt.2 (fun t ↦ (topCollisionMorseNeckCurve_solves L.property t).continuousAt)

/-- The input side of a finite neck, observed in its physical stationary-root time. -/
def topCollisionNeckInputMap (L : Ioi (2 : ℝ)) : C(Ici (0 : ℝ), TrineLevel) :=
  ⟨fun t ↦ topCollisionMorseNeckCurve L.val t.val, (neckCurve_continuous L).comp continuous_subtype_val⟩

/-- The nullary output side, with time zero at the retained disc mark. -/
def topCollisionNeckOutputMap (L : Ioi (2 : ℝ)) : C(Iic (0 : ℝ), TrineLevel) :=
  ⟨fun t ↦ topCollisionMorseNeckCurve L.val (L.val + t.val),
    (neckCurve_continuous L).comp (continuous_const.add continuous_subtype_val)⟩

def topCollisionInputRayMap : C(Ici (0 : ℝ), TrineLevel) :=
  ⟨fun t ↦ topAttachmentCurve t.val, topAttachmentCurve_smooth.continuous.comp continuous_subtype_val⟩

def topCollisionNullaryRayMap : C(Iic (0 : ℝ), TrineLevel) :=
  ⟨topCollisionNullaryRay.curve, topAttachmentCurve_smooth.continuous.comp (continuous_subtype_val.div_const (-1))⟩

/-- On each compact set, every sufficiently long neck already has
exactly the left cut ray map. -/
theorem topCollisionNeckInput_tendsto :
    Tendsto topCollisionNeckInputMap atTop (𝓝 topCollisionInputRayMap) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
  intro K hK
  obtain ⟨b, hb⟩ := (hK.image continuous_subtype_val).bddAbove
  let L₀ : Ioi (2 : ℝ) := ⟨max 3 (b + 1), lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_left _ _)⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop L₀] with L hL t ht
  have hbound : t.val ≤ b := hb (mem_image_of_mem _ ht)
  have hlen : b + 1 ≤ L.val := (le_max_right 3 (b + 1)).trans hL
  have he : topCollisionNeckInputMap L t = topCollisionInputRayMap t :=
    topCollisionMorseNeckCurve_left L.property (by linarith only [hbound, hlen])
  rw [he, dist_self]
  exact hε

/-- On each compact set, the translated right side agrees exactly
with the output ray of the actual nullary carrier. -/
theorem topCollisionNeckOutput_tendsto :
    Tendsto topCollisionNeckOutputMap atTop (𝓝 topCollisionNullaryRayMap) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
  intro K hK
  obtain ⟨b, hb⟩ := (hK.image continuous_subtype_val).bddBelow
  let L₀ : Ioi (2 : ℝ) := ⟨max 3 (1 - b), lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_left _ _)⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop L₀] with L hL t ht
  have hbound : b ≤ t.val := hb (mem_image_of_mem _ ht)
  have hlen : 1 - b ≤ L.val := (le_max_right 3 (1 - b)).trans hL
  have he : topCollisionNeckOutputMap L t = topCollisionNullaryRayMap t := by
    change topCollisionMorseNeckCurve L.val (L.val + t.val) = topAttachmentCurveAtLength (-1) t.val
    rw [topCollisionMorseNeckCurve_right L.property (by linarith only [hbound, hlen])]
    rw [show L.val + t.val - L.val = t.val by ring]
  rw [he, dist_self]
  exact hε

theorem topCollisionNeckEndMaps_tendsto :
    Tendsto (fun L ↦ (topCollisionNeckInputMap L, topCollisionNeckOutputMap L)) atTop
      (𝓝 (topCollisionInputRayMap, topCollisionNullaryRayMap)) :=
  topCollisionNeckInput_tendsto.prodMk_nhds topCollisionNeckOutput_tendsto

/-- The exact finite edge joins the physical root mark to the actual
positive leaf solved by the collared nullary equation. -/
theorem topCollisionMorseNeck_matches_leaf (i : Fin 3) (upper : Bool) {L : ℝ} (hL : 2 < L) :
    TauCeti.timeDependentFlowOf (topCollisionMorseNeckField L) 0 L (topCollisionTarget i upper).tree.eval =
      (topCollisionNullaryNormalized i).disc.map.val.eval ((topCollisionNullaryNormalized i).disc.mark 0) := by
  rw [(topCollisionTarget_eval i upper).1, topCollisionMorseNeckFlow_end hL,
    (topCollisionNullaryNormalized i).eval_eq]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
