module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentClock
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNullaryContinuation
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumCollisionRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNullaryContinuation
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.J0TriangleRotations

/-! The actual varying attachment carries the marked disc and keeps both physical endpoint rays. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped Topology unitInterval

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryOperationSelection MorseCarriers TopUnary TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000

/-- The positive leaf over each solution point of the collared attachment. -/
def topAttachedBead (i : Fin 3) (t : ℝ) : OneMarkedDisc (trineDiagonalBasis i) :=
  triangleRotatedReference i (basedRotation i (topAttachmentCurve t))

theorem topAttachedBead_eval (i : Fin 3) (t : ℝ) :
    (topAttachedBead i t).map.val.eval ((topAttachedBead i t).mark 0) = topAttachmentCurve t := by
  let q := topAttachmentCurve t
  have hm : (topAttachedBead i t).mark 0 = (⟨1, by simp [discBoundary]⟩ : discBoundary) :=
    Subtype.ext (triangleRotatedReference_mark i (basedRotation i q))
  rw [hm]
  exact (basedBoundary_eval i q 1).symm.trans (basedBoundary_one i q)

theorem topAttachedBead_class (i : Fin 3) (t : ℝ) :
    (topAttachedBead i t).map.val.relClass = trineDiagonalBasis i :=
  (topAttachedBead i t).class_eq

theorem topAttachedBead_mark (i : Fin 3) (t : ℝ) : ((topAttachedBead i t).mark 0 : ℂ) = 1 :=
  triangleRotatedReference_mark _ _

/-- The entire actual closed-disc maps vary continuously along the
solutions of the chosen time-dependent attachment. -/
def topAttachedBeadClosedMaps (i : Fin 3) : C(ℝ, C(closedDisc, TrineProduct)) := by
  let g := basedRotation i ∘ topAttachmentCurve
  have hg : Continuous g := (continuous_basedRotation i).comp topAttachmentCurve_smooth.continuous
  let u := (triangleReferenceMarkedDisc i).map.val.closedMap
  let base : ℝ × closedDisc → TriangleRotationGroup × TrineProduct := fun a ↦ (g a.1, u a.2)
  have hb : Continuous base := (hg.comp continuous_fst).prodMk (u.continuous.comp continuous_snd)
  have h : Continuous (fun a : ℝ × closedDisc ↦ (topAttachedBead i a.1).map.val a.2) := by
    refine (continuous_triangleProjectiveRotation.comp hb).congr fun a ↦ ?_
    change triangleProjectiveRotation (g a.1) ((triangleReferenceMarkedDisc i).map.val a.2) = _
    rw [triangleReferenceMarkedDisc_apply, topAttachedBead, triangleRotatedReference_apply]
    rfl
  exact (⟨_, h⟩ : C(ℝ × closedDisc, TrineProduct)).curry

theorem topAttachedBeadClosedMaps_apply (i : Fin 3) (t : ℝ) (z : closedDisc) :
    topAttachedBeadClosedMaps i t z = (topAttachedBead i t).map.val z := by
  unfold topAttachedBeadClosedMaps
  rfl

theorem topAttachedBead_left (i : Fin 3) (t : ℝ) (h : t ≤ 0) :
    topAttachedBead i t = topCollisionDisc i := by
  rw [topAttachedBead, topAttachmentCurve_left t (by linarith)]
  unfold topCollisionDisc
  rfl

theorem topAttachedBead_right (i : Fin 3) (t : ℝ) (h : 1 ≤ t) :
    (topAttachedBead i t).Reparametrized (TriangleNullaryCarrier.normalizedRaw i).disc := by
  have he : topAttachedBead i t = movingTopCollisionBead i 1 := by
    rw [topAttachedBead, topAttachmentCurve_right t (by linarith), movingTopCollisionBead,
      topNullaryBasePath.target, trineShearMorsePoint_zero]
  rw [he]
  exact movingTopCollisionBead_one i

/-- The perturbed edge moves the actual stable nodal mark to the actual
ordered marked evaluation of the selected minimum nullary operation. -/
theorem topAttachmentFlow_matches_selectedNullary (D : Family) (i : Fin 3) (upper : Bool) :
    timeDependentFlowOf topAttachmentField 0 1 (topCollisionTarget i upper).tree.eval =
      selectedNullaryMarkedEval D (movingTopNullaryEndpoint D i) := by
  rw [(topCollisionTarget_eval i upper).1, selectedNullaryMarkedEval_eq_minimum, topAttachmentFlow_end]

theorem topAttachment_left_stable_ray (i : Fin 3) (upper : Bool) (t : Iic (0 : ℝ)) :
    topAttachmentCurve t.val = adaptiveRay (Iic 0) (topCollisionTarget i upper).tree.eval t := by
  rw [(topCollisionTarget_eval i upper).1]
  exact topAttachmentCurve_stationary_left t

/-- The right time collar keeps the full selected nullary output map. -/
theorem topAttachment_right_nullary_ray (i : Fin 3) (t : Iic (0 : ℝ)) :
    topAttachmentCurve (1 - t.val) = (TriangleNullaryCarrier.normalizedRaw i).output.curve t := by
  let u := TriangleNullaryCarrier.normalizedRaw i
  obtain ⟨v, hv⟩ := nullary_output_shared u
  have he := HalfTrajectory.eqOn_flow trineAdaptiveField_adapted isPreconnected_Iic v t.property
  rw [extendCurve_apply _ _ t.property] at he
  have ht : t.val ≤ 0 := t.property
  rw [topAttachmentCurve_right _ (by linarith only [ht])]
  change trineShearMorsePoint 0 = u.output.curve t
  rw [← congrFun hv t, he, u.eval_first, ← trineShearMorsePoint_zero]
  exact (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero
    (trineShearMorsePoint_critical 0) t.val).symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
