module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentBeads
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentBeads
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.PaperFaithful.Pearl2.TopUnaryFrames
import all JainFirst.J0TriangleRotations

/-! A finite inserted Morse edge with an actual normalized holomorphic leaf. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMorseBoundary TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow

private theorem rev_ne (exterior : Fin 2) : exterior.rev ≠ exterior := by
  fin_cases exterior <;> decide

private def sharedNeckPreimage (exterior : Fin 2) : TrineLevel :=
  sharedBinaryRoot (sharedBinaryCoefficient exterior + sharedBinaryCoefficient exterior)

private theorem sharedNeckPreimage_stable (exterior : Fin 2) :
    sharedNeckPreimage exterior ∈ (Φ).stableSet p₀ := by
  apply sharedBinaryRoot_minimum_stable
  intro h
  exact sharedBinaryCoefficient_ne exterior (by linarith only [h])

/-- The inserted ray is the actual solution of the other ordered input field. -/
def sharedTopNeckCurve (exterior : Fin 2) (t : ℝ) : TrineLevel :=
  sharedBinaryInputFamily (sharedBinaryCoefficient exterior.rev) t (sharedNeckPreimage exterior)

theorem sharedTopNeckCurve_start (exterior : Fin 2) :
    sharedTopNeckCurve exterior 0 = (sharedTopBinaryY exterior).node := by
  unfold sharedTopNeckCurve
  rw [sharedBinaryInputFamily_zero, sharedBinaryCoefficient_opposite (rev_ne exterior)]
  let a := sharedBinaryCoefficient exterior
  change sharedBinaryMove (-a) (sharedBinaryMove (a + a) p₃) = sharedBinaryMove a p₃
  rw [sharedBinaryMove_add]
  exact congrArg (fun b : ℝ ↦ sharedBinaryMove b p₃) (by ring)

theorem sharedTopNeckCurve_continuous (exterior : Fin 2) :
    Continuous (sharedTopNeckCurve exterior) := by
  unfold sharedTopNeckCurve
  exact (binaryInput_curve_differentiable (sharedBinaryCoefficient exterior.rev)
    (sharedNeckPreimage exterior)).continuous

theorem sharedTopNeckCurve_tendsto_minimum (exterior : Fin 2) :
    Tendsto (sharedTopNeckCurve exterior) atTop (𝓝 p₀) := by
  refine (Flow.mem_stableSet.1 (sharedNeckPreimage_stable exterior)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact (sharedBinaryInputFamily_far _ ht _).symm

/-- The terminal marked point of the actual finite edge specifies the
normalized unbroken (J_0)-holomorphic leaf. -/
def sharedTopNeckLeaf (exterior : Fin 2) (i : Fin 3) (length : ℝ) :
    TriangleNullaryCarrier.OneMarkedDisc (trineDiagonalBasis i) :=
  triangleNormalizedDisc i (sharedTopNeckCurve exterior length)

theorem sharedTopNeckLeaf_eval (exterior : Fin 2) (i : Fin 3) (length : ℝ) :
    (sharedTopNeckLeaf exterior i length).map.val.eval ((sharedTopNeckLeaf exterior i length).mark 0) =
      sharedTopNeckCurve exterior length := by
  unfold sharedTopNeckLeaf
  rw [triangleNormalizedDisc_firstMark, triangleNormalizedDisc_evaluation]

theorem sharedTopNeckLeaf_mark (exterior : Fin 2) (i : Fin 3) (length : ℝ) :
    (sharedTopNeckLeaf exterior i length).mark 0 = triangleFirstMark :=
  triangleNormalizedDisc_firstMark _ _

theorem sharedTopNeckLeaf_class (exterior : Fin 2) (i : Fin 3) (length : ℝ) :
    (sharedTopNeckLeaf exterior i length).map.val.relClass = trineDiagonalBasis i :=
  (sharedTopNeckLeaf exterior i length).class_eq

theorem sharedTopNeckLeaf_zero (exterior : Fin 2) (i : Fin 3) :
    sharedTopNeckLeaf exterior i 0 = triangleNormalizedDisc i (sharedTopBinaryY exterior).node :=
  congrArg (triangleNormalizedDisc i) (sharedTopNeckCurve_start exterior)

private theorem continuous_normalizedClosedMap (i : Fin 3) :
    Continuous (fun q : TrineLevel ↦ (triangleNormalizedDisc i q).map.val.closedMap) := by
  let u := (triangleReferenceMarkedDisc i).map.val.closedMap
  let q (v : TrineLevel × closedDisc) := (basedRotation i v.1, u v.2)
  have hq : Continuous q := ((continuous_basedRotation i).comp continuous_fst).prodMk
    (u.continuous.comp continuous_snd)
  have hd : Continuous (fun v : TrineLevel × closedDisc ↦ (triangleNormalizedDisc i v.1).map.val v.2) := by
    refine (continuous_triangleProjectiveRotation.comp hq).congr fun v ↦ ?_
    change triangleProjectiveRotation (basedRotation i v.1) ((triangleReferenceMarkedDisc i).map.val v.2) = _
    rw [triangleReferenceMarkedDisc_apply]
    exact (triangleRotatedReference_apply i (basedRotation i v.1) v.2).symm.trans
      ((normalizedDisc_eqOn_based i v.1 v.2.property).symm)
  let d := (⟨_, hd⟩ : C(TrineLevel × closedDisc, TrineProduct)).curry
  exact d.continuous.congr (fun _ ↦ rfl)

/-- The actual normalized leaf approaches the selected minimum nullary
disc in the entire compact-open closed-map topology. -/
theorem sharedTopNeckLeaf_tendsto_nullary (exterior : Fin 2) (i : Fin 3) :
    Tendsto (fun length ↦ (sharedTopNeckLeaf exterior i length).map.val.closedMap) atTop
      (𝓝 (TriangleNullaryCarrier.normalizedRaw i).disc.map.val.closedMap) := by
  have h := (continuous_normalizedClosedMap i).continuousAt.tendsto.comp
    (sharedTopNeckCurve_tendsto_minimum exterior)
  simpa only [comp_def, sharedTopNeckLeaf, trineShearMorsePoint_zero, TriangleNullaryCarrier.normalizedRaw_map] using h

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
