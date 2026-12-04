module

public import JainFirst.Floer.GraphActiveDiscSliceNormalization
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAugmentedContinuousIndex
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAugmentedMarkGerm
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarSlice
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm

/-! The actual moving sphere factor has a one-dimensional marked zero
germ in the exact centre slice of its original nonlinear section. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option quotPrecheck false

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "G" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "D" => roundTorusMovingHemisphereDiscNativeResidual (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Y" => Lp F q μ
local notation "K" => closedBall (0 : ℂ) 1
local notation "b₁" => (⟨1, by simp⟩ : K)
local notation "σ" => fun hq : 2 < q ↦ (graphActiveHemisphereDiscNormalization hq).slice
local notation "S" => roundTorusMovingHemisphereDiscNativeSection

/-- The literal native real marked trace, with the physical Cayley
factor one half used by the original hemisphere boundary chart. -/
@[expose] def graphStageActiveHemisphereEvaluation (hq : 2 < q) : W →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (Complex.reCLM.comp ((ContinuousMap.evalCLM ℝ b₁).comp
    ((roundTorusMovingHemisphereDiscScalarValue hq).comp (G).toContinuousLinearMap)))

theorem graphStageActiveHemisphereEvaluation_apply (hq : 2 < q) (x : W) :
    graphStageActiveHemisphereEvaluation hq x =
      (1 / 2 : ℝ) * (roundTorusMovingHemisphereDiscScalarValue hq (G x) b₁).re := rfl

/-- The actual native full section restricted to its original marked
source slice, with no change to the completed carrier or residual. -/
abbrev GraphStageActiveHemisphereZero (hq : 2 < q) :=
  {x : (σ hq).ker // S hq x.val = 0}

def graphStageActiveHemisphereZeroOrigin (hq : 2 < q) : GraphStageActiveHemisphereZero hq :=
  ⟨0, roundTorusMovingHemisphereDiscNativeSection_zero hq⟩

/-- The original one-real-dimensional marked trace is onto on the true
kernel of the actual native sliced derivative. -/
theorem graphStageActiveHemisphereEvaluation_on_kernel (hq : 2 < q) (r : ℝ) :
    ∃ x : (σ hq).ker, D x.val = 0 ∧ graphStageActiveHemisphereEvaluation hq x.val = r := by
  obtain ⟨x, hx, hev⟩ := (roundTorusMovingHemisphereDiscScalarSliced_regular hq).2.2.2 (2 * r)
  have hs : (G).symm x.val ∈ (σ hq).ker := by
    change (σ hq) ((G).symm x.val) = 0
    rw [graphActiveHemisphereDiscNormalization_slice, (G).apply_symm_apply]
    exact x.property
  refine ⟨⟨(G).symm x.val, hs⟩, ?_, ?_⟩
  · change D ((G).symm x.val) = 0
    rw [roundTorusMovingHemisphereDiscNativeResidual.eq_def]
    change (roundDiscEquatorTargetEquiv (q := q)).symm
      (compactDiscResidualL roundTorusMovingHemisphereDiscScalarPlanes
        (G ((G).symm x.val))) = 0
    rw [(G).apply_symm_apply, show compactDiscResidualL
      roundTorusMovingHemisphereDiscScalarPlanes x.val = 0 from hx, map_zero]
  · rw [graphStageActiveHemisphereEvaluation_apply, (G).apply_symm_apply]
    change (1 / 2 : ℝ) * roundTorusMovingHemisphereDiscScalarSlicedEvaluation hq x = r
    rw [hev]
    ring

/-- The derivative augmented by the same literal marked observation is
bijective on the exact native source slice. -/
theorem graphStageActiveHemisphereAugmented_bijective (hq : 2 < q) :
    Bijective (((D).comp (σ hq).ker.subtypeL).prod
      ((graphStageActiveHemisphereEvaluation hq).comp (σ hq).ker.subtypeL)) := by
  obtain ⟨hF, hI, hS⟩ := (graphActiveHemisphereDiscNormalization hq).sliced_regular
    (roundTorusMovingHemisphereDiscNativeResidual_regular hq).1
    (roundTorusMovingHemisphereDiscNativeResidual_regular hq).2.2
  have hi : ContinuousLinearMap.index (𝕜 := ℝ) (E := (σ hq).ker) («F» := Y)
      ((D).comp (σ hq).ker.subtypeL) = Module.finrank ℝ ℝ := by
    rw [hI, (roundTorusMovingHemisphereDiscNativeResidual_regular hq).2.1]
    norm_num
  exact roundTorusMovingHemisphereDiscAugmented_of_submodule_index
    (σ hq).ker ((D).comp (σ hq).ker.subtypeL) (graphStageActiveHemisphereEvaluation hq)
    hF hi hS (graphStageActiveHemisphereEvaluation_on_kernel hq)

/-- An actual inverse-function chart of the original nonlinear zero
set; its coordinate is precisely the retained native marked trace. -/
theorem exists_graphStageActiveHemisphereMarkGerm (hq : 2 < q) :
    ∃ c : OpenPartialHomeomorph (GraphStageActiveHemisphereZero hq) ℝ,
      graphStageActiveHemisphereZeroOrigin hq ∈ c.source ∧
      c (graphStageActiveHemisphereZeroOrigin hq) = 0 ∧
      ∀ x ∈ c.source, c x = graphStageActiveHemisphereEvaluation hq x.val.val := by
  let X := (σ hq).ker
  let i : X →L[ℝ] W := (σ hq).ker.subtypeL
  let A : X →L[ℝ] Y := (D).comp i
  let e : X →L[ℝ] ℝ := (graphStageActiveHemisphereEvaluation hq).comp i
  let f : X → Y := S hq ∘ i
  let : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : CompleteSpace X := (σ hq).isClosed_ker.completeSpace_coe
  have hc : ContDiff ℝ ∞ f :=
    (contDiff_roundTorusMovingHemisphereDiscNativeSection hq).comp i.contDiff
  have hD : HasFDerivAt f A 0 := by
    have h := (hasFDerivAt_roundTorusMovingHemisphereDiscNativeSection hq).comp 0
      (i.hasFDerivAt (x := (0 : X)))
    simpa only [i.map_zero] using h
  exact exists_roundTorusMovingHemisphereDisc_augmentedMarkGerm
    f A e hc hD (roundTorusMovingHemisphereDiscNativeSection_zero hq)
    (graphStageActiveHemisphereAugmented_bijective hq)

end JainFirst.NativeInterface.V2
