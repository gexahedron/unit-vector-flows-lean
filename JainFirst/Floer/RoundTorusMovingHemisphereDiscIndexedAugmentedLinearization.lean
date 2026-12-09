module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAugmentedContinuousIndex

/-! The actual residual derivative augmented by the same literal marked
boundary readout is bijective on the exact native centre slice. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 85000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Y" => Lp E q μ
local notation "R" => (Fin 3 → ℝ)
local notation "σ" => roundTorusMovingHemisphereDiscIndexedSlice
local notation "A" => roundTorusMovingHemisphereDiscIndexedSlicedResidual
local notation "ev" => roundTorusMovingHemisphereDiscIndexedEvaluation

/-- The actual section derivative with its literal affine marked coordinate. -/
@[expose] def roundTorusMovingHemisphereDiscIndexedAugmentedLinearization (hq : 2 < q) :
    (σ hq).ker →L[ℝ] (Y × R) :=
  let a : (σ hq).ker →L[ℝ] Y := A hq
  let e : (σ hq).ker →L[ℝ] R := (ev hq).comp (σ hq).ker.subtypeL
  a.prod e

theorem roundTorusMovingHemisphereDiscIndexedAugmented_bijective (hq : 2 < q) :
    Bijective (roundTorusMovingHemisphereDiscIndexedAugmentedLinearization hq) := by
  obtain ⟨hF, hI, hS, hE⟩ := roundTorusMovingHemisphereDiscIndexedSliced_regular hq
  have hR : Module.finrank ℝ R = 3 := by simp
  have hI₀ : ContinuousLinearMap.index (𝕜 := ℝ) («E» := (σ hq).ker) («F» := Y) (A hq) =
      Module.finrank ℝ R := hI.trans (congrArg (fun n : ℕ ↦ (n : ℤ)) hR).symm
  unfold roundTorusMovingHemisphereDiscIndexedAugmentedLinearization
  exact roundTorusMovingHemisphereDiscAugmented_of_submodule_index
    (V₀ := U) (Y₀ := Y) (R₀ := R) (σ hq).ker (A hq) (ev hq) hF hI₀ hS hE

end JainFirst.NativeInterface.V2
