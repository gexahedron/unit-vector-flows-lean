module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-! The exact zero of the original nonlinear fixed-boundary section on its own completed carrier. -/

public noncomputable section

open Bundle Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 24000

section NativeZero

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(ChordInterval × ChordInterval, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local instance mixedStageCobordismRelativeNativeZeroExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance mixedStageCobordismRelativeNativeZeroCLMFiniteInst : FiniteDimensional ℝ (E →L[ℝ] W) :=
  ContinuousLinearMap.finiteDimensional
local instance mixedStageCobordismRelativeNativeZeroFeatureFiniteInst :
    FiniteDimensional ℝ ((ℝ × ℝ) →L[ℝ] CobordismFixedBoundaryFeatures E W) :=
  ContinuousLinearMap.finiteDimensional

/-- At the center of the actual spatial tube, the maintained completed section is zero. -/
theorem mixedStageCobordismRelativeNativeSection_zero (C : CobordismFixedBoundarySpatialSectionData A T δ P) :
    C.sectionMap 0 = 0 := by
  simp only [CobordismFixedBoundarySpatialSectionData.sectionMap, SpatialStripTube.spatialSection_zero]

end NativeZero

end JainFirst.Pairwise
