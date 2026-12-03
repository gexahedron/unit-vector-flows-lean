module

public import JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSection

/-! Bundled exact derivative data on the original weighted fixed-boundary chart. -/

public noncomputable section

open Bundle Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(ChordInterval × ChordInterval, M)}
  {form : SmoothTwoForm I M} {A : StripData form}

local instance mixedStageCobordismRelativeNativePackExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual weighted nonlinear section and its computed Fredholm
derivative on the literal trace of the chosen physical frame. -/
structure MixedStageCobordismRelativeWeightedSection
    (F : CobordismFixedBoundaryAmbientFrame i u₀)
    (h₀ : ∀ s, u₀ (s,chordStart) ∈ range j₀)
    (h₁ : ∀ s, u₀ (s,chordFinish) ∈ range j₁) (δ : ℝ) (A : StripData form) where
  T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix
  C : CobordismFixedBoundarySpatialSectionData A T δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u₀ F.frame h₀ h₁)
  centre : C.S.map 0 = u₀
  derivative : HasFDerivAt C.sectionMap C.linearization 0
  fredholm : (fderiv ℝ C.sectionMap 0).IsFredholm

variable {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {h₀ : ∀ s, u₀ (s,chordStart) ∈ range j₀} {h₁ : ∀ s, u₀ (s,chordFinish) ∈ range j₁} {δ : ℝ}

/-- The integer of this actual nonlinear section at its selected center. -/
@[expose] def MixedStageCobordismRelativeWeightedSection.index
    (S : MixedStageCobordismRelativeWeightedSection F h₀ h₁ δ A) : ℤ :=
  (fderiv ℝ S.C.sectionMap 0).index

end JainFirst.Pairwise
