module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative
public import JainFirst.Native.StripAnalysis.SliceIndex
import all JainFirst.NativeInterface.V2.Analysis

/-!
# Index subtraction for the actual fixed-boundary section

Restriction of the literal maintained section to the kernel of its physical
translation functional has the restricted Fréchet derivative. Its index is
one less than the index of the unchanged full derivative. This is a linear
slice at the chosen strip, not a nonlinear quotient-chart construction.
-/

@[expose] public noncomputable section

open Function Manifold TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(ChordInterval × ChordInterval, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix} {δ : ℝ}
  {P : Bool → ℝ → Submodule ℝ E}

namespace CobordismFixedBoundarySpatialSectionData

/-- On the very same native section and normalized kernel vector, the
sliced map is the restriction to the literal zero set of the continuous
linear slice functional. Both operators have the same surjectivity, and
its index is the supplied full index less one. -/
theorem normalizedSlice_index (C : CobordismFixedBoundarySpatialSectionData A T δ P)
    (orbit : StripW1p δ P 4) (slice : StripW1p δ P 4 →L[ℝ] ℝ)
    (hNorm : slice orbit = 1) (hKernel : C.linearization orbit = 0)
    (hFred : C.linearization.IsFredholm) {k : ℤ} (hIndex : C.linearization.index = k) :
    HasFDerivAt (fun v : slice.ker ↦ C.sectionMap (slice.ker.subtypeL v))
      (C.linearization.comp slice.ker.subtypeL) 0 ∧
    StripIndexRealization (B := slice.ker) C.linearization slice orbit
      (ContinuousLinearEquiv.refl ℝ slice.ker) (C.linearization.comp slice.ker.subtypeL) (k - 1) ∧
    (Surjective (C.linearization.comp slice.ker.subtypeL) ↔ Surjective C.linearization) := by
  obtain ⟨hSlice, hOnto⟩ :=
    stripIndexRealization_of_normalized_kernel C.linearization slice orbit hNorm hKernel hFred
  rw [hIndex] at hSlice
  refine ⟨?_, hSlice, ⟨?_, hOnto⟩⟩
  · have hComp := (C.section_hasFDerivAt_zero :
        HasFDerivAt C.sectionMap C.linearization 0).comp (0 : slice.ker)
        slice.ker.subtypeL.hasFDerivAt
    simpa only [map_zero, Function.comp_def] using hComp
  · intro h y
    obtain ⟨x, hx⟩ := h y
    exact ⟨slice.ker.subtypeL x, hx⟩

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
