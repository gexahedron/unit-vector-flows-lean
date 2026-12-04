module

public import JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.GraphDiscSectionRegularity

/-!
# One actual disc section with its retained source normalization

The full derivative and the two marked-source directions are retained in
one constructed datum. The resulting sliced Fredholm, index and onto
properties therefore refer to exactly the same nonlinear CR section.
-/

public noncomputable section

open Function Manifold MeasureTheory TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

/-- The selected original full section together with its actual active
source normalization. The final parameter is the full index. -/
structure GraphDiscSlicedRegularSection (P : ℂ → Submodule ℝ E)
    (J : SmoothAlmostComplexStructure I M) (centre : ℂ → M) (support : Set M)
    (k : ℤ) extends GraphDiscRegularSection (p := p) P J centre support k where
  normalization : GraphDiscSliceNormalization linearization

namespace GraphDiscSlicedRegularSection

variable {P : ℂ → Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
  {centre : ℂ → M} {support : Set M} {k : ℤ}
  (d : GraphDiscSlicedRegularSection (p := p) P J centre support k)

/-- The actual sliced derivative remains onto Fredholm, with full index
minus the two retained source coordinates. -/
theorem sliced_regular :
    let σ := d.normalization.slice
    let A := d.linearization.comp σ.ker.subtypeL
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := σ.ker) (F := Lp E p μ) A ∧
    ContinuousLinearMap.index (𝕜 := ℝ) (E := σ.ker) (F := Lp E p μ) A = k - 2 ∧
    Surjective A := by
  obtain ⟨hF, hI, hS⟩ := d.normalization.sliced_regular d.fredholm d.surjective
  exact ⟨hF, hI.trans (congrArg (fun z : ℤ ↦ z - 2) d.index_eq), hS⟩

/-- These conclusions hold for the derivative of the restricted actual
nonlinear residual, not only a selected model operator. -/
theorem sliced_residual_hasFDerivAt :
    let σ := d.normalization.slice
    HasFDerivAt (fun x : σ.ker ↦ d.residual x.val)
      (d.linearization.comp σ.ker.subtypeL) 0 :=
  d.normalization.residual_hasFDerivAt d.hasFDerivAt_zero

end GraphDiscSlicedRegularSection

end JainFirst.NativeInterface.V2
