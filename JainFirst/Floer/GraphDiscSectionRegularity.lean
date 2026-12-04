module

public import JainFirst.Floer.GraphDiscSection
public import TauCeti.Analysis.Fredholm.Basic
import all JainFirst.Floer.GraphDiscSection

/-!
# Regularity of a constructed physical graph-disc section

The operator in this record is the derivative of the retained nonlinear
section.  A regularity certificate for an unrelated operator does not
inhabit this type.  The product and graph constructors retain this record
together with the original tube, map, support and represented core.
-/

public noncomputable section

open Function Manifold MeasureTheory TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

/-- One genuine physical section and its original full derivative. -/
structure GraphDiscRegularSection (P : ℂ → Submodule ℝ E)
    (J : SmoothAlmostComplexStructure I M) (centre : ℂ → M) (support : Set M)
    (k : ℤ) extends GraphDiscSection (p := p) P J centre support where
  linearization : RealCompactDiscW1p (p := p) P →L[ℝ] Lp E p μ
  hasFDerivAt_zero : HasFDerivAt residual linearization 0
  fredholm : linearization.IsFredholm
  surjective : Surjective linearization
  index_eq : linearization.index = k

/-- The retained operator is the actual Fréchet derivative, not only a
coordinate model with the same numerical index. -/
theorem GraphDiscRegularSection.fderiv_zero {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M} {support : Set M}
    {k : ℤ} (d : GraphDiscRegularSection (p := p) P J centre support k) :
    fderiv ℝ d.residual 0 = d.linearization := d.hasFDerivAt_zero.fderiv

end JainFirst.NativeInterface.V2
