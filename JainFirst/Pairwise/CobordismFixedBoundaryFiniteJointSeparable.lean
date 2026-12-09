module

public import JainFirst.NativeInterface.V2.StripSpaces
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Second countability of the actual weighted strip states

The native state topology is the subspace topology of the three genuine
weighted jets in one product-valued Lp space. The cylindrical measure is
the restriction of real planar volume and is separable. No replacement
Sobolev space or density assertion about geometric solutions is used.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace JainFirst.Pairwise

set_option autoImplicit false

/-- The actual closed native jet subspace is second countable for finite
exponent and finite-dimensional real fibre, for every weight and every
trace family. The ambient Lp space uses the original strip measure. -/
theorem cobordismFixedBoundary_finiteJointStripW1p_secondCountable
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p ≠ ⊤)] :
    SecondCountableTopology (NativeInterface.V2.StripW1p δ planes p) := by
  let μ : Measure (ℝ × ℝ) := volume.restrict Floer.openStrip
  have : IsSeparable μ := by
    dsimp [μ]
    infer_instance
  have : TopologicalSpace.SeparableSpace (E × E × E) := inferInstance
  have : SecondCountableTopology (Lp (E × E × E) p μ) := Lp.SecondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology _

local instance finiteJointSeparableFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The exact weighted state crossed with the one fixed finite parameter
space is second countable. -/
theorem cobordismFixedBoundary_finiteJointWeightedDomain_secondCountable
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) (n : ℕ) :
    SecondCountableTopology (NativeInterface.V2.StripW1p δ planes 4 × (Fin n → ℝ)) := by
  have : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have := cobordismFixedBoundary_finiteJointStripW1p_secondCountable δ planes 4
  infer_instance

end JainFirst.Pairwise
