module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointSeparable
public import JainFirst.Analysis.SeparableHilbertParameters

/-!
# Separability of the unchanged joint weighted state

The joint state is the original weighted W¹,⁴ space times the geometric
parameter line. The proof uses the actual weighted-jet realization, for
the supplied weight and trace planes, and does not replace its norm.
-/

public noncomputable section

open TopologicalSpace
open scoped ENNReal

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

open NativeInterface.V2 Analysis

set_option autoImplicit false

variable {Fibre : Type} [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

/-- Second countability uses the retained weight and trace subspaces exactly. -/
theorem jointWeightedState_secondCountable
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ Fibre) :
    SecondCountableTopology (StripW1p δ planes 4 × ℝ) := by
  let : SecondCountableTopology (StripW1p δ planes 4) :=
    Pairwise.cobordismFixedBoundary_finiteJointStripW1p_secondCountable δ planes 4
  infer_instance

/-- The same joint state is separable in its existing topology. -/
theorem jointWeightedState_separable
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ Fibre) :
    SeparableSpace (StripW1p δ planes 4 × ℝ) := by
  let : SecondCountableTopology (StripW1p δ planes 4 × ℝ) :=
    jointWeightedState_secondCountable δ planes
  infer_instance

/-- Compact relative homotopies retain their one original Hilbert direction. -/
theorem compactJointDomain_secondCountable
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ Fibre) :
    SecondCountableTopology ((StripW1p δ planes 4 × ℝ) × HilbertParameters) := by
  let : SecondCountableTopology (StripW1p δ planes 4 × ℝ) :=
    jointWeightedState_secondCountable δ planes
  let : SecondCountableTopology HilbertParameters := secondCountableTopology_hilbertParameters
  infer_instance

/-- Moving relative homotopies retain both independent Hilbert directions. -/
theorem movingJointDomain_secondCountable
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ Fibre) :
    SecondCountableTopology
      ((StripW1p δ planes 4 × ℝ) × (HilbertParameters × HilbertParameters)) := by
  let : SecondCountableTopology (StripW1p δ planes 4 × ℝ) :=
    jointWeightedState_secondCountable δ planes
  let : SecondCountableTopology HilbertParameters := secondCountableTopology_hilbertParameters
  infer_instance

end JainFirst.Unconditional.RelativeHomotopyChartCover
