module

public import JainFirst.Native.BlockF3SmoothDensity
public import JainFirst.StripParameterApproximation
import all JainFirst.Native.BlockF3SmoothDensity
import all JainFirst.Native.BlockF3SmoothParameters

/-!
# The actual bounded action of smooth relative Banach parameters

The full relative smooth field space acts by `Y(v) w` on the actual `Lᵖ` target.
The weighted-synthesis Banach family has dense image in that field space.
Consequently a continuous annihilator vanishing on the Banach parameter action
vanishes on every smooth relative field. No claim that the smooth Banach space
contains every smooth test function is needed.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {V S : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (K : Compacts (ℝ × V)) (σ : ℝ × V → SymplecticForm V)
  (J : ℝ × V → AlmostComplexStructure V) (U : Set V)
  {v : S → ℝ × V} (hv : Continuous v) {w : S → V} (hw : MemLp w p μ)

/-- The full smooth relative fields act continuously on the genuine `Lᵖ` target. -/
def relativeFieldAction : SmoothRelativeDirections K σ J U →L[ℝ] Lp V p μ :=
  (supportedAction (k := 0) hv hw).comp ((finiteReading K 0).comp
    (⟨(SmoothRelativeDirections K σ J U).subtype, continuous_subtype_val⟩ :
      SmoothRelativeDirections K σ J U →L[ℝ] SmoothFields K))

/-- The field action has its exact almost-everywhere compatible-variation formula. -/
theorem relativeFieldAction_ae (Y : SmoothRelativeDirections K σ J U) :
    relativeFieldAction K σ J U hv hw Y =ᵐ[μ] fun z ↦ Y.val (v z) (w z) := by
  simpa only [relativeFieldAction, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
    Submodule.coe_subtype, finiteReading_apply] using
    coeFn_supportedAction hv hw (finiteReading K 0 Y.val)

/-- The actual bounded parameter action for the single dense smooth Banach family. -/
def smoothVariationAction :
    SmoothParameters K σ J U (smoothTestingFamily K σ J U) →L[ℝ] Lp V p μ :=
  (relativeFieldAction K σ J U hv hw).comp
    (smoothParameterMap K σ J U (smoothTestingFamily K σ J U))

/-- The Banach parameter action reads the actual smooth endomorphism field. -/
theorem smoothVariationAction_ae
    (Y : SmoothParameters K σ J U (smoothTestingFamily K σ J U)) :
    smoothVariationAction K σ J U hv hw Y =ᵐ[μ]
      fun z ↦ (smoothParameterMap K σ J U (smoothTestingFamily K σ J U) Y).val (v z) (w z) :=
  relativeFieldAction_ae K σ J U hv hw _

/-- Density replaces exact inclusion of all smooth tests in a Floer smooth Banach space. -/
theorem annihilator_smoothVariationAction
    (ℓ : Lp V p μ →L[ℝ] ℝ)
    (hℓ : ∀ Y, ℓ (smoothVariationAction K σ J U hv hw Y) = 0)
    (Y : SmoothRelativeDirections K σ J U) :
    ℓ (relativeFieldAction K σ J U hv hw Y) = 0 := by
  have heq := (denseRange_smoothParameterMap K σ J U).equalizer
    (ℓ.continuous.comp (relativeFieldAction K σ J U hv hw).continuous)
    continuous_const (funext hℓ)
  exact congrFun heq Y

end JainFirst.Native.Slice.Block.F3
