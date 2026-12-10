module

public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationModel
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceActualGaugePhysicalValue

/-!
# Actual continuation readers under the original source gauges

The established projector-gauge construction already gives source equivalences
at the same weight, both original boundary traces, and continuous forward and
inverse coefficient fields with their first derivatives. This module attaches
those equivalences to the literal retained tubes. The true value reader is
identified on the entire closed strip, then extended by its own transverse
clamp. Hence its full bounded-function norm is continuous even though the
tubes themselves were supplied independently.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

/-- The native tube reader's own physical transverse clamp. -/
def sourceValueClamp : C(Point, Point) :=
  ⟨fun z ↦ (closedStripValuePoint z).val,
    continuous_subtype_val.comp stripValueProjection.continuous⟩

variable {E H M Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [TopologicalSpace Q]
  {δ : ℝ} {planes : Q → Bool → ℝ → Submodule ℝ E} {q₀ : Q}

omit [CompleteSpace E] in
theorem fullBoundedValue_sourceValueClamp {P : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ P) (x : StripW1p δ P 4) (z : Point) :
    T.fullBoundedValue x (sourceValueClamp z) = T.fullBoundedValue x z := by
  rw [T.fullBoundedValue_apply, T.fullBoundedValue_apply]
  have hClamp : closedStripValuePoint (sourceValueClamp z) = closedStripValuePoint z :=
    Subtype.ext (closedStripValuePoint_coe (closedStripValuePoint z).property)
  rw [hClamp]

variable (G : ContinuousWeightedSourceGaugeFamily planes q₀)
  (T₀ : SpatialStripTube I (M := M) δ (planes q₀))

/-- The actual source field read using the native value clamp. -/
def sourceGaugeValueField (q : G.neighborhood) : Point →ᵇ (E →L[ℝ] E) :=
  (G.forwardField q).compContinuous sourceValueClamp

omit [CompleteSpace E] in
theorem continuous_sourceGaugeValueField : Continuous (sourceGaugeValueField G) :=
  (BoundedContinuousFunction.continuous_compContinuous sourceValueClamp).comp G.continuous_forward

/-- The reference tube's actual reader, transported by the original
gauge and the same transverse clamp. -/
def sourceGaugeValueReader (q : G.neighborhood) :
    StripW1p δ (planes q₀) 4 →L[ℝ] (Point →ᵇ E) :=
  (BoundedContinuousFunction.applyCLM (sourceGaugeValueField G q)).comp T₀.fullBoundedValue

omit [CompleteSpace E] in
theorem continuous_sourceGaugeValueReader : Continuous (sourceGaugeValueReader G T₀) :=
  (BoundedContinuousFunction.applyCLM.continuous.comp
    (continuous_sourceGaugeValueField G)).clm_comp continuous_const

/-- Equality in the full bounded-function space, including both
physical boundary lines and the clamped extension. This retains the exact
original tube at the new parameter and the exact original weighted source. -/
theorem sourceGaugeValueReader_eq (hδ : 0 ≤ δ) (q : G.neighborhood)
    (T : SpatialStripTube I (M := M) δ (planes q.val)) :
    T.fullBoundedValue.comp ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap =
      sourceGaugeValueReader G T₀ q := by
  apply ContinuousLinearMap.ext
  intro x
  apply BoundedContinuousFunction.ext
  intro z
  have h := DiscNonlinear.native_fullBoundedValue_sourceGauge T₀ T (G.gauge q) hδ x
    (closedStripValuePoint z).property
  change T.fullBoundedValue ((G.gauge q).sourceEquiv δ hδ 4 x) (sourceValueClamp z) =
    (G.gauge q).forward.toFun (sourceValueClamp z)
      (T₀.fullBoundedValue x (sourceValueClamp z)) at h
  rw [fullBoundedValue_sourceValueClamp T, fullBoundedValue_sourceValueClamp T₀] at h
  simp only [sourceGaugeValueReader, ContinuousLinearMap.comp_apply,
    BoundedContinuousFunction.applyCLM_apply, sourceGaugeValueField,
    BoundedContinuousFunction.compContinuous_apply]
  change T.fullBoundedValue ((G.gauge q).sourceEquiv δ hδ 4 x) z =
    G.forwardField q (sourceValueClamp z) (T₀.fullBoundedValue x z)
  rw [G.forward_apply]
  exact h

include T₀ in
/-- Operator-norm continuity of the actual retained value readers
follows from the genuine source-gauge family; it is not an additional input. -/
theorem continuous_actualSourceGaugeValues (hδ : 0 ≤ δ)
    (T : ∀ q : G.neighborhood, SpatialStripTube I (M := M) δ (planes q.val)) :
    Continuous (fun q : G.neighborhood ↦
      (T q).fullBoundedValue.comp ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) := by
  exact (continuous_sourceGaugeValueReader G T₀).congr
    (fun q ↦ (sourceGaugeValueReader_eq G T₀ hδ q (T q)).symm)

/-- The full original weighted-jet reader is continuous under the same
source gauges, with no change of the original weight. -/
theorem continuous_actualSourceGaugeRaw (hδ : 0 ≤ δ) :
    Continuous (fun q : G.neighborhood ↦
      (StripW1p δ (planes q.val) 4).subtypeL.comp
        ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) :=
  G.continuous_sourceEquiv_reader δ hδ 4

end JainFirst.Unconditional.ContinuationEquationContinuity
