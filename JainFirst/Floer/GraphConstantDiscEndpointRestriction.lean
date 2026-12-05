module

public import JainFirst.Floer.GraphConstantDiscMarkedSection
public import JainFirst.Floer.GraphDiscEndpointGeometry
import all JainFirst.Floer.GraphConstantDiscMarkedSection
import all JainFirst.Floer.GraphDiscSection
import all JainFirst.Floer.GraphDiscEndpointGeometry

/-!
# Restricting one retained constant endpoint

The physical map, frame, residual, derivative and constant-kernel
evaluation are unchanged. The support chart is the restriction of the
same original zero chart, so shrinking for frame bounds never selects a
second constant section or another nonlinear chart.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Restrict the original support chart and the same constant regular
section to one smaller open neighbourhood. -/
def GraphConstantDiscMarkedSection.restrictOpen {P : Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {y : M} {support : Set M} {k : ℤ}
    (d : GraphConstantDiscMarkedSection (p := p) P J y support k)
    (V : Set (RealCompactDiscW1p (p := p) (fun _ : ℂ ↦ P)))
    (hV : IsOpen V) (h0 : 0 ∈ V) (hVU : V ⊆ d.U) :
    GraphConstantDiscMarkedSection (p := p) P J y support k := by
  refine {
    toGraphDiscRegularSection := d.toGraphDiscRegularSection.restrictOpen V hV h0 hVU
    kernelEvaluation := d.kernelEvaluation
    kernelEvaluation_raw := d.kernelEvaluation_raw
    zeroChart := d.zeroChart.restrOpen (Subtype.val ⁻¹' V)
      (hV.preimage continuous_subtype_val)
    zeroChart_source := ?_
    zeroChart_at_zero := d.zeroChart_at_zero
    zeroChart_physical := ?_ }
  · rw [OpenPartialHomeomorph.restrOpen_source, d.zeroChart_source]
    ext x
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hVU h, h⟩⟩
  · intro x hx z hz
    exact d.zeroChart_physical x hx.1 z hz

/-- Every physical endpoint clause survives the simultaneous
restriction of the retained constant section and its support chart. -/
theorem GraphDiscEndpointGeometry.restrictConstantMarkedOpen
    {P : Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
    {y : M} {support : Set M} {k : ℤ} {brane : BraneData I M}
    {d : GraphConstantDiscMarkedSection (p := p) P J y support k}
    (h : GraphDiscEndpointGeometry brane d.toGraphDiscRegularSection.toGraphDiscSection)
    (V : Set (RealCompactDiscW1p (p := p) (fun _ : ℂ ↦ P)))
    (hV : IsOpen V) (h0 : 0 ∈ V) (hVU : V ⊆ d.U) :
    GraphDiscEndpointGeometry brane
      (d.restrictOpen V hV h0 hVU).toGraphDiscRegularSection.toGraphDiscSection := by
  refine ⟨fun x hx ↦ h.boundary_tangent x hx.2,
    fun x hx ↦ h.state_variation x hx.2, ?_⟩
  obtain ⟨C, hC, hbound⟩ := h.frame_bounds
  exact ⟨C, hC, fun x hx ↦ hbound x (hVU hx)⟩

end JainFirst.NativeInterface.V2
