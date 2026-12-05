module

public import JainFirst.Floer.GraphDiscPhysicalGeometryRestriction
import all JainFirst.Floer.GraphDiscPhysicalGeometry
import all JainFirst.Floer.GraphDiscPhysicalGeometryRestriction

/-!
# Physical endpoint clauses on the original retained section

The original disc class uses its literal support set, while a brane
presentation describes that same set as the range of its embedding.
The three physical clauses do not depend on choosing either expression
for the support. This predicate keeps the supplied section unchanged;
the final endpoint acceptance separately proves the support equality.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- Exactly the three original physical endpoint clauses, on the
supplied section with its original literal support. -/
structure GraphDiscEndpointGeometry {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M} {support : Set M}
    (brane : BraneData I M) (d : GraphDiscSection (p := p) P J centre support) : Prop where
  boundary_tangent : ∀ x ∈ d.core, ∀ w ∈ discBoundary, ∀ v,
    d.frame x w v ∈ P w ↔ brane.TangentAt (d.map x w) v
  state_variation : ∀ x ∈ d.core, ∀ (ξ : ℂ → E) (v : W(P)),
    ContDiffOn ℝ ∞ ξ closedDisc →
    (v.val : ℂ → E × E × E) =ᵐ[μ] jet ξ →
    ∀ z ∈ closedDisc,
      HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ d.map (x + t • v) z) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.frame x z).symm (ξ z)))
  frame_bounds : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ d.U, ∀ z ∈ closedDisc, ∀ v,
    ‖d.frame x z v‖ ≤ C * ‖tangentSpaceCastModel I (d.map x z) v‖ ∧
      ‖tangentSpaceCastModel I (d.map x z) v‖ ≤ C * ‖d.frame x z v‖

/-- The earlier physical certificate implies exactly the same clauses. -/
theorem GraphDiscPhysicalGeometry.toEndpointGeometry {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M}
    {brane : BraneData I M}
    {d : GraphDiscSection (p := p) P J centre brane.support}
    (h : GraphDiscPhysicalGeometry brane d) : GraphDiscEndpointGeometry brane d :=
  ⟨h.boundary_tangent, h.state_variation, h.frame_bounds⟩

/-- With the range presentation of the support, the original certificate
is recovered without changing any map, frame, state or neighbourhood. -/
theorem GraphDiscEndpointGeometry.toPhysicalGeometry {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M}
    {brane : BraneData I M}
    {d : GraphDiscSection (p := p) P J centre brane.support}
    (h : GraphDiscEndpointGeometry brane d) : GraphDiscPhysicalGeometry brane d :=
  ⟨h.boundary_tangent, h.state_variation, h.frame_bounds⟩

/-- A smaller open physical tube preserves all three clauses. -/
theorem GraphDiscEndpointGeometry.restrictOpen {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M} {support : Set M}
    {brane : BraneData I M} {d : GraphDiscSection (p := p) P J centre support}
    (h : GraphDiscEndpointGeometry brane d)
    (V : Set W(P)) (hV : IsOpen V) (h0 : 0 ∈ V) (hVU : V ⊆ d.U) :
    GraphDiscEndpointGeometry brane (d.restrictOpen V hV h0 hVU) := by
  refine ⟨fun x hx ↦ h.boundary_tangent x hx.2,
    fun x hx ↦ h.state_variation x hx.2, ?_⟩
  obtain ⟨C, hC, hbound⟩ := h.frame_bounds
  exact ⟨C, hC, fun x hx ↦ hbound x (hVU hx)⟩

/-- Restrict the same marked section and its original quotient chart
while retaining the physical certificate. -/
theorem GraphDiscEndpointGeometry.restrictNativeMarkedOpen
    {P : ℂ → Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
    {support : Set M} {B : DiscClass support} {u : MarkedDisc (L := support) J 1 B}
    {k : ℤ} {brane : BraneData I M}
    {d : GraphDiscNativeMarkedSection (p := p) P J u k}
    (h : GraphDiscEndpointGeometry brane d.toGraphDiscSection)
    (V : Set W(P)) (hV : IsOpen V) (h0 : 0 ∈ V) (hVU : V ⊆ d.U) :
    GraphDiscEndpointGeometry brane (d.restrictOpen V hV h0 hVU).toGraphDiscSection := by
  refine ⟨fun x hx ↦ h.boundary_tangent x hx.2,
    fun x hx ↦ h.state_variation x hx.2, ?_⟩
  obtain ⟨C, hC, hbound⟩ := h.frame_bounds
  exact ⟨C, hC, fun x hx ↦ hbound x (hVU hx)⟩

end JainFirst.NativeInterface.V2
