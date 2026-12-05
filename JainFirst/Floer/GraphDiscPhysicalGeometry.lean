module

public import JainFirst.Floer.GraphConstantDiscMarkedSection
public import JainFirst.NativeInterface.V2.Data
import all JainFirst.Floer.GraphDiscSection
import all JainFirst.Floer.GraphConstantDiscMarkedSection

/-!
# Physical geometry of one retained graph-disc section

The boundary tangent, represented state derivative, and two-sided frame
bound belong to the same nonlinear section on the original brane.  These
are precisely the three geometric clauses of a disc endpoint that are
not fields of `GraphDiscSection`; they neither assert evaluation rank
nor replace the marked quotient chart.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- The exact physical geometry of a supplied section and the original
brane presentation.  No new map, frame, core or neighbourhood is chosen. -/
structure GraphDiscPhysicalGeometry {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M}
    (brane : BraneData I M) (d : GraphDiscSection (p := p) P J centre brane.support) : Prop where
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

/-- Restrict the original section to an open neighbourhood while keeping
its nonlinear physical map, frame and residual literally unchanged. -/
def GraphDiscSection.restrictOpen {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M} {support : Set M}
    (d : GraphDiscSection (p := p) P J centre support)
    (V : Set W(P)) (hV : IsOpen V) (h0 : 0 ∈ V) (hVU : V ⊆ d.U) :
    GraphDiscSection (p := p) P J centre support := by
  refine {
    U := V, core := V ∩ d.core, map := d.map, frame := d.frame, residual := d.residual,
    open_U := hV, zero_core := ⟨h0, d.zero_core⟩, core_subset := inter_subset_left,
    core_dense := fun _ h ↦ hV.inter_closure ⟨h, d.core_dense (hVU h)⟩,
    map_zero := d.map_zero, tube := ?_,
    boundary := fun x hx ↦ d.boundary x (hVU hx),
    core_smooth := fun x hx ↦ d.core_smooth x hx.2,
    residual_smooth := d.residual_smooth.mono hVU,
    residual_zero := d.residual_zero,
    residual_physical := fun x hx ↦ d.residual_physical x hx.2 }
  obtain ⟨R, T, r, hr, hR, hCore, hT, hMap, hInj⟩ := d.tube
  refine ⟨R, T, r, hr, hR, fun x hx ↦ hCore x hx.2, hT.mono ?_,
    fun x hx ↦ hMap x (hVU hx), fun x hx ↦ hInj x (hVU hx)⟩
  rintro z ⟨⟨x, hx, hp⟩, hz, hv⟩
  exact ⟨⟨x, hVU hx, hp⟩, hz, hv⟩

/-- Shrinking preserves every physical clause on the same map and frame. -/
theorem GraphDiscPhysicalGeometry.restrictOpen {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M}
    {brane : BraneData I M} {d : GraphDiscSection (p := p) P J centre brane.support}
    (h : GraphDiscPhysicalGeometry brane d)
    (V : Set W(P)) (hV : IsOpen V) (h0 : 0 ∈ V) (hVU : V ⊆ d.U) :
    GraphDiscPhysicalGeometry brane (d.restrictOpen V hV h0 hVU) := by
  refine ⟨fun x hx ↦ h.boundary_tangent x hx.2,
    fun x hx ↦ h.state_variation x hx.2, ?_⟩
  obtain ⟨C, hC, hbound⟩ := h.frame_bounds
  exact ⟨C, hC, fun x hx ↦ hbound x (hVU hx)⟩

/-- The existing regular-section restriction retains the identical
physical certificate; its derivative and Fredholm data remain those
of the original regular section. -/
theorem GraphDiscPhysicalGeometry.restrictRegularOpen {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M}
    {brane : BraneData I M} {k : ℤ}
    {d : GraphDiscRegularSection (p := p) P J centre brane.support k}
    (h : GraphDiscPhysicalGeometry brane d.toGraphDiscSection)
    (V : Set W(P)) (hV : IsOpen V) (h0 : 0 ∈ V) (hVU : V ⊆ d.U) :
    GraphDiscPhysicalGeometry brane
      (d.restrictOpen V hV h0 hVU).toGraphDiscSection := by
  refine ⟨fun x hx ↦ h.boundary_tangent x hx.2,
    fun x hx ↦ h.state_variation x hx.2, ?_⟩
  obtain ⟨C, hC, hbound⟩ := h.frame_bounds
  exact ⟨C, hC, fun x hx ↦ hbound x (hVU hx)⟩

end JainFirst.NativeInterface.V2
