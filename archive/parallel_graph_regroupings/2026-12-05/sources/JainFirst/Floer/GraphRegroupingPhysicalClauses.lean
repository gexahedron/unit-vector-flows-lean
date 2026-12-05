module

public import JainFirst.Floer.GraphDiscPhysicalGeometry
import all JainFirst.Floer.GraphDiscPhysicalGeometry

/-! The exact three physical endpoint clauses on the SAME original
section, without requiring the support to be spelled definitionally as
the range of one particular original brane presentation. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- The three physical clauses, independent of how the section's
support set is spelled. This keeps original sections unchanged when an
actual brane presentation has only a PROVED support equality. -/
structure GraphRegroupingPhysicalClauses {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M} {support : Set M}
    (brane : BraneData I M) (d : GraphDiscSection (p := p) P J centre support) : Prop where
  boundary_tangent : ∀ x ∈ d.core, ∀ w ∈ discBoundary, ∀ v,
    d.frame x w v ∈ P w ↔ brane.TangentAt (d.map x w) v
  state_variation : ∀ x ∈ d.core, ∀ (ξ : ℂ → E) (v : W(P)),
    ContDiffOn ℝ ∞ ξ closedDisc →
    (v.val : ℂ → E × E × E) =ᵐ[μ] jet ξ → ∀ z ∈ closedDisc,
      HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ d.map (x + t • v) z) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.frame x z).symm (ξ z)))
  frame_bounds : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ d.U, ∀ z ∈ closedDisc, ∀ v,
    ‖d.frame x z v‖ ≤ C * ‖tangentSpaceCastModel I (d.map x z) v‖ ∧
      ‖tangentSpaceCastModel I (d.map x z) v‖ ≤ C * ‖d.frame x z v‖

theorem GraphRegroupingPhysicalClauses.ofCanonical {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M}
    {brane : BraneData I M} {d : GraphDiscSection (p := p) P J centre brane.support}
    (h : GraphDiscPhysicalGeometry brane d) : GraphRegroupingPhysicalClauses brane d :=
  ⟨h.boundary_tangent,h.state_variation,h.frame_bounds⟩

theorem GraphRegroupingPhysicalClauses.toCanonical {P : ℂ → Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M}
    {brane : BraneData I M} {d : GraphDiscSection (p := p) P J centre brane.support}
    (h : GraphRegroupingPhysicalClauses brane d) : GraphDiscPhysicalGeometry brane d :=
  ⟨h.boundary_tangent,h.state_variation,h.frame_bounds⟩

end JainFirst.NativeInterface.V2
