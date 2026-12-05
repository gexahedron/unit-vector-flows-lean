module

public import JainFirst.Floer.GraphConstantDiscEndpointRestriction
public import JainFirst.Floer.GraphConstantDiscPhysicalGeometryRetained
import all JainFirst.Floer.GraphConstantDiscEndpointRestriction
import all JainFirst.Floer.GraphConstantDiscIntrinsicCoordinates
import all JainFirst.Floer.GraphConstantDiscPhysicalGeometryRetained
import all JainFirst.Floer.GraphConstantDiscPhysicalGeometryBoundary

/-!
# Same-section physical clauses with the literal original support

The range presentation of a brane need only equal the support already
retained by the constant section. We keep that section and its adapted
coordinates, then restrict its original support chart together with the
physical neighbourhood when compact frame bounds require it.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {E C F A H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup C] [NormedSpace ℂ C]
  [CompleteSpace C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation:max "W(" P ")" =>
  RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)

omit [FiniteDimensional ℝ E] in
/-- The retained adapted frame recognizes the actual brane tangent
without replacing the section's literal support by a range expression. -/
theorem GraphConstantDiscIntrinsicCoordinates.endpointBoundaryTangent
    (e : E ≃L[ℝ] C) (hq : 2 < q) {P : Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {y : M} {S : Set M} {k : ℤ}
    (B : BraneData I M) [B.model.Boundaryless]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding) (hS : B.support = S)
    (d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J y S k)
    (c : GraphConstantDiscIntrinsicCoordinates (F := F) e hq d)
    {x : W(P)} (hx : x ∈ d.U) (w : Circle) (v : TangentSpace I (d.map x w)) :
    d.frame x w v ∈ P ↔ B.TangentAt (d.map x w) v := by
  have hplanes : (P.map c.linear.toLinearMap : Set (F × F)) = {v | v.2 = 0} := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (c.horizontal a).2 ha
    · intro hv
      refine ⟨c.linear.symm v, (c.horizontal _).1 ?_, c.linear.apply_symm_apply v⟩
      rwa [c.linear.apply_symm_apply]
  have hflat : c.chart.toOpenPartialHomeomorph.IsImage B.support
      (P.map c.linear.toLinearMap) := by
    rw [hplanes, hS]
    exact c.flat
  have hsource : d.map x w ∈ c.chart.source := by
    have hmap : d.map x (w : ℂ) = c.chart.symm
        (c.chart y + c.linear (graphConstantDiscValue e P hq x (circleInclusion w))) :=
      c.map_eq x hx (circleInclusion w)
    exact hmap.symm ▸ c.chart.map_target (c.values x hx (circleInclusion w))
  have hboundary : d.map x w ∈ B.support := by
    rw [hS]
    exact d.boundary x hx w
  rw [c.frame_eq x w]
  exact graphDiscChartFrame_tangentAt B hB c.chart c.linear P hflat hsource hboundary v

/-- The original ambient norm identity supplies all three endpoint
clauses after restricting this very same marked constant section. -/
theorem GraphConstantDiscIntrinsicCoordinates.exists_endpointGeometry_restriction
    (e : E ≃L[ℝ] C) (hq : 2 < q) {P : Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {y : M} {S : Set M} {k : ℤ}
    (B : BraneData I M) [B.model.Boundaryless]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding) (hS : B.support = S)
    (d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J y S k)
    (c : GraphConstantDiscIntrinsicCoordinates (F := F) e hq d)
    (ι : M → A) (hι : ContMDiff I 𝓘(ℝ, A) ∞ ι)
    (hnorm : ∀ (a : M) (v : TangentSpace I a),
      ‖mvfderiv I ι a v‖ = ‖tangentSpaceCastModel I a v‖) :
    ∃ (U' : Set W(P)) (hU' : IsOpen U') (h0' : 0 ∈ U') (hsub : U' ⊆ d.U),
      GraphDiscEndpointGeometry B
        (d.restrictOpen U' hU' h0' hsub).toGraphDiscRegularSection.toGraphDiscSection := by
  obtain ⟨U', hU', h0', hsub, C, hC, hbound⟩ := c.exists_frameBounds e hq d ι hι hnorm
  refine ⟨U', hU', h0', hsub, ?_⟩
  refine ⟨?_, ?_, C, hC, hbound⟩
  · intro x hx w hw v
    exact c.endpointBoundaryTangent e hq B hB hS d (hsub hx.1) ⟨w, hw⟩ v
  · intro x hx ξ v hξ hraw z hz
    exact c.physicalVariation e hq d (hsub hx.1) v hξ hraw hz

end JainFirst.NativeInterface.V2
