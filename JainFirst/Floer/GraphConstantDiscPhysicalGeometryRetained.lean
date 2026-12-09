module

public import JainFirst.Floer.GraphConstantDiscIntrinsicCoordinates
public import JainFirst.Floer.GraphConstantDiscPhysicalGeometryBoundary
public import JainFirst.Floer.GraphConstantDiscPhysicalGeometryBounds
import all JainFirst.Floer.GraphConstantDiscIntrinsicCoordinates
import all JainFirst.Floer.GraphDiscPhysicalGeometry

/-!
# All three physical clauses for the same retained constant section

The strengthened constant construction retains the adapted coordinates
of its exact map and frame.  The original smooth brane embedding supplies
boundary tangency; the original raw-jet representative supplies state
variation; the actual norm-preserving ambient inclusion supplies uniform
frame bounds after an open restriction.  No second section is selected.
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

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Every represented state line of the retained constant section has
the derivative prescribed by its very same physical frame. -/
theorem GraphConstantDiscIntrinsicCoordinates.physicalVariation
    (e : E ≃L[ℝ] C) (hq : 2 < q) {P : Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {y : M} {S : Set M} {k : ℤ}
    (d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J y S k)
    (c : GraphConstantDiscIntrinsicCoordinates (F := F) e hq d)
    {x : W(P)} (hx : x ∈ d.U) (v : W(P)) {ξ : ℂ → E}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (v.val : ℂ → E × E × E) =ᵐ[μ] jet ξ) {z : ℂ} (hz : z ∈ closedDisc) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ d.map (x + t • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.frame x z).symm (ξ z))) :=
  graphConstantDisc_physicalVariation_of_chart e P hq d.toGraphDiscRegularSection.toGraphDiscSection
    c.chart c.linear y c.values c.map_eq (fun x _ z ↦ c.frame_eq x z)
    hx v hξ hraw ⟨z, hz⟩

omit [FiniteDimensional ℝ E] in
/-- The retained frame recognizes the tangent of the original brane at
every actual boundary state in the supplied neighbourhood. -/
theorem GraphConstantDiscIntrinsicCoordinates.boundaryTangent
    (e : E ≃L[ℝ] C) (hq : 2 < q) {P : Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {y : M} {k : ℤ}
    (B : BraneData I M) [B.model.Boundaryless]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J y B.support k)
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
  have hflat : c.chart.toOpenPartialHomeomorph.IsImage B.support (P.map c.linear.toLinearMap) := by
    rw [hplanes]
    exact c.flat
  have hsource : d.map x w ∈ c.chart.source := by
    have hmap : d.map x (w : ℂ) = c.chart.symm
        (c.chart y + c.linear (graphConstantDiscValue e P hq x (circleInclusion w))) :=
      c.map_eq x hx (circleInclusion w)
    exact hmap.symm ▸ c.chart.map_target (c.values x hx (circleInclusion w))
  rw [c.frame_eq x w]
  exact graphDiscChartFrame_tangentAt B hB c.chart c.linear P hflat hsource (d.boundary x hx w) v

omit [FiniteDimensional ℝ F] in
/-- The original ambient norm identity gives one smaller open source
neighbourhood with uniform bounds for the unchanged retained frame. -/
theorem GraphConstantDiscIntrinsicCoordinates.exists_frameBounds
    (e : E ≃L[ℝ] C) (hq : 2 < q) {P : Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {y : M} {S : Set M} {k : ℤ}
    (d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J y S k)
    (c : GraphConstantDiscIntrinsicCoordinates (F := F) e hq d)
    (ι : M → A) (hι : ContMDiff I 𝓘(ℝ, A) ∞ ι)
    (hnorm : ∀ (a : M) (v : TangentSpace I a),
      ‖mvfderiv I ι a v‖ = ‖tangentSpaceCastModel I a v‖) :
    ∃ U' : Set W(P), IsOpen U' ∧ 0 ∈ U' ∧ U' ⊆ d.U ∧
      ∃ B : ℝ, 0 < B ∧ ∀ x ∈ U', ∀ z ∈ closedDisc, ∀ v,
        ‖d.frame x z v‖ ≤ B * ‖tangentSpaceCastModel I (d.map x z) v‖ ∧
        ‖tangentSpaceCastModel I (d.map x z) v‖ ≤ B * ‖d.frame x z v‖ :=
  exists_graphConstantDisc_frameBounds_restriction e P hq d.toGraphDiscRegularSection.toGraphDiscSection
    c.chart c.linear y c.centre_source c.map_eq (fun x _ z ↦ c.frame_eq x z) ι hι hnorm

/-- All three physical endpoint clauses hold after an open restriction
of this one retained constant section.  The original map, frame,
residual and completed source are preserved literally. -/
theorem GraphConstantDiscIntrinsicCoordinates.exists_physicalGeometry_restriction
    (e : E ≃L[ℝ] C) (hq : 2 < q) {P : Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {y : M} {k : ℤ}
    (B : BraneData I M) [B.model.Boundaryless]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J y B.support k)
    (c : GraphConstantDiscIntrinsicCoordinates (F := F) e hq d)
    (ι : M → A) (hι : ContMDiff I 𝓘(ℝ, A) ∞ ι)
    (hnorm : ∀ (a : M) (v : TangentSpace I a),
      ‖mvfderiv I ι a v‖ = ‖tangentSpaceCastModel I a v‖) :
    ∃ (U' : Set W(P)) (hU' : IsOpen U') (h0' : 0 ∈ U') (hsub : U' ⊆ d.U),
      GraphDiscPhysicalGeometry B
        (d.toGraphDiscRegularSection.toGraphDiscSection.restrictOpen U' hU' h0' hsub) := by
  obtain ⟨U', hU', h0', hsub, C, hC, hbound⟩ := c.exists_frameBounds e hq d ι hι hnorm
  refine ⟨U', hU', h0', hsub, ?_⟩
  refine ⟨?_, ?_, C, hC, hbound⟩
  · intro x hx w hw v
    exact c.boundaryTangent e hq B hB d (hsub hx.1) ⟨w, hw⟩ v
  · intro x hx ξ v hξ hraw z hz
    exact c.physicalVariation e hq d (hsub hx.1) v hξ hraw hz

end JainFirst.NativeInterface.V2
