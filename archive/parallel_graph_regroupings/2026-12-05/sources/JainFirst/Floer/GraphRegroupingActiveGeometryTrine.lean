module

public import JainFirst.Floer.GraphActiveDiscPhysicalOrbit
public import JainFirst.Floer.GraphRegroupingPhysicalClauses
public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance
public import JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationActive
import all JainFirst.Floer.GraphActiveDiscPhysicalOrbit
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationActive
import all JainFirst.Native.TrineDiscEvaluationHomeomorph

/-!
# Physical geometry retained by the active trine section

The off-shell chart is an explicit input to the constructor.  Its map,
frame, residual, full derivative and marked normalization are retained
together with its actual original-brane tangent, variation and frame
bounds.  No physical certificate for a newly chosen section is assumed.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
  JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

open JainFirst.NativeInterface.V2 (trineEvaluationRotation)

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance graphRegroupingActiveTrineSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

/-- The retained brane is the original embedded trine presentation. -/
theorem graphRegroupingTrineEndpointBrane_support :
    roundTrineEndpointBrane.support = triangle := by
  ext p
  change (∃ y : TrineLevel, y.val = p) ↔ p ∈ triangle
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hp
    exact ⟨⟨p, hp⟩, rfl⟩

/-- Its actual tangent is the range of its original inclusion derivative. -/
theorem graphRegroupingTrineEndpointBrane_tangentAt
    (p : TrineLevel) (v : TangentSpace triangleModel p.val) :
    v ∈ (mfderiv Iₜ triangleModel (Subtype.val : TrineLevel → TrineProduct) p).range ↔
      roundTrineEndpointBrane.TangentAt p.val v := by
  constructor
  · intro hv
    exact ⟨p, rfl, ⟨v, hv, rfl⟩⟩
  · rintro ⟨y, hy, w, hw, he⟩
    have H : y = p := Subtype.ext hy
    subst y
    change w = v at he
    rwa [← he]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The active section constructed from this exact off-shell chart. -/
def graphRegroupingActiveTrineSlicedSection (hq : 2 < q) (i : Fin 3) (a : TrineLevel)
    (d : RoundTrineDiscOffShellChart hq i (trineEvaluationRotation i a)) :
    GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (fun z ↦ (triangleClassMarkedSection i a).map.val z)
      triangle 5 :=
  graphActiveTrinePhysicalSlicedSectionOfChart hq i (trineEvaluationRotation i a) d

/-- All three physical clauses belong to that same constructed section. -/
theorem graphRegroupingActiveTrineSlicedSection_geometry
    (hq : 2 < q) (i : Fin 3) (a : TrineLevel)
    (d : RoundTrineDiscOffShellChart hq i (trineEvaluationRotation i a)) :
    GraphRegroupingPhysicalClauses roundTrineEndpointBrane
      (graphRegroupingActiveTrineSlicedSection hq i a d).toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx z hz v
    change x ∈ d.core at hx
    obtain ⟨hp, ht⟩ := d.frame_tangent x (d.core_subset hx) ⟨z, hz⟩
    exact (ht v).trans (graphRegroupingTrineEndpointBrane_tangentAt ⟨d.map x z, hp⟩ v)
  · intro x hx ξ v hξ hraw z hz
    change x ∈ d.core at hx
    exact d.frame_variation x (d.core_subset hx) ξ v hξ hraw z hz
  · exact d.frame_bounds

/-- Every original active branch admits one section with its full geometry. -/
theorem exists_graphRegroupingActiveTrineSlicedSection_geometry
    (hq : 2 < q) (i : Fin 3) (a : TrineLevel) :
    ∃ d : GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (fun z ↦ (triangleClassMarkedSection i a).map.val z)
      triangle 5,
      GraphRegroupingPhysicalClauses roundTrineEndpointBrane
        d.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
  obtain ⟨d⟩ := exists_roundTrineDiscOffShellChart hq i (trineEvaluationRotation i a)
  exact ⟨graphRegroupingActiveTrineSlicedSection hq i a d,
    graphRegroupingActiveTrineSlicedSection_geometry hq i a d⟩

/-- Legitimate retained-map/frame/domain readouts transfer all physical
clauses from this exact off-shell chart to its original marked section. -/
theorem graphRegroupingActiveTrine_geometry_of_retained
    (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (d : RoundTrineDiscOffShellChart hq i g)
    {β : DiscClass triangle} {u : MarkedDisc triangleProductStructure 1 β} {k : ℤ}
    (D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure u k)
    (hmap : D.map = d.map) (hframe : HEq D.frame d.frame) (hU : D.U ⊆ d.U) :
    GraphRegroupingPhysicalClauses roundTrineEndpointBrane
      D.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
  have hf : D.frame = d.frame := eq_of_heq hframe
  refine ⟨?_, ?_, ?_⟩
  · intro x hx z hz v
    obtain ⟨hp, ht⟩ := d.frame_tangent x (hU (D.core_subset hx)) ⟨z, hz⟩
    change D.frame x z v ∈ roundTrineAmbientPlanes i z ↔
      roundTrineEndpointBrane.TangentAt (D.map x z) v
    have hm := congrFun (congrFun hmap x) z
    have hfr := congrFun (congrFun hf x) z
    rw [hfr, hm]
    exact (ht v).trans (graphRegroupingTrineEndpointBrane_tangentAt ⟨d.map x z, hp⟩ v)
  · intro x hx ξ v hξ hraw z hz
    have hm : (fun t : ℝ ↦ D.map (x + t • v) z) =
        (fun t : ℝ ↦ d.map (x + t • v) z) := by
      funext t
      exact congrFun (congrFun hmap (x + t • v)) z
    have hfr := congrFun (congrFun hf x) z
    change HasMFDerivAt 𝓘(ℝ) triangleModel (fun t : ℝ ↦ D.map (x + t • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((D.frame x z).symm (ξ z) : RoundTrineAmbientModel) :
        ℝ →L[ℝ] RoundTrineAmbientModel)
    rw [hm, hfr]
    exact d.frame_variation x (hU (D.core_subset hx)) ξ v hξ hraw z hz
  · obtain ⟨C, hC, hbound⟩ := d.frame_bounds
    refine ⟨C, hC, fun x hx z hz v ↦ ?_⟩
    change ‖D.frame x z v‖ ≤ C * ‖tangentSpaceCastModel triangleModel (D.map x z) v‖ ∧
      ‖tangentSpaceCastModel triangleModel (D.map x z) v‖ ≤ C * ‖D.frame x z v‖
    have hm := congrFun (congrFun hmap x) z
    have hfr := congrFun (congrFun hf x) z
    rw [hfr, hm]
    exact hbound x (hU hx) z hz v

/-- The SAME actual original active marked section retains its geometry
and its intrinsic evaluation onto its own sliced physical kernel. -/
theorem exists_graphRegroupingActiveTrineIntrinsicSection_geometry
    (hq : 2 < q) (i : Fin 3) (a : TrineLevel) :
    ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (triangleClassMarkedSection i a) 5,
      GraphRegroupingPhysicalClauses roundTrineEndpointBrane
        D.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection ∧
      Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker)
        roundTrineEndpointBrane.model roundTrineEndpointBrane.embedding
        (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
        (D.linearization.comp D.normalization.slice.ker.subtypeL)) := by
  let g := trineEvaluationRotation i a
  obtain ⟨d⟩ := exists_roundTrineDiscOffShellChart hq i g
  obtain ⟨D, hm, hf, hU, _, _, _, he⟩ :=
    exists_graphActiveTrineIntrinsicSection_of_chart hq i g d
  exact ⟨D, graphRegroupingActiveTrine_geometry_of_retained hq i g d D hm hf hU, he⟩

end JainFirst.NativeInterface.V2
