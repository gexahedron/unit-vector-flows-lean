module

public import JainFirst.Floer.GraphDiscEndpointGeometry
public import JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationActive
import all JainFirst.Floer.GraphDiscEndpointGeometry
import all JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationActive
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Native.TrineDiscEvaluationHomeomorph

/-!
# Physical geometry of the retained active trine section

The off-shell chart is chosen once. Its actual boundary frame, represented
state derivative and uniform two-sided bounds pass to the very section
retained by the marked quotient and intrinsic evaluation construction.
No second endpoint chart or unrelated physical section is selected.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

local instance graphActiveDiscEndpointGeometrySubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "T" => RoundTrineAmbientModel
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

private theorem graphActiveTrineEndpointClauses_of_chart (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (d : RoundTrineDiscOffShellChart hq i g)
    (m : RoundTrineDiscAmbientGraph (q := q) i → ℂ → TrineProduct)
    (frame : ∀ x z, TangentSpace triangleModel (m x z) ≃L[ℝ] T)
    (hm : m = d.map) (hf : HEq frame d.frame) :
    (∀ x ∈ d.U, ∀ w ∈ discBoundary, ∀ v,
      frame x w v ∈ roundTrineAmbientPlanes i w ↔
        roundTrineEndpointBrane.TangentAt (m x w) v) ∧
    (∀ x ∈ d.U, ∀ (ξ : ℂ → T) (v : RoundTrineDiscAmbientGraph (q := q) i),
      ContDiffOn ℝ ∞ ξ closedDisc →
      (v.val : ℂ → T × T × T) =ᵐ[μ] surfaceJet compactDiscNorm closedDisc ξ →
      ∀ z ∈ closedDisc,
        HasMFDerivAt 𝓘(ℝ) triangleModel (fun t : ℝ ↦ m (x + t • v) z) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame x z).symm (ξ z)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x ∈ d.U, ∀ z ∈ closedDisc, ∀ v,
      ‖frame x z v‖ ≤ C * ‖tangentSpaceCastModel triangleModel (m x z) v‖ ∧
        ‖tangentSpaceCastModel triangleModel (m x z) v‖ ≤ C * ‖frame x z v‖) := by
  subst m
  have hframe : frame = d.frame := eq_of_heq hf
  subst frame
  refine ⟨?_, d.frame_variation, d.frame_bounds⟩
  intro x hx w hw v
  let w' : Circle := ⟨w, hw⟩
  obtain ⟨hp, hframe⟩ := d.frame_tangent x hx w'
  exact (hframe v).trans (roundTrineEndpointBrane_tangent ⟨d.map x w, hp⟩ v)

/-- Physical endpoint geometry belongs to every retained section with
this exact off-shell map and frame on a smaller tube. The original brane
presentation, rather than only its support, supplies the tangent clause. -/
theorem graphActiveTrineEndpointGeometry_of_chart (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (d : RoundTrineDiscOffShellChart hq i g)
    {centre : ℂ → TrineProduct} {support : Set TrineProduct}
    (D : GraphDiscSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure centre support)
    (hm : D.map = d.map) (hf : HEq D.frame d.frame) (hDU : D.U ⊆ d.U) :
    GraphDiscEndpointGeometry roundTrineEndpointBrane D := by
  obtain ⟨hb, hv, C, hC, hbound⟩ :=
    graphActiveTrineEndpointClauses_of_chart hq i g d D.map D.frame hm hf
  exact ⟨fun x hx ↦ hb x (hDU (D.core_subset hx)),
    fun x hx ↦ hv x (hDU (D.core_subset hx)),
    ⟨C, hC, fun x hx ↦ hbound x (hDU hx)⟩⟩

/-- The marked quotient, the intrinsic evaluation onto its sliced kernel
and all three physical clauses use one selected original trine section.
The explicit identities retain the original off-shell chart for subsequent
product and transport constructions. -/
theorem exists_graphActiveTrineIntrinsicEndpointSection_of_chart (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (d : RoundTrineDiscOffShellChart hq i g) :
    ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (triangleRotatedReference i g) 5,
      D.map = d.map ∧ HEq D.frame d.frame ∧ D.U ⊆ d.U ∧
      D.residual = roundTrineDiscAmbientResidual hq i d.e ∧
      D.linearization = roundTrineAmbientResidualL i ∧
      D.normalization.slice = roundTrineDiscAmbientSlice hq i ∧
      Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker) Iₜ
        (fun a : TrineLevel ↦ a.val) (Subtype.val ⁻¹' D.U)
        (fun x z ↦ D.map x.val z)
        (D.linearization.comp D.normalization.slice.ker.subtypeL)) ∧
      GraphDiscEndpointGeometry roundTrineEndpointBrane D.toGraphDiscSection := by
  obtain ⟨D, hm, hf, hDU, hr, hA, hσ, he⟩ :=
    exists_graphActiveTrineIntrinsicSection_of_chart hq i g d
  exact ⟨D, hm, hf, hDU, hr, hA, hσ, he,
    graphActiveTrineEndpointGeometry_of_chart hq i g d D.toGraphDiscSection hm hf hDU⟩

/-- Every active original trine branch has one retained native marked
section carrying its actual intrinsic evaluation and endpoint geometry. -/
theorem exists_graphActiveTrineIntrinsicEndpointSection (hq : 2 < q)
    (i : Fin 3) (a : TrineLevel) :
    ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (triangleClassMarkedSection i a) 5,
      Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker) Iₜ
        (fun b : TrineLevel ↦ b.val) (Subtype.val ⁻¹' D.U)
        (fun x z ↦ D.map x.val z)
        (D.linearization.comp D.normalization.slice.ker.subtypeL)) ∧
      GraphDiscEndpointGeometry roundTrineEndpointBrane D.toGraphDiscSection := by
  obtain ⟨d⟩ := exists_roundTrineDiscOffShellChart hq i (trineEvaluationRotation i a)
  obtain ⟨D, _, _, _, _, _, _, he, hg⟩ :=
    exists_graphActiveTrineIntrinsicEndpointSection_of_chart hq i (trineEvaluationRotation i a) d
  exact ⟨D, he, hg⟩

end JainFirst.NativeInterface.V2
