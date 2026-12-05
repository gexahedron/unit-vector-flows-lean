module

public import JainFirst.Floer.GraphConstantDiscEndpointCoordinates
public import JainFirst.Floer.GraphConstantDiscEndpointBranes
public import JainFirst.Floer.GraphConstantDiscIntrinsicRound
public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Floer.GraphConstantDiscEndpointRestriction
import all JainFirst.Floer.GraphConstantDiscEndpointBranes
import all JainFirst.Floer.GraphConstantDiscIntrinsicRound
import all JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Pairwise.TrineArcFrameBounds

/-!
# Actual inactive round endpoints on one retained section

For every original trine or antidiagonal point, one constant section
carries its original support chart, its actual intrinsic evaluation
with onto kernel derivative, and all three physical endpoint clauses.
Smooth embeddedness and the native ambient norm identity are proved
for the concrete branes; they are not new inputs to these constructors.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open JainFirst.Pairwise.TrineAmbient
  (trineInclusion trineInclusion_contMDiff norm_mvfderiv_trineInclusion)
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- One actual inactive trine endpoint, with physical geometry and
genuine intrinsic evaluation on the same retained constant section. -/
theorem exists_graphConstantTrineDiscEndpointSection (hq : 2 < q) (p : TrineLevel) :
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞))
      (graphConstantTrinePlanes p 0) triangleProductStructure p.val triangle 3,
      Nonempty (GraphDiscNativeEvaluation Iₜ (Subtype.val : TrineLevel → TrineProduct)
        d.U d.map d.linearization) ∧
      GraphDiscEndpointGeometry roundTrineEndpointBrane
        d.toGraphDiscRegularSection.toGraphDiscSection := by
  let : roundTrineEndpointBrane.model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ, Fin 3 → ℝ)).Boundaryless)
  obtain ⟨d, ⟨c⟩, ⟨eval⟩⟩ := exists_graphConstantTrineDiscIntrinsicSection hq p
  have hB : IsSmoothEmbedding roundTrineEndpointBrane.model triangleModel ∞
      roundTrineEndpointBrane.embedding := isLagrangianEmbedding_trineLevel.isSmoothEmbedding
  obtain ⟨U', hU', h0', hsub, hgeom⟩ := c.exists_endpointGeometry_restriction
    (graphConstantDiscIntrinsicScalarEquiv.prodCongr
      (graphConstantDiscIntrinsicScalarEquiv.prodCongr graphConstantDiscIntrinsicScalarEquiv))
    hq roundTrineEndpointBrane hB roundTrineEndpointBrane_support d
    trineInclusion trineInclusion_contMDiff norm_mvfderiv_trineInclusion
  exact ⟨d.restrictOpen U' hU' h0' hsub, ⟨eval.restrictBase U' hU' h0'⟩, hgeom⟩

/-- One actual inactive antidiagonal endpoint, with its sphere chart,
intrinsic onto derivative and physical geometry on the same section. -/
theorem exists_graphConstantAntidiagonalDiscEndpointSection (hq : 2 < q) (p : UnitSphere) :
    ∃ d : GraphConstantDiscMarkedSection (I := I₂) (p := (q : ℝ≥0∞))
      (graphConstantAntidiagonalPlanes p 0)
      (discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure)
      (p, -p) {x | x.2 = -x.1} 2,
      Nonempty (GraphDiscNativeEvaluation (𝓡 2) (fun x : UnitSphere ↦ (x, -x))
        d.U d.map d.linearization) ∧
      GraphDiscEndpointGeometry graphConstantDiscEndpointAntidiagonalBrane
        d.toGraphDiscRegularSection.toGraphDiscSection := by
  let : graphConstantDiscEndpointAntidiagonalBrane.model.Boundaryless :=
    inferInstanceAs ((𝓡 2).Boundaryless)
  obtain ⟨d, ⟨c⟩, ⟨eval⟩⟩ := exists_graphConstantAntidiagonalDiscIntrinsicSection hq p
  obtain ⟨U', hU', h0', hsub, hgeom⟩ := c.exists_endpointGeometry_restriction
    (graphConstantDiscIntrinsicScalarEquiv.prodCongr graphConstantDiscIntrinsicScalarEquiv)
    hq graphConstantDiscEndpointAntidiagonalBrane
    graphConstantDiscEndpointAntidiagonalBrane_isSmoothEmbedding
    graphConstantDiscEndpointAntidiagonalBrane_support d
    graphConstantDiscEndpointPairInclusion graphConstantDiscEndpointPairInclusion_contMDiff
    norm_mvfderiv_graphConstantDiscEndpointPairInclusion
  exact ⟨d.restrictOpen U' hU' h0' hsub, ⟨eval.restrictBase U' hU' h0'⟩, hgeom⟩

end JainFirst.NativeInterface.V2
