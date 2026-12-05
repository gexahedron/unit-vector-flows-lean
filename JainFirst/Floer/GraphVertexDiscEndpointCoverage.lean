module

public import JainFirst.Floer.GraphVertexDiscEndpointFactors
public import JainFirst.Floer.GraphVertexDiscNativeMarkedCoverage
public import JainFirst.Floer.GraphDiscBraneDimensions
import all JainFirst.Floer.GraphDiscBraneDimensions
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.GraphVertexDiscEndpointFactors
public import JainFirst.Pairwise.GraphVertexNativeEnergy
import all JainFirst.Floer.GraphVertexDiscNativeMarkedConstruction
import all JainFirst.Floer.GraphVertexDiscNativeMarked
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.Pairwise.GraphVertexNativeEnergy

/-!
# Physical endpoint coverage of the original graph-vertex fibres

The physical geometry and intrinsic evaluation remain on the same
section of the original full relative class and marked quotient point.
The full index is also read in the original intrinsic brane dimension.
-/

public noncomputable section

open Function Manifold Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance graphVertexDiscEndpointCoverageSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Every original graph-vertex Maslov-two evaluation-fibre point has a
mark-one representative and one section carrying its original quotient,
intrinsic evaluation and actual physical endpoint geometry. -/
theorem exists_graphVertexNativeFibreEndpointSection [DecidableEq E]
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (p₀ : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (JainFirst.Pairwise.mixedStageDiscMaslov G φ none) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u (3 * (Fintype.card V : ℤ) + 2),
          Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker)
            (ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)) (vertexBraneParam G φ)
            (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
            (D.linearization.comp D.normalization.slice.ker.subtypeL)) ∧
          GraphDiscEndpointGeometry (graphBranes G φ Floer.V2.Label.vertex) D.toGraphDiscSection := by
  rcases a with ⟨⟨B,hμ⟩,⟨a,ha⟩⟩
  obtain ⟨v,i,rfl⟩ :=
    (JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslovTwoClass_has_disc_iff
      G φ B hμ p₀).1 ⟨a⟩
  let u := graphVertexNativeMarkedReference G φ v i p₀
  have hquot : (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀)) = a := by
    apply (graphVertexClassEvaluationHomeomorph G φ v i p₀).injective
    rw [graphVertexClassEvaluationHomeomorph_apply, graphVertexClassEvaluationHomeomorph_apply]
    exact (graphVertexNativeMarkedReference_eval G φ v i p₀).trans ha.symm
  exact ⟨u, hquot, graphVertexNativeMarkedReference_mark G φ v i p₀,
    graphVertexDiscPlanes G φ v i p₀, exists_graphVertexDiscEndpointSection G φ hq v i p₀⟩


/-- The same original vertex-fibre endpoint in the actual brane model,
with full Fredholm index dim(L)+2 and all physical clauses retained. -/
theorem exists_graphVertexNativeFibreEndpointSection_intrinsic [DecidableEq E]
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (p₀ : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (JainFirst.Pairwise.mixedStageDiscMaslov G φ none) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        ∃ d : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u
          ((Module.finrank ℝ (graphBranes G φ Floer.V2.Label.vertex).modelSpace : ℤ) + 2),
          Nonempty (GraphDiscNativeEvaluation (X := d.normalization.slice.ker)
            (graphBranes G φ Floer.V2.Label.vertex).model
            (graphBranes G φ Floer.V2.Label.vertex).embedding
            (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
            (d.linearization.comp d.normalization.slice.ker.subtypeL)) ∧
          GraphDiscEndpointGeometry (graphBranes G φ Floer.V2.Label.vertex) d.toGraphDiscSection := by
  rw [graphDiscVertexBrane_dimension, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨u, hu, hm, planes, d, he, hg⟩ :=
    exists_graphVertexNativeFibreEndpointSection G φ hq p₀ a
  refine ⟨u, hu, hm, planes, d, ?_, hg⟩
  simpa only [graphBranes] using he

end JainFirst.NativeInterface.V2
