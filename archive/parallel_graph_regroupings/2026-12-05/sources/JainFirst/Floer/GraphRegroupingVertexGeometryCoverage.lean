module

public import JainFirst.Floer.GraphRegroupingVertexGeometryConstruction
public import JainFirst.Floer.GraphVertexDiscNativeMarkedCoverage
import all JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationConstruction
public import JainFirst.Pairwise.GraphVertexNativeEnergy
import all JainFirst.Floer.GraphVertexDiscNativeMarkedConstruction
import all JainFirst.Floer.GraphVertexDiscNativeMarked
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.Pairwise.GraphVertexNativeEnergy

/-!
# Intrinsic evaluation on every original graph-vertex Maslov-two fibre

The constructed section is attached to the original full relative
class, original marked quotient point, and original boundary evaluation.
No class or evaluation fibre is replaced by a newly defined one.
-/

public noncomputable section

open Function Manifold Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance graphRegroupingVertexGeometryCoverageSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Every original graph-vertex Maslov-two evaluation-fibre point has a
mark-one representative and one physical section with its native quotient
chart and intrinsic evaluation onto the same actual sliced kernel. -/
theorem exists_graphRegroupingVertexNativeFibreGeometrySection [DecidableEq E]
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (p₀ : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (JainFirst.Pairwise.mixedStageDiscMaslov G φ none) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u (3 * (Fintype.card V : ℤ) + 2),
          GraphRegroupingPhysicalClauses (graphBranes G φ Floer.V2.Label.vertex)
            D.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection ∧
          Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker)
            (ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)) (vertexBraneParam G φ)
            (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
            (D.linearization.comp D.normalization.slice.ker.subtypeL)) := by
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
    graphVertexDiscPlanes G φ v i p₀, exists_graphRegroupingVertexGeometrySection G φ hq v i p₀⟩

end JainFirst.NativeInterface.V2
