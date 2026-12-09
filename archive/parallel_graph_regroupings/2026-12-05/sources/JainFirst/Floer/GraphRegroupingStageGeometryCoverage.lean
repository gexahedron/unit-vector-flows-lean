module

public import JainFirst.Floer.GraphRegroupingStageGeometryConstruction
public import JainFirst.Floer.GraphStageDiscNativeMarkedCoverage
public import JainFirst.Floer.GraphStageDiscNativeMarkedConstruction
public import JainFirst.Pairwise.GraphStageNativeFibre
import all JainFirst.Floer.GraphStageDiscNativeMarkedConstruction
import all JainFirst.Floer.GraphStageDiscNativeMarked
import all JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Floer.GraphStageDiscActiveMarkedReference
import all JainFirst.Floer.GraphStageDiscProjection
import all JainFirst.Pairwise.GraphStageNativeFibre

/-!
# Every original stage fibre has geometry, quotient and intrinsic evaluation

The constructed section retains the original full integral class,
original marked conformal quotient point and original boundary evaluation.
The literal intrinsic chart evaluation has a derivative surjective on the
same retained sliced kernel. All active and inactive factors are constructed
internally, without an analytic rank premise.
-/

public noncomputable section

open Function Manifold Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance graphRegroupingStageGeometryCoverageSliceNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Every original native mixed-stage Maslov-two evaluation-fibre point
has one actual physical section whose retained marked source slice
charts its original full-class conformal quotient. The same record
retains actual full and sliced regularity, both physical source orbits,
and the genuine intrinsic marked-evaluation derivative surjective on its sliced kernel.
The exact same section additionally retains all three physical clauses for
its original nativeStageBrane; no desired whole geometry is a premise. -/
theorem exists_graphRegroupingStageNativeFibreGeometrySection {V : Type} [Fintype V]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (s : Finset E) (p₀ : edgeStage s)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u (2 * (Fintype.card E : ℤ) + 2),
          GraphRegroupingPhysicalClauses (nativeStageBrane s)
            D.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection ∧
          Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker)
            (nativeStageModel s) (nativeStageParam s)
            (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
            (D.linearization.comp D.normalization.slice.ker.subtypeL)) := by
  rcases a with ⟨⟨B,hμ⟩,⟨a,ha⟩⟩
  obtain ⟨e,he,b,k,rfl⟩ :=
    (NativeGraphStage.maslovTwoClass_has_disc_iff G φ s B hμ p₀).1 ⟨a⟩
  let u := graphStageNativeMarkedReference s e he b k p₀
  have hquot : (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀)) = a := by
    apply (graphStageClassEvaluationHomeomorph s e he b k p₀).injective
    rw [graphStageClassEvaluationHomeomorph_apply, graphStageClassEvaluationHomeomorph_apply]
    exact (graphStageNativeMarkedReference_eval s e he b k p₀).trans ha.symm
  exact ⟨u, hquot, graphStageNativeMarkedReference_mark s e he b k p₀,
    graphStageDiscPlanes s e b p₀, exists_graphRegroupingStageGeometrySection hq s e he b k p₀⟩

end JainFirst.NativeInterface.V2
