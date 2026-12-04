module

public import JainFirst.Floer.GraphStageDiscNativeMarkedConstruction
public import JainFirst.Pairwise.GraphStageNativeFibre
import all JainFirst.Floer.GraphStageDiscNativeMarkedConstruction
import all JainFirst.Floer.GraphStageDiscNativeMarked
import all JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Floer.GraphStageDiscActiveMarkedReference
import all JainFirst.Floer.GraphStageDiscProjection
import all JainFirst.Pairwise.GraphStageNativeFibre

/-!
# Every original mixed-stage Maslov-two fibre has its native marked chart

The constructed section retains the original full integral class,
original marked conformal quotient point and original boundary evaluation.
All active and inactive edge factors are supplied by their actual
constructed sections, without an endpoint-acceptance hypothesis.
-/

public noncomputable section

open Function Manifold Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The selected original full-stage representative evaluates at the
same prescribed original stage boundary point. -/
theorem graphStageNativeMarkedReference_eval (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    DiscModuli.eval 0 (Quotient.mk _ (graphStageNativeMarkedReference s e he b k p₀)) = p₀ := by
  rw [graphStageNativeMarkedProduct_eval]
  apply (graphStageNativeBoundaryHomeomorph s).injective
  funext j
  by_cases hj : j = e
  · subst j
    rw [graphStageNativeMarkedPoint_active, graphStageNativeActiveEvaluation_apply,
      graphStageActiveMarkedReference_eval]
    apply Subtype.ext
    rw [graphStageNativeSingleEdgeBoundaryHomeomorph_val, graphStageNativeBoundaryHomeomorph_val]
    rfl
  · exact graphStageNativeMarkedPoint_inactive s e he b k p₀ _ _ ⟨j,hj⟩

/-- The whole-stage reference keeps the original common source mark one. -/
theorem graphStageNativeMarkedReference_mark (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    (graphStageNativeMarkedReference s e he b k p₀).mark 0 = ⟨1, by simp [discBoundary]⟩ := by
  rw [graphStageNativeMarkedProduct_mark]
  exact graphStageActiveMarkedReference_mark s e he b k p₀

/-- Every original native mixed-stage Maslov-two evaluation-fibre point
has one actual physical section whose retained marked source slice
charts its original full-class conformal quotient. The same record
retains actual full and sliced regularity and both physical source orbits. -/
theorem exists_graphStageNativeFibreMarkedSection {V : Type} [Fintype V]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (s : Finset E) (p₀ : edgeStage s)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        Nonempty (GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u (2 * (Fintype.card E : ℤ) + 2)) := by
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
    graphStageDiscPlanes s e b p₀, exists_graphStageDiscNativeMarkedSection hq s e he b k p₀⟩

end JainFirst.NativeInterface.V2
