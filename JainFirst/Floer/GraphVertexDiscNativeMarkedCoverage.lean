module

public import JainFirst.Floer.GraphVertexDiscNativeMarkedConstruction
public import JainFirst.Pairwise.GraphVertexNativeEnergy
import all JainFirst.Floer.GraphVertexDiscNativeMarkedConstruction
import all JainFirst.Floer.GraphVertexDiscNativeMarked
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.Pairwise.GraphVertexNativeEnergy

/-!
# Every original graph-vertex Maslov-two fibre has its native marked chart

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
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The selected original graph representative evaluates at the exact
specified original graph boundary point. -/
theorem graphVertexNativeMarkedReference_eval (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint) :
    DiscModuli.eval 0 (Quotient.mk _ (graphVertexNativeMarkedReference G φ v i p₀)) = p₀ := by
  rw [graphVertexNativeMarkedProduct_eval]
  apply (graphVertexNativeBoundaryHomeomorph G φ).injective
  funext w
  rw [graphVertexNativeBoundaryHomeomorph_apply, graphVertexNativeBoundaryHomeomorph_apply]
  by_cases hw : w = v
  · subst w
    rw [graphVertexNativeMarkedPoint_active]
    exact triangleClassMarkedSection_eval i (vertexEvaluationPoint G φ p₀ v)
  · exact graphVertexNativeMarkedPoint_inactive G φ v i _ _ ⟨w,hw⟩

/-- The same reference uses the original common boundary mark at one. -/
theorem graphVertexNativeMarkedReference_mark (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint) :
    (graphVertexNativeMarkedReference G φ v i p₀).mark 0 = ⟨1, by simp [discBoundary]⟩ := by
  rw [graphVertexNativeMarkedProduct_mark]
  exact Subtype.ext (triangleClassMarkedSection_mark i _)

/-- Every original native Maslov-two graph-vertex evaluation-fibre point
has one full physical section whose actual source slice charts its
original full-class conformal quotient. The same record retains both
physical source orbits and the actual full and sliced regularity. -/
theorem exists_graphVertexNativeFibreMarkedSection [DecidableEq E]
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (p₀ : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (JainFirst.Pairwise.mixedStageDiscMaslov G φ none) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        Nonempty (GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u (3 * (Fintype.card V : ℤ) + 2)) := by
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
    graphVertexDiscPlanes G φ v i p₀, exists_graphVertexDiscNativeMarkedSection G φ hq v i p₀⟩

end JainFirst.NativeInterface.V2
