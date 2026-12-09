module

public import JainFirst.Floer.GraphStageDiscActiveMarkedGeometry
public import JainFirst.Floer.GraphStageDiscActiveMarkedReference
import all JainFirst.Floer.GraphStageDiscActiveMarkedGeometry
import all JainFirst.Floer.GraphStageDiscActiveMarkedReference
import all JainFirst.Floer.GraphStageDiscNativeMarked
import all JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Floer.GraphStageDiscProjection
import all JainFirst.Floer.GraphStageDiscMarked
import all JainFirst.Floer.GraphStageDiscEvaluation
import all JainFirst.Floer.GraphStageDiscTube
import all JainFirst.Floer.GraphCliffordDiscTube

/-! The two actual edge phase coordinates chart the original Unit-edge
conformal quotient and retain explicit original standard representatives. -/

public noncomputable section

open Complex Function Manifold Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Original dart order is retained in both active choices. -/
def graphStageActivePairPhaseChart (b k : Bool) (a₀ a₁ : Circle) :
    OpenPartialHomeomorph (ℝ × ℝ) (Circle × Circle) :=
  if b then (graphStageActiveCirclePhaseChart a₀).prod (graphStageActiveHemispherePhaseChart k a₁)
  else (graphStageActiveHemispherePhaseChart k a₀).prod (graphStageActiveCirclePhaseChart a₁)

theorem graphStageActivePairPhaseChart_source (b k : Bool) (a₀ a₁ : Circle) :
    (graphStageActivePairPhaseChart b k a₀ a₁).source = univ := by
  cases b <;> simp [graphStageActivePairPhaseChart,
    graphStageActiveCirclePhaseChart_source, graphStageActiveHemispherePhaseChart_source]

theorem graphStageActivePairPhaseChart_zero (b k : Bool) (a₀ a₁ : Circle) :
    graphStageActivePairPhaseChart b k a₀ a₁ 0 = (a₀, a₁) := by
  cases b <;> simp [graphStageActivePairPhaseChart, graphStageActiveHemispherePhaseChart_zero,
    graphStageActiveCirclePhaseChart_apply]

variable {E : Type} [DecidableEq E]

/-- The chart's target is the original full-class one-edge quotient. -/
def graphStageActivePairQuotientPhaseChart (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) (a₀ a₁ : Circle) :
    OpenPartialHomeomorph (ℝ × ℝ)
      (DiscModuli (potentialProductStructure (Dart Unit)) 1
        (graphStageNativeActiveClass s e he b k p₀)) :=
  ((graphStageActivePairPhaseChart b k a₀ a₁).trans
    (graphStageActiveEdgePhaseHomeomorph s e he).toOpenPartialHomeomorph).trans
    (graphStageNativeActiveEvaluation s e he b k p₀).symm.toOpenPartialHomeomorph

theorem graphStageActivePairQuotientPhaseChart_source (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) (a₀ a₁ : Circle) :
    (graphStageActivePairQuotientPhaseChart s e he b k p₀ a₀ a₁).source = univ := by
  simp [graphStageActivePairQuotientPhaseChart, graphStageActivePairPhaseChart_source]

/-- The literal original marked representative at the given phases,
retaining the full class based at the original graph point. -/
def graphStageActivePhaseReference (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) (a : Circle × Circle) :
    MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀) :=
  graphStageClassMarkedSection (graphStageSingleEdge s e) ()
    (by simp [graphStageSingleEdge, he]) b k (graphStageNativeEdgePoint s e p₀)
    (graphStageActiveEdgePoint s e he a)

theorem graphStageActivePhaseReference_mark (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) (a : Circle × Circle) :
    (graphStageActivePhaseReference s e he b k p₀ a).mark 0 =
      ⟨1, by simp [discBoundary]⟩ :=
  Subtype.ext (graphStageClassMarkedSection_mark _ _ _ _ _ _ _)

/-- The actual complete map is read at the two original darts. -/
theorem graphStageActivePhaseReference_coordinate (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) (a : Circle × Circle) (d : Bool) (z : ℂ) :
    (graphStageActivePhaseReference s e he b k p₀ a).map.val z ((), d) =
      if d = b then OnePoint.homeomorphSphere (EquatorDisc.standard k
        (graphCliffordHemispherePhase k (if b then a.2 else a.1)) z)
      else (roundDiscSphereEquatorPoint (if d then a.2 else a.1)).val := by
  change (graphStageRoundStandardDisc (graphStageSingleEdge s e) ()
    (by simp [graphStageSingleEdge, he]) b k (graphStageActiveEdgePoint s e he a)).val z ((), d) = _
  rw [graphStageTube_coordinate, graphStageTube_phase, graphStageActiveEdgePoint_phase]
  cases b <;> cases d <;>
    simp only [Prod.mk.injEq, true_and, ite_true, Bool.false_eq_true, Bool.true_eq_false,
      ite_false, graphStageActiveEdgePoint_false, graphStageActiveEdgePoint_true]

/-- The original quotient chart writes that very standard representative. -/
theorem graphStageActivePairQuotientPhaseChart_apply (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) (a₀ a₁ : Circle) (r : ℝ × ℝ) :
    graphStageActivePairQuotientPhaseChart s e he b k p₀ a₀ a₁ r =
      Quotient.mk _ (graphStageActivePhaseReference s e he b k p₀
        (graphStageActivePairPhaseChart b k a₀ a₁ r)) := by
  change (graphStageClassEvaluationHomeomorph (graphStageSingleEdge s e) ()
    (by simp [graphStageSingleEdge, he]) b k (graphStageNativeEdgePoint s e p₀)).symm
      (graphStageActiveEdgePoint s e he (graphStageActivePairPhaseChart b k a₀ a₁ r)) = _
  exact graphStageClassEvaluationHomeomorph_symm_apply _ _ _ _ _ _ _

/-- At the original boundary phases this is the same retained original
quotient point, including its whole original class. -/
theorem graphStageActivePairQuotientPhaseChart_zero (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) (a₀ a₁ : Circle)
    (h₀ : (roundDiscSphereEquatorPoint a₀).val = p₀.val (e, false))
    (h₁ : (roundDiscSphereEquatorPoint a₁).val = p₀.val (e, true)) :
    graphStageActivePairQuotientPhaseChart s e he b k p₀ a₀ a₁ 0 =
      Quotient.mk _ (graphStageActiveMarkedReference s e he b k p₀) := by
  apply (graphStageNativeActiveEvaluation s e he b k p₀).injective
  change graphStageNativeActiveEvaluation s e he b k p₀
      ((graphStageNativeActiveEvaluation s e he b k p₀).symm
        (graphStageActiveEdgePhaseHomeomorph s e he
          (graphStageActivePairPhaseChart b k a₀ a₁ 0))) = _
  rw [Homeomorph.apply_symm_apply, graphStageActivePairPhaseChart_zero,
    graphStageNativeActiveEvaluation_apply, graphStageActiveMarkedReference_eval]
  apply Subtype.ext
  rw [graphStageActiveEdgePhaseHomeomorph_val, graphStageNativeSingleEdgeBoundaryHomeomorph_val]
  exact Prod.ext h₀ h₁

end JainFirst.NativeInterface.V2
