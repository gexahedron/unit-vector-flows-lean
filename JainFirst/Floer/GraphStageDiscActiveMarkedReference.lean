module

public import JainFirst.Floer.GraphStageDiscActiveMarkedFactor
import all JainFirst.Floer.GraphStageDiscActiveMarkedFactor
import all JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Floer.GraphStageDiscNativeMarked
import all JainFirst.Floer.GraphStageDiscProjection
import all JainFirst.Floer.GraphStageDiscMarked
import all JainFirst.Floer.GraphStageDiscTube

/-! Exact centre, mark and evaluation readouts of the retained original
active one-edge representative. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem graphStageActiveMarkedReference_mark (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    (graphStageActiveMarkedReference s e he b k p₀).mark 0 =
      ⟨1, by simp [discBoundary]⟩ :=
  Subtype.ext (graphStageClassMarkedSection_mark _ _ _ _ _ _ _)

/-- The retained active representative is the literal edge readout of
the original graph standard disc, on the whole source plane. -/
theorem graphStageActiveMarkedReference_map (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    (fun z ↦ ((graphStageActiveMarkedReference s e he b k p₀).map.val z ((), false),
      (graphStageActiveMarkedReference s e he b k p₀).map.val z ((), true))) =
      (fun z ↦ ((graphStageRoundStandardDisc s e he b k p₀).val z (e, false),
        (graphStageRoundStandardDisc s e he b k p₀).val z (e, true))) := by
  have hphase : graphStageBoundaryPhase (graphStageSingleEdge s e) ()
      (by simp [graphStageSingleEdge, he]) b k (graphStageNativeEdgePoint s e p₀) =
      graphStageBoundaryPhase s e he b k p₀ := by
    apply Subtype.ext
    rfl
  have hpoint (d : Bool) : (graphStageNativeEdgePoint s e p₀).val ((), d) = p₀.val (e, d) := rfl
  have hcoord (d : Bool) (z : ℂ) :
      (graphStageActiveMarkedReference s e he b k p₀).map.val z ((), d) =
        (graphStageRoundStandardDisc s e he b k p₀).val z (e, d) := by
    change (graphStageRoundStandardDisc (graphStageSingleEdge s e) ()
      (by simp [graphStageSingleEdge, he]) b k (graphStageNativeEdgePoint s e p₀)).val z ((), d) = _
    rw [graphStageTube_coordinate, graphStageTube_coordinate, hphase, hpoint]
    simp only [Prod.mk.injEq, true_and]
  exact funext fun z ↦ Prod.ext (hcoord false z) (hcoord true z)

omit [Fintype E] [DecidableEq E] in
/-- The actual original one-edge marked evaluation is precisely the
edge projection of the retained original graph boundary point. -/
theorem graphStageActiveMarkedReference_eval (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    DiscModuli.eval 0 (Quotient.mk _ (graphStageActiveMarkedReference s e he b k p₀)) =
      graphStageNativeEdgePoint s e p₀ :=
  graphStageClassMarkedSection_eval _ _ _ _ _ _ _

end JainFirst.NativeInterface.V2
