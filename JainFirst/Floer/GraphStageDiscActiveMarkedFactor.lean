module

public import JainFirst.Floer.GraphStageDiscPhysicalOrbit
public import JainFirst.Floer.GraphStageDiscNativeMarked
public import JainFirst.Floer.GraphDiscNativeMarkedSection
import all JainFirst.Floer.GraphStageDiscProjection

/-! One original active two-sphere factor retains its actual completed
section and the original one-edge marked conformal quotient together. -/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The retained original marked reference on the same active edge,
in its full original integral class and with source mark one. -/
abbrev graphStageActiveMarkedReference (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀) :=
  graphStageClassMarkedSection (graphStageSingleEdge s e) ()
    (by simp [graphStageSingleEdge, he]) b k
    (graphStageNativeEdgePoint s e p₀) (graphStageNativeEdgePoint s e p₀)

/-- The active edge's original two-sphere source and physical map,
with a chart into the original Unit-edge conformal quotient. The two
target coordinates retain their original dart order. -/
structure GraphStageDiscActiveMarkedFactor (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    extends GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞))
      (graphStageEquatorPairPlanes e b e)
      (discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure)
      (fun z ↦ ((graphStageRoundStandardDisc s e he b k p₀).val z (e, false),
        (graphStageRoundStandardDisc s e he b k p₀).val z (e, true)))
      (roundDiscSphereEquator ×ˢ roundDiscSphereEquator) 4 where
  zeroChart : OpenPartialHomeomorph
    {x : normalization.slice.ker // residual x.val = 0}
    (DiscModuli (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
  zeroChart_source : zeroChart.source = {x | x.val.val ∈ U}
  zeroChart_at_zero : zeroChart ⟨0, residual_zero⟩ =
    Quotient.mk _ (graphStageActiveMarkedReference s e he b k p₀)
  zeroChart_physical : ∀ x ∈ zeroChart.source,
    ∃ u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
        (graphStageNativeActiveClass s e he b k p₀),
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      EqOn (fun z ↦ (u.map.val z ((), false), u.map.val z ((), true)))
        (map x.val.val) closedDisc ∧ zeroChart x = Quotient.mk _ u

end JainFirst.NativeInterface.V2
