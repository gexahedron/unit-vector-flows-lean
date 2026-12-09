module

public import JainFirst.TiltedTorusProducts

/-!
# The common-pencil obstruction

Every circle in the original pencil contains both poles of the second coordinate axis.
Choosing opposite poles on the two darts of every edge gives an actual common point of
any two pencil tori and the edge constraint. Thus changing slopes alone cannot supply
the triple-point avoidance required by TILT⁺.
-/

@[expose] public noncomputable section

open Set WithLp

namespace JainFirst.TorusLune

open TiltedTorus

/-- Opposite second-axis poles on the two darts of each edge. -/
def pencilEdgePoint (E : Type*) : Dart E → UnitSphere :=
  fun d ↦ if d.2 then -axisPoint false else axisPoint false

/-- The common-pencil obstruction holds for arbitrary slopes, including empty products. -/
theorem common_pencil_edge_obstruction {E : Type*} (s t : Dart E → ℝ) :
    (dartTorus s ∩ dartTorus t ∩ Graph.edgeConstraint E).Nonempty := by
  refine ⟨pencilEdgePoint E, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e, b⟩
    cases b <;> simp [pencilEdgePoint, circle, axisPoint]
  · rintro ⟨e, b⟩
    cases b <;> simp [pencilEdgePoint, circle, axisPoint]
  · intro e
    rfl

/-- No pair of tori in the original pencil has the required edge triple avoidance. -/
theorem not_common_pencil_triple_avoidance {E : Type*} (s t : Dart E → ℝ) :
    dartTorus s ∩ dartTorus t ∩ Graph.edgeConstraint E ≠ ∅ :=
  (common_pencil_edge_obstruction s t).ne_empty

end JainFirst.TorusLune
