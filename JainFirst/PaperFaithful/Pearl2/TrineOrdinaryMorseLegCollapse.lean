module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryBrokenPureY
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinarySphereMorseExclusion

/-! Removing constant disc components preserves the actual pure Morse legs.
Finite same-model flow segments change the node by its time map, and a break
stores the two true half-trajectories through the same critical point. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryMorse

open MorseCarriers

set_option backward.isDefEq.respectTransparency false

variable (d : ProjectiveDiffeomorph) {q q' : TrineLevel} {i k : Fin 4}

private theorem nonempty_forwardEdge_iff :
    Nonempty (ForwardEdge (cupInputField d) q (cupInputPoint d i)) ↔
      q ∈ (cupInputField_adapted d).flow.stableSet (cupInputPoint d i) := by
  constructor
  · rintro ⟨a⟩
    exact Flow.mem_stableSet.2
      (a.flow_tendsto (cupInputField_adapted d) isPreconnected_Ici (Ici_mem_atTop 0))
  · intro h
    exact ⟨HalfTrajectory.ofFlow (cupInputField_adapted d) (Ici_mem_atTop 0)
      (Flow.mem_stableSet.1 h)⟩

private theorem nonempty_backwardEdge_iff :
    Nonempty (BackwardEdge (cupInputField d) q (cupInputPoint d i)) ↔
      q ∈ (cupInputField_adapted d).flow.unstableSet (cupInputPoint d i) := by
  constructor
  · rintro ⟨a⟩
    exact Flow.mem_unstableSet.2
      (a.flow_tendsto (cupInputField_adapted d) isPreconnected_Iic (Iic_mem_atBot 0))
  · intro h
    exact ⟨HalfTrajectory.ofFlow (cupInputField_adapted d) (Iic_mem_atBot 0)
      (Flow.mem_unstableSet.1 h)⟩

/-- A finite segment following the same input field can be absorbed by the
actual first ray. The remaining complete connections stay unchanged. -/
theorem brokenInput_flow_iff (t : ℝ) :
    BrokenInput d ((cupInputField_adapted d).flow t q) i ↔ BrokenInput d q i := by
  simp only [BrokenInput, nonempty_forwardEdge_iff, Flow.apply_mem_stableSet_iff]

/-- A finite segment on the output field can be absorbed by the actual final
backward ray. This also includes the length-zero segment. -/
theorem brokenOutput_flow_iff (t : ℝ) :
    BrokenOutput d ((cupInputField_adapted d).flow t q) i ↔ BrokenOutput d q i := by
  simp only [BrokenOutput, nonempty_backwardEdge_iff, Flow.apply_mem_unstableSet_iff]

/-- Insert an actual additional break along the input leg. The two halves
at the intermediate node are a true complete connecting orbit of this model. -/
theorem brokenInput_of_break
    (head : ForwardEdge (cupInputField d) q (cupInputPoint d k))
    (back : BackwardEdge (cupInputField d) q' (cupInputPoint d k))
    (tail : BrokenInput d q' i) : BrokenInput d q i := by
  obtain ⟨j, ⟨next⟩, hRest⟩ := tail
  exact ⟨k, ⟨head⟩, hRest.head ⟨q', ⟨back⟩, ⟨next⟩⟩⟩

/-- Insert an actual additional break along the output leg. -/
theorem brokenOutput_of_break
    (head : BackwardEdge (cupInputField d) q (cupInputPoint d k))
    (forward : ForwardEdge (cupInputField d) q' (cupInputPoint d k))
    (tail : BrokenOutput d q' i) : BrokenOutput d q i := by
  obtain ⟨j, hRest, ⟨prev⟩⟩ := tail
  exact ⟨k, hRest.tail ⟨q', ⟨prev⟩, ⟨forward⟩⟩, ⟨head⟩⟩

/-- A finite gradient edge with nonnegative time, or its actual broken
version with both end half-trajectories and any intervening full connections. -/
def GradientLink (q r : TrineLevel) : Prop :=
  (∃ t : ℝ, 0 ≤ t ∧ (cupInputField_adapted d).flow t q = r) ∨
    ∃ j k : Fin 4,
      Nonempty (ForwardEdge (cupInputField d) q (cupInputPoint d j)) ∧
      Relation.ReflTransGen (Connection d) j k ∧
      Nonempty (BackwardEdge (cupInputField d) r (cupInputPoint d k))

theorem brokenInput_of_gradientLink (link : GradientLink d q q') (tail : BrokenInput d q' i) :
    BrokenInput d q i := by
  rcases link with ⟨t, _, ht⟩ | ⟨j, k, ⟨head⟩, hc, ⟨back⟩⟩
  · rw [← ht] at tail
    exact (brokenInput_flow_iff d t).mp tail
  · obtain ⟨l, ⟨next⟩, hRest⟩ := tail
    exact ⟨j, ⟨head⟩, hc.trans (hRest.head ⟨q', ⟨back⟩, ⟨next⟩⟩)⟩

theorem brokenOutput_of_gradientLink (link : GradientLink d q q') (tail : BrokenOutput d q i) :
    BrokenOutput d q' i := by
  rcases link with ⟨t, _, ht⟩ | ⟨j, k, ⟨forward⟩, hc, ⟨head⟩⟩
  · rw [← ht]
    exact (brokenOutput_flow_iff d t).mpr tail
  · obtain ⟨l, hRest, ⟨prev⟩⟩ := tail
    exact ⟨k, (hRest.tail ⟨q, ⟨prev⟩, ⟨forward⟩⟩).trans hc, ⟨head⟩⟩

end JainFirst.PaperFaithful.Pearl2.OrdinaryMorse
