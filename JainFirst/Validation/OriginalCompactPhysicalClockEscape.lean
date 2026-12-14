module

public import JainFirst.Topology.ProperRayLastHits

/-!
# Escape in the original physical length

The target may already be the measured and fixed-parameter subtype.
Only the continuous length projection on that very space is used;
no map or topology at infinity is introduced.
-/

open Set

namespace JainFirst.Topology.ProperRay

set_option autoImplicit false

/-- A ray with exact translated physical clock leaves every compact set
of its actual target. The cutoff is strict even at its first allowed time. -/
public theorem escapesCompacts_of_physicalTime {X : Type*} [TopologicalSpace X]
    (time : X → ℝ) (htime : Continuous time) (v : HalfRay → X) (a : ℝ)
    (hd : ∀ t, time (v t) = a + t.val) : EscapesCompacts v := by
  intro K hK
  obtain ⟨b, hb⟩ := (hK.image htime).bddAbove
  refine ⟨b + 1 - a, ?_⟩
  intro t ht hm
  have hle : time (v t) ≤ b := hb (show time (v t) ∈ time '' K from ⟨v t, hm, rfl⟩)
  rw [hd t] at hle
  linarith

end JainFirst.Topology.ProperRay

/-- info: 'JainFirst.Topology.ProperRay.escapesCompacts_of_physicalTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.escapesCompacts_of_physicalTime
