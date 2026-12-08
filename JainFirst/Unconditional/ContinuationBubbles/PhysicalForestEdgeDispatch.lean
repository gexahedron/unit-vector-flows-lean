module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapesEdgeMark
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes

/-! Dispatch a real bubble-tree edge to its analytic neck geometry.
An interior child of a boundary disc can attach in the interior of the
disc or on its real edge. Only the latter requires a clearance neck. -/

@[expose] public noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

variable {ι : Type*} {i j : ι}
  {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ}
  {S : ι → Set ℂ} {z : ℂ}

/-- The physical attachment point determines which neck argument to use.
No boundary-to-plane or opposite-edge case remains. -/
theorem native_physical_attachment_cases
    (hi : NativePhysicalChartShape (c i) (r i) (S i))
    (hj : NativePhysicalChartShape (c j) (r j) (S j))
    (hr : ∀ᶠ n in atTop, r j n ≠ 0)
    (hsmall : Tendsto (r j) atTop (𝓝 0))
    (hp : NativeAffineParent c r Z i j) (hz : z ∈ S j)
    (hlim : Tendsto (fun n ↦ (c i n - c j n) / (r j n : ℂ)) atTop (𝓝 z)) :
    (hi.edge = none ∧ hj.edge = none) ∨
    (∃ top, hi.edge = some top ∧ hj.edge = some top ∧ z.im = 0) ∨
    (∃ top, hi.edge = none ∧ hj.edge = some top ∧ 0 < z.im) ∨
    (∃ top, hi.edge = none ∧ hj.edge = some top ∧ z.im = 0) := by
  cases hiE : hi.edge with
  | none =>
    cases hjE : hj.edge with
    | none => exact Or.inl ⟨rfl,rfl⟩
    | some tj =>
      rw [hj.domain_eq,hjE] at hz
      change 0 ≤ z.im at hz
      obtain hreal | hpositive := eq_or_lt_of_le hz
      · exact Or.inr (Or.inr (Or.inr ⟨tj,rfl,rfl,hreal.symm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨tj,rfl,rfl,hpositive⟩))
  | some ti =>
    cases hjE : hj.edge with
    | none =>
      exact False.elim (no_literal_boundary_child_of_native_plane (hj.planeClearance hjE)
        (hi.literalEdge ti hiE) hr hp)
    | some tj =>
      have ht := native_boundary_parent_same_literal_edge (hi.literalEdge ti hiE)
        (hj.literalEdge tj hjE) hsmall hr hp
      subst tj
      exact Or.inr (Or.inl ⟨ti,rfl,rfl,native_same_edge_attachment_is_real
        (hi.literalEdge ti hiE) (hj.literalEdge ti hjE) hlim⟩)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_physical_attachment_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_physical_attachment_cases
