module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphBoundaryLabels

/-! The literal original fibre labels become the fixed graph boundaries
by product with the exact horizontal lines. -/

@[expose] public noncomputable section

open Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M F B N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B]
  {I' : ModelWithCorners ℝ F B} [TopologicalSpace N] [ChartedSpace B N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M}

theorem graphProductLabel_isLagrangian (C : ℝ) (hC : C ≠ 0) (t : ℝ)
    (hf : form.IsNondegenerate) {j : N → M} (hj : hf.IsLagrangianEmbedding I' j) :
    ((graphPlane_nondegenerate C hC).prod hf).IsLagrangianEmbedding (𝓘(ℝ).prod I')
      (Prod.map (graphBoundaryLine t) j) :=
  (graphBoundaryLine_lagrangian C hC t).prodMap hj

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] [TopologicalSpace M] [TopologicalSpace N] in
theorem graphProductLabel_range (t : ℝ) (j : N → M) :
    range (Prod.map (graphBoundaryLine t) j) =
      {q : ℝ × ℝ | q.2 = t} ×ˢ range j := by
  rw [range_prodMap, graphBoundaryLine_range]

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] [TopologicalSpace N] in
theorem graphProductLabel_closed (t : ℝ) {j : N → M} (hj : IsClosed (range j)) :
    IsClosed (range (Prod.map (graphBoundaryLine t) j)) := by
  rw [range_prodMap]
  exact (graphBoundaryLine_closed t).prod hj

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.graphProductLabel_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.graphProductLabel_isLagrangian
