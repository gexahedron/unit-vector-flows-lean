module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder
public import Mathlib.Geometry.Manifold.Immersion

/-! The literal embedding of the physical graph retains both its source
coordinate and the original embedded target. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "R2" => (ℝ × ℝ)
local notation "IG" => (ModelWithCorners.prod 𝓘(ℝ, R2) I)

omit [NormedSpace ℝ Y] in
/-- Taking the product with the unchanged source is an isometry, in the
original product metric. -/
theorem source_graph_embedding_isometry {i : M → Y} (hi : Isometry i) :
    Isometry (Prod.map (id : R2 → R2) i) :=
  isometry_id.prodMap hi

/-- The actual graph inclusion is an immersion without a new chart or
a replacement embedding. -/
theorem source_graph_embedding_isImmersion {i : M → Y}
    (hi : IsImmersion I 𝓘(ℝ, Y) ∞ i) :
    IsImmersion IG 𝓘(ℝ, R2 × Y) ∞ (Prod.map (id : R2 → R2) i) := by
  rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := R2) (F := Y), ← chartedSpaceSelf_prod (H := R2) (H' := Y)]
  exact (IsImmersion.id (I := 𝓘(ℝ, R2)) (M := R2)).prodMap hi

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.source_graph_embedding_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.source_graph_embedding_isometry

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.source_graph_embedding_isImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.source_graph_embedding_isImmersion
