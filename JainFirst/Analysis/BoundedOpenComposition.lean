module

public import JainFirst.Analysis.BoundedSmoothComposition
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth superposition on an arbitrary open coefficient domain

A bounded continuous feature function is admissible when the closure of its
range stays inside the coefficient domain. Properness makes that closure
compact, so the admissible functions form an open set in the supremum norm.
Smooth superposition there follows from the maintained uniform composition
theorem, without extending the coefficient outside its genuine domain.
-/

@[expose] public noncomputable section

open Metric Set
open scoped Classical ContDiff BoundedContinuousFunction

namespace JainFirst.Analysis

variable {α V Y : Type*} [TopologicalSpace α]
  [NormedAddCommGroup V] [ProperSpace V] [NormedAddCommGroup Y]

/-- Bounded feature functions whose entire closed range lies in the coefficient domain. -/
def boundedCompositionDomain (U : Set V) : Set (α →ᵇ V) :=
  {f | closure (range f) ⊆ U}

omit [ProperSpace V] in
/-- A uniform perturbation of a bounded feature function stays in the chosen
closed neighborhood of its range. -/
theorem closure_range_subset_cthickening_of_dist_lt (f g : α →ᵇ V) {ε : ℝ}
    (hfg : dist g f < ε) : closure (range g) ⊆ cthickening ε (closure (range f)) := by
  apply closure_minimal _ isClosed_cthickening
  rintro y ⟨z, rfl⟩
  exact mem_cthickening_of_dist_le _ (f z) ε (closure (range f))
    (subset_closure (mem_range_self z)) ((BoundedContinuousFunction.dist_coe_le_dist z).trans hfg.le)

/-- The actual closed-range admissibility condition is open in the supremum norm. -/
theorem isOpen_boundedCompositionDomain {U : Set V} (hU : IsOpen U) :
    IsOpen (boundedCompositionDomain (α := α) U) := by
  apply Metric.isOpen_iff.mpr
  intro f hf
  obtain ⟨ε, hε, hεU⟩ := f.isBounded_range.isCompact_closure.exists_cthickening_subset_open hU hf
  exact ⟨ε, hε, fun g hg ↦
    (closure_range_subset_cthickening_of_dist_lt f g (mem_ball.mp hg)).trans hεU⟩

/-- The actual coefficient composition, with an arbitrary extension by zero
outside the open set of admissible feature functions. -/
def boundedOpenComposition (G : V → Y) (U : Set V) (hG : ContinuousOn G U)
    (f : α →ᵇ V) : α →ᵇ Y :=
  if hf : f ∈ boundedCompositionDomain U then
    let h := f.isBounded_range.isCompact_closure.exists_bound_of_continuousOn (hG.mono hf)
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ G (f z))
      (hG.comp_continuous f.continuous fun z ↦ hf (subset_closure (mem_range_self z)))
      (Classical.choose h) fun z ↦ Classical.choose_spec h (f z) (subset_closure (mem_range_self z))
  else 0

/-- On its actual domain, the superposition has exactly the requested point values. -/
theorem boundedOpenComposition_apply (G : V → Y) (U : Set V) (hG : ContinuousOn G U)
    {f : α →ᵇ V} (hf : f ∈ boundedCompositionDomain U) (z : α) :
    boundedOpenComposition G U hG f z = G (f z) := by
  rw [boundedOpenComposition, dite_eq_left hf]
  rfl

variable [NormedSpace ℝ V] [NormedSpace ℝ Y]

/-- All orders of Banach smoothness on the full admissible open coefficient domain. -/
theorem contDiffOn_boundedOpenComposition {G : V → Y} {U : Set V}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (boundedOpenComposition (α := α) G U hG.continuousOn)
      (boundedCompositionDomain U) := by
  rw [contDiffOn_infty]
  intro n f hf
  have hK := f.isBounded_range.isCompact_closure
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hf
  have hUniform : TauCeti.UniformContDiffOn ℝ n G (cthickening ε (closure (range f))) :=
    ContDiffOn.uniformContDiffOn hU hεU hK.cthickening (hG.of_le (by simp))
  apply (BoundedContinuousFunction.contDiffAt_of_forall_apply_eq hUniform hε ?_ ?_).contDiffWithinAt
  · intro z
    exact ball_subset_closedBall.trans (closedBall_subset_cthickening (subset_closure (mem_range_self z)) ε)
  · intro g hg z
    exact boundedOpenComposition_apply G U hG.continuousOn
      ((closure_range_subset_cthickening_of_dist_lt f g (mem_ball.mp hg)).trans hεU) z

end JainFirst.Analysis
