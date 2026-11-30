module

public import JainFirst.Analysis.BoundedSmoothComposition

/-!
# Smooth superposition inside a coordinate ball

The coefficient needs to be smooth only on its actual chart domain. Its action
on bounded functions is set to zero outside the admissible open ball. On that
ball it is literal pointwise composition and is smooth in the supremum norm.
-/

@[expose] public noncomputable section

open Metric Set
open scoped ContDiff BoundedContinuousFunction

namespace JainFirst.Analysis

variable {α V Y : Type*} [TopologicalSpace α]
  [NormedAddCommGroup V] [ProperSpace V] [NormedAddCommGroup Y]

/-- Composition on bounded functions whose values stay in the coordinate ball. -/
def boundedLocalComposition (G : V → Y) (r : ℝ)
    (hG : ContinuousOn G (ball 0 r)) (f : α →ᵇ V) : α →ᵇ Y :=
  if hf : ‖f‖ < r then
    let hs : closedBall (0 : V) ‖f‖ ⊆ ball 0 r := closedBall_subset_ball hf
    let h := (isCompact_closedBall (0 : V) ‖f‖).exists_bound_of_continuousOn
      (hG.mono hs)
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ G (f z))
      (hG.comp_continuous f.continuous fun z ↦ hs (by simpa using f.norm_coe_le_norm z))
      (Classical.choose h) fun z ↦
        Classical.choose_spec h (f z) (by simpa using f.norm_coe_le_norm z)
  else 0

/-- On the permitted ball, the value is the actual coefficient at each point. -/
theorem boundedLocalComposition_apply (G : V → Y) (r : ℝ)
    (hG : ContinuousOn G (ball 0 r)) {f : α →ᵇ V} (hf : ‖f‖ < r) (z : α) :
    boundedLocalComposition G r hG f z = G (f z) := by
  rw [boundedLocalComposition, dite_eq_left hf]
  rfl

variable [NormedSpace ℝ V] [NormedSpace ℝ Y]

/-- A smooth local coefficient gives all orders of Banach smoothness on the
open ball where every value lies in its coordinate domain. -/
theorem contDiffOn_boundedLocalComposition {G : V → Y} {r : ℝ}
    (hG : ContDiffOn ℝ ∞ G (ball 0 r)) :
    ContDiffOn ℝ ∞ (boundedLocalComposition (α := α) G r hG.continuousOn) (ball 0 r) := by
  rw [contDiffOn_infty]
  intro n f hf
  have hfr : ‖f‖ < r := by simpa using hf
  let ε := (r - ‖f‖) / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hρ : ‖f‖ + 2 * ε < r := by dsimp [ε]; linarith
  have hU : TauCeti.UniformContDiffOn ℝ n G (closedBall 0 (‖f‖ + 2 * ε)) :=
    ContDiffOn.uniformContDiffOn isOpen_ball (closedBall_subset_ball hρ)
      (isCompact_closedBall _ _) (hG.of_le (by simp))
  apply (BoundedContinuousFunction.contDiffAt_of_forall_apply_eq hU hε ?_ ?_).contDiffWithinAt
  · intro z y hy
    apply mem_closedBall.mpr
    calc
      dist y 0 ≤ dist y (f z) + dist (f z) 0 := dist_triangle _ _ _
      _ ≤ ε + ‖f‖ := add_le_add (mem_ball.mp hy).le
        (by simpa using f.norm_coe_le_norm z)
      _ ≤ ‖f‖ + 2 * ε := by linarith
  · intro g hg z
    apply boundedLocalComposition_apply
    have hdist : dist g f < ε := mem_ball.mp hg
    have hnorm : ‖g‖ ≤ dist g f + ‖f‖ := by
      simpa using dist_triangle g f 0
    linarith

end JainFirst.Analysis
