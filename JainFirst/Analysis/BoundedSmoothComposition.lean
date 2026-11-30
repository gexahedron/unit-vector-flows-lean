module

public import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth superposition on bounded continuous functions

A continuous map out of a proper normed space maps bounded sets to bounded sets.
Its pointwise action therefore defines a map between bounded continuous function
spaces. Smoothness follows from Tau Ceti's uniform superposition theorem on the
compact ball containing the range of each function and a fixed neighbourhood.
No global Lipschitz bound on the coefficient is needed.
-/

public noncomputable section

open Metric Set
open scoped ContDiff BoundedContinuousFunction

namespace JainFirst.Analysis

variable {α V Y : Type*} [TopologicalSpace α]
  [NormedAddCommGroup V] [ProperSpace V] [NormedAddCommGroup Y]

/-- Pointwise composition with a continuous coefficient on a proper source. -/
@[expose] def boundedComposition (G : V → Y) (hG : Continuous G) (f : α →ᵇ V) : α →ᵇ Y :=
  let h := (isCompact_closedBall (0 : V) ‖f‖).exists_bound_of_continuousOn
    hG.continuousOn
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ G (f z))
    (hG.comp f.continuous) (Classical.choose h) fun z ↦
      Classical.choose_spec h (f z) (by simpa using f.norm_coe_le_norm z)

@[simp]
theorem boundedComposition_apply (G : V → Y) (hG : Continuous G)
    (f : α →ᵇ V) (z : α) : boundedComposition G hG f z = G (f z) := rfl

variable [NormedSpace ℝ V] [NormedSpace ℝ Y]

/-- A globally smooth finite-dimensional coefficient acts smoothly in supremum norm. -/
theorem contDiff_boundedComposition {G : V → Y} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (boundedComposition (α := α) G hG.continuous) := by
  rw [contDiff_infty]
  intro n
  apply contDiff_iff_contDiffAt.mpr
  intro f
  have hU : TauCeti.UniformContDiffOn ℝ n G (closedBall 0 (‖f‖ + 1)) :=
    ContDiffOn.uniformContDiffOn isOpen_univ (subset_univ _)
      (isCompact_closedBall _ _) ((hG.of_le (by simp)).contDiffOn)
  apply BoundedContinuousFunction.contDiffAt_of_forall_apply_eq hU one_pos
  · intro z y hy
    apply mem_closedBall.mpr
    calc
      dist y 0 ≤ dist y (f z) + dist (f z) 0 := dist_triangle _ _ _
      _ ≤ 1 + ‖f‖ := add_le_add (mem_ball.mp hy).le
        (by simpa using f.norm_coe_le_norm z)
      _ = ‖f‖ + 1 := add_comm _ _
  · intro g _ z
    rfl

end JainFirst.Analysis
