module

public import JainFirst.Floer.Polygon
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.TangentCone.Real
import all JainFirst.Floer.Polygon

/-!
# Differentiation on punctured polygon domains

Removing the finitely many boundary punctures preserves unique differentiability.
At every remaining point, derivatives of every order agree with those taken within
the closed disc. This includes points on the open boundary sides.
-/

public noncomputable section

open Metric Set

namespace JainFirst.Floer.PolygonDomain

variable {n : ℕ} (d : PolygonDomain n)

/-- The complement of the finite puncture set is ambient open. -/
theorem isOpen_compl_punctures : IsOpen (range d.puncture)ᶜ :=
  (finite_range d.puncture).isClosed.isOpen_compl

/-- The actual punctured surface has unique real derivatives, also along its sides. -/
theorem uniqueDiffOn_surface : UniqueDiffOn ℝ d.surface := by
  have hd : UniqueDiffOn ℝ closedDisc := by
    apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) (1 : ℝ))
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩
  change UniqueDiffOn ℝ (closedDisc ∩ (range d.puncture)ᶜ)
  exact hd.inter d.isOpen_compl_punctures

/-- Away from punctures, deleting the punctures does not change any derivative. -/
theorem iteratedFDerivWithin_surface {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ → F) (r : ℕ)
    {z : ℂ} (hz : z ∈ d.surface) :
    iteratedFDerivWithin ℝ r f d.surface z =
      iteratedFDerivWithin ℝ r f closedDisc z := by
  change iteratedFDerivWithin ℝ r f (closedDisc ∩ (range d.puncture)ᶜ) z = _
  exact iteratedFDerivWithin_inter_open d.isOpen_compl_punctures hz.2

end JainFirst.Floer.PolygonDomain
