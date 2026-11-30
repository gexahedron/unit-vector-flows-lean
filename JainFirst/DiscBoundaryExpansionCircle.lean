module

public import JainFirst.DiscBoundaryExpansion
public import TauCeti.Topology.Instances.AddCircle.Lift
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import all JainFirst.DiscBoundaryExpansion

/-! The angular expansion is a genuine homeomorphism on every interior circle. -/

public noncomputable section

open Complex Function Set
open scoped BigOperators Topology

namespace JainFirst.DiscBoundaryExpansion

set_option backward.isDefEq.respectTransparency false

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

@[simp] theorem point_add_two_pi (r t : ℝ) : point r (t + 2 * Real.pi) = point r t := by
  unfold point
  congr 1
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_mul_I_periodic (t : ℂ)

@[simp] theorem punctureArg_add_two_pi (r t : ℝ) :
    punctureArg r (t + 2 * Real.pi) = punctureArg r t := by
  unfold punctureArg
  rw [point_add_two_pi]

/-- The angular expansion has degree one. -/
theorem angleMap_add_two_pi {n : ℕ} (a : Fin (n + 1) → ℝ) (r t : ℝ) :
    angleMap a r (t + 2 * Real.pi) = angleMap a r t + 2 * Real.pi := by
  have hs : (∑ i, punctureArg r (t + 2 * Real.pi - a i)) =
      ∑ i, punctureArg r (t - a i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show t + 2 * Real.pi - a i = (t - a i) + 2 * Real.pi by ring,
      punctureArg_add_two_pi]
  unfold angleMap
  rw [hs]
  ring

/-- A circular angular coordinate, written without choosing an argument branch. -/
def circleAngleMap {n : ℕ} (a : Fin (n + 1) → ℝ) (r : ℝ)
    (x : AddCircle (2 * Real.pi)) : AddCircle (2 * Real.pi) :=
  x - (((∑ i, (1 - (r : ℂ) *
    (AddCircle.homeomorphCircle' (x - (a i : AddCircle (2 * Real.pi))) : ℂ)).arg) /
      (n + 1 : ℝ) : ℝ) : AddCircle (2 * Real.pi))

@[simp] theorem circleAngleMap_coe {n : ℕ} (a : Fin (n + 1) → ℝ) (r t : ℝ) :
    circleAngleMap a r (t : AddCircle (2 * Real.pi)) =
      (angleMap a r t : AddCircle (2 * Real.pi)) := by
  unfold circleAngleMap angleMap
  rw [AddCircle.coe_sub]
  congr 1

/-- The explicit degree-one lift defines a circle homeomorphism for each `r < 1`. -/
def circleHomeomorph {n : ℕ} (a : Fin (n + 1) → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) :
    AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi) :=
  AddCircle.homeomorphOfLift (circleAngleMap a r) (strictMono_angleMap a hr hr₁)
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_angleMap a hr hr₁ t).continuousAt)
    (angleMap_add_two_pi a r) (circleAngleMap_coe a r)

@[simp] theorem circleHomeomorph_apply {n : ℕ} (a : Fin (n + 1) → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) (x : AddCircle (2 * Real.pi)) :
    circleHomeomorph a hr hr₁ x = circleAngleMap a r x := by
  unfold circleHomeomorph
  rw [AddCircle.coe_homeomorphOfLift]

end JainFirst.DiscBoundaryExpansion
