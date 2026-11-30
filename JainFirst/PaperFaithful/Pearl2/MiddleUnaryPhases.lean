module

public import JainFirst.PaperFaithful.Pearl2.MiddleUnaryFlags
import all JainFirst.PaperFaithful.Pearl2.MiddleUnaryFlags

/-!
# The two physical middle unary incidences in each diagonal class

One branch is the antipodal phase. The second branch has a different
actual input point and an explicitly determined source phase.
-/

public noncomputable section

open Function Set TauCeti

namespace JainFirst.PaperFaithful.Pearl2.MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p₁" => trineShearMorsePoint (1 : Fin 4)

@[expose] def inputCoordinate (i : Fin 3) (b : Bool) : ℝ :=
  if b then -axisA i / axisB i else -1

@[expose] def sourceCoordinate (i : Fin 3) (b : Bool) : ℝ :=
  if b then axisA i - axisB i else 0

theorem inputCoordinate_injective (i : Fin 3) : Injective (inputCoordinate i) := by
  intro a b h
  have hf : -(1 : ℝ) ≠ -axisA i / axisB i := by
    intro he
    have he' := (eq_div_iff (axisB_ne_zero i)).1 he
    exact axisA_ne_axisB i (by linarith only [he'])
  cases a <;> cases b <;> simp_all [inputCoordinate]

theorem middleBoundary_at (i : Fin 3) (b : Bool) :
    middleBoundary i (inputCoordinate i b) (sourceCoordinate i b) ∈ (Φ).unstableSet p₁ := by
  rw [middleBoundary_unstable_iff]
  cases b
  · simpa [inputCoordinate, sourceCoordinate, sub_neg_eq_add, add_comm] using
      axisA_add_axisB_ne_zero i
  · simp only [inputCoordinate, sourceCoordinate, ite_true, neg_div]
    have hB := axisB_ne_zero i
    have hpivot : axisB i - -(axisA i / axisB i) * axisA i -
        (1 + -(axisA i / axisB i)) * (axisA i - axisB i) =
        (1 + (axisA i - axisB i) ^ 2) / axisB i := by
      field_simp [hB]
      nlinarith only [axis_unit i]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hB]
      ring
    · field_simp [hB]
      ring
    · rw [hpivot]
      exact div_ne_zero (by positivity) hB

theorem middleBoundary_phases (i : Fin 3) (u r : ℝ) :
    middleBoundary i u r ∈ (Φ).unstableSet p₁ ↔
      ∃ b : Bool, u = inputCoordinate i b ∧ r = sourceCoordinate i b := by
  constructor
  · intro h
    obtain ⟨h2, h3, _⟩ := (middleBoundary_unstable_iff i u r).1 h
    by_cases hu : 1 + u = 0
    · refine ⟨false, ?_, ?_⟩
      · change u = -1
        linarith only [hu]
      · change r = 0
        rwa [hu, zero_mul, add_zero] at h2
    · have hproduct : (1 + u) * (u * axisB i + axisA i) = 0 := by
        nlinarith only [congrArg (u * ·) h2, h3]
      have hz := (mul_eq_zero.mp hproduct).resolve_left hu
      refine ⟨true, ?_, ?_⟩
      · change u = -axisA i / axisB i
        exact (eq_div_iff (axisB_ne_zero i)).2 (by linarith only [hz])
      · change r = axisA i - axisB i
        linarith only [h2, hz]
  · rintro ⟨b, rfl, rfl⟩
    exact middleBoundary_at i b

/-- The determinant of the two homogeneous output normal equations
in the two physical coordinates at either incidence. -/
theorem middleNormalJacobian_ne_zero (i : Fin 3) (b : Bool) :
    axisB i * inputCoordinate i b - sourceCoordinate i b + axisA i ≠ 0 := by
  cases b
  · change axisB i * (-1) - 0 + axisA i ≠ 0
    intro h
    exact axisA_ne_axisB i (by linarith only [h])
  · change axisB i * (-axisA i / axisB i) - (axisA i - axisB i) + axisA i ≠ 0
    intro h
    have hcancel : axisB i * (-axisA i / axisB i) = -axisA i := by
      rw [mul_comm, div_mul_cancel₀ _ (axisB_ne_zero i)]
    exact axisA_ne_axisB i (by linarith only [h, hcancel])

end JainFirst.PaperFaithful.Pearl2.MiddleUnary
