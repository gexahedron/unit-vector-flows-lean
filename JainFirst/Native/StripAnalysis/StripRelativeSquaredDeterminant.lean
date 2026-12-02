module

public import JainFirst.Native.StripAnalysis.StripRelativePairMaslov
import all JainFirst.Native.StripAnalysis.StripRelativePairMaslov
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov

/-!
# Relative determinant-square loops with common end planes

The squared determinant of a unitary frame depends only on its real image.
Consequently two pairs of boundary plane curves with common end planes define
an actual loop in the circle, without a choice of compatible end orientations.
When common end frames have been chosen, its degree is the relative Maslov
index already used by the completed operator formula.
-/

public noncomputable section

open Matrix Matrix.UnitaryGroup TauCeti
open scoped unitInterval

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ

/-- Squaring the determinant removes the real orthogonal choice of frame. -/
theorem detCircle_sq_eq_of_realImage_eq {n : ℕ} (A B : U n)
    (hPlane : (A : Mat n).realImage = (B : Mat n).realImage) :
    detCircle A ^ 2 = detCircle B ^ 2 := by
  have hL := Matrix.isMaximalTotallyReal_realImage_iff.2 (UnitaryGroup.det_isUnit A).ne_zero
  apply Subtype.ext
  simp only [Circle.coe_pow, coe_detCircle]
  exact (maslovPhase_eq_det_sq A hL rfl).symm.trans
    (maslovPhase_eq_det_sq B hL hPlane)

/-- The boundary phase of the first strip minus that of the second, with the
upper boundary traversed in the reverse direction. -/
def stripPairSquaredDeterminant {n : ℕ} (A B : Bool → ℝ → U n) (s : ℝ) : Circle :=
  detCircle (A false s) ^ 2 * (detCircle (A true s) ^ 2)⁻¹ *
    (detCircle (B false s) ^ 2)⁻¹ * detCircle (B true s) ^ 2

theorem stripPairSquaredDeterminant_eq_relativeFrame_sq {n : ℕ}
    (A B : Bool → ℝ → U n) (R : ℝ) (t : I) :
    stripPairSquaredDeterminant A B (stripFrameTime R t) =
      detCircle (stripRelativeFrame (stripPairRelativeFrame A)
        (stripPairRelativeFrame B) R t) ^ 2 := by
  simp [stripPairSquaredDeterminant, stripRelativeFrame, stripPairRelativeFrame,
    map_mul, map_inv, mul_pow, inv_pow, mul_comm, mul_left_comm, mul_assoc]

theorem continuous_stripPairSquaredDeterminant {n : ℕ} (A B : Bool → ℝ → U n)
    (hA : ∀ b, Continuous (A b)) (hB : ∀ b, Continuous (B b)) :
    Continuous (stripPairSquaredDeterminant A B) := by
  exact (((continuous_detCircle.comp (hA false)).pow 2).mul
    ((continuous_detCircle.comp (hA true)).pow 2).inv).mul
    ((continuous_detCircle.comp (hB false)).pow 2).inv |>.mul
    ((continuous_detCircle.comp (hB true)).pow 2)

/-- The relative squared determinant is one wherever the two boundary planes
agree. Equality of the actual frames is unnecessary. -/
theorem stripPairSquaredDeterminant_eq_one {n : ℕ} (A B : Bool → ℝ → U n) (s : ℝ)
    (hPlane : ∀ b, (A b s : Mat n).realImage = (B b s : Mat n).realImage) :
    stripPairSquaredDeterminant A B s = 1 := by
  unfold stripPairSquaredDeterminant
  rw [detCircle_sq_eq_of_realImage_eq _ _ (hPlane false),
    detCircle_sq_eq_of_realImage_eq _ _ (hPlane true)]
  simp [mul_comm, mul_left_comm]

/-- This scalar function depends only on the four actual plane curves. -/
theorem stripPairSquaredDeterminant_eq_of_realImage_eq {n : ℕ}
    (A B A' B' : Bool → ℝ → U n)
    (hA : ∀ b s, (A b s : Mat n).realImage = (A' b s : Mat n).realImage)
    (hB : ∀ b s, (B b s : Mat n).realImage = (B' b s : Mat n).realImage) :
    stripPairSquaredDeterminant A B = stripPairSquaredDeterminant A' B' := by
  funext s
  unfold stripPairSquaredDeterminant
  rw [detCircle_sq_eq_of_realImage_eq _ _ (hA false s),
    detCircle_sq_eq_of_realImage_eq _ _ (hA true s),
    detCircle_sq_eq_of_realImage_eq _ _ (hB false s),
    detCircle_sq_eq_of_realImage_eq _ _ (hB true s)]

/-- The actual circle loop for two strips with the same end planes. -/
@[expose]
def stripRelativeSquaredDeterminantLoop {n : ℕ} (A B : Bool → ℝ → U n)
    (hA : ∀ b, Continuous (A b)) (hB : ∀ b, Continuous (B b)) (R : ℝ)
    (hLeft : ∀ b, (A b (-R) : Mat n).realImage = (B b (-R) : Mat n).realImage)
    (hRight : ∀ b, (A b R : Mat n).realImage = (B b R : Mat n).realImage) : Path (1 : Circle) 1 where
  toFun t := stripPairSquaredDeterminant A B (stripFrameTime R t)
  continuous_toFun := (continuous_stripPairSquaredDeterminant A B hA hB).comp
    (continuous_stripFrameTime R)
  source' := by
    rw [stripFrameTime_zero]
    exact stripPairSquaredDeterminant_eq_one A B (-R) hLeft
  target' := by
    rw [stripFrameTime_one]
    exact stripPairSquaredDeterminant_eq_one A B R hRight

@[simp]
theorem stripRelativeSquaredDeterminantLoop_apply {n : ℕ} (A B : Bool → ℝ → U n)
    (hA : ∀ b, Continuous (A b)) (hB : ∀ b, Continuous (B b)) (R : ℝ)
    (hLeft : ∀ b, (A b (-R) : Mat n).realImage = (B b (-R) : Mat n).realImage)
    (hRight : ∀ b, (A b R : Mat n).realImage = (B b R : Mat n).realImage) (t : I) :
    stripRelativeSquaredDeterminantLoop A B hA hB R hLeft hRight t =
      stripPairSquaredDeterminant A B (stripFrameTime R t) := rfl

/-- An actual determinant phase computes the integer degree of the relative
loop. Its increment is measured in half-turns before the determinant is squared. -/
theorem degree_stripRelativeSquaredDeterminantLoop_of_phase {n : ℕ}
    (A B : Bool → ℝ → U n) (hA : ∀ b, Continuous (A b)) (hB : ∀ b, Continuous (B b))
    (R : ℝ)
    (hLeft : ∀ b, (A b (-R) : Mat n).realImage = (B b (-R) : Mat n).realImage)
    (hRight : ∀ b, (A b R : Mat n).realImage = (B b R : Mat n).realImage)
    (θ : ℝ → ℝ) (hθ : Continuous θ)
    (hPhase : ∀ s, Circle.exp (2 * θ s) = stripPairSquaredDeterminant A B s)
    (k : ℤ) (hChange : θ R - θ (-R) = k * Real.pi) :
    Circle.degree (stripRelativeSquaredDeterminantLoop A B hA hB R hLeft hRight) = k := by
  apply Circle.degree_eq_of_sub_eq _
    (θ := fun t ↦ 2 * θ (stripFrameTime R t))
    (continuous_const.mul (hθ.comp (continuous_stripFrameTime R)))
  · intro t
    exact hPhase (stripFrameTime R t)
  · simpa only [stripFrameTime_zero, stripFrameTime_one] using
      (show 2 * θ R - 2 * θ (-R) = (k : ℝ) * (2 * Real.pi) by linarith [hChange])

end JainFirst.Native.StripAnalysis
