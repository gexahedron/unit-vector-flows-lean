module

public import JainFirst.CornerAngleGap
import all JainFirst.CornerAngleGap
import all JainFirst.CornerHolomorphicPower

/-! The cap rotations on the two signs of the original cylindrical ends. -/

public noncomputable section

open Complex Set

namespace JainFirst.CornerCap

open JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- In the original lower-to-upper strip convention, an input uses the
complement of the output angle. The input filling variable reverses the sides. -/
def signedCornerAngle (δ : ℝ) (out : Bool) : ℝ :=
  if out then -(Real.pi * fourCornerExponent δ) else Real.pi + Real.pi * fourCornerExponent δ

theorem signedCornerAngle_mem_gap {δ : ℝ} (hδ : δ < Real.pi / 4) (out : Bool) :
    signedCornerAngle δ out ∈ Ioo δ (Real.pi - δ) := by
  cases out
  · have h := fourCornerAngle_mem_gap hδ
    change Real.pi + Real.pi * fourCornerExponent δ ∈ Ioo δ (Real.pi - δ)
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · simpa only [signedCornerAngle, ite_true] using fourCornerAngle_mem_gap hδ

/-- The literal scalar on the upper plane. On the input the additional minus
sign must be retained on oriented frames. -/
theorem exp_neg_signedCornerAngle (δ : ℝ) (out : Bool) :
    Complex.exp ((-(signedCornerAngle δ out) : ℝ) * I) =
      if out then Complex.exp ((Real.pi * fourCornerExponent δ : ℝ) * I)
      else -Complex.exp ((-(Real.pi * fourCornerExponent δ) : ℝ) * I) := by
  cases out
  · change Complex.exp ((-(Real.pi + Real.pi * fourCornerExponent δ) : ℝ) * I) =
      -Complex.exp ((-(Real.pi * fourCornerExponent δ) : ℝ) * I)
    have h : (((-(Real.pi + Real.pi * fourCornerExponent δ) : ℝ) : ℂ) * I) =
        -((Real.pi : ℂ) * I) + ((-(Real.pi * fourCornerExponent δ) : ℝ) * I) := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  · simp [signedCornerAngle]

/-- The simultaneous angle deformation for either end sign stays off the original
weighted spectrum, with the integer shift and its orientation sign included. -/
theorem exists_normalized_signedCornerAngle_homotopy {δ q : ℝ} (hδ : δ < Real.pi / 4)
    (hGap : ∀ j : ℤ, δ < |scalarStripModeRate j + q|) (out : Bool) :
    ∃ (m : ℤ) (q₀ : ℝ), q = q₀ + (m : ℝ) * Real.pi ∧
      q₀ ∈ Ioo δ (Real.pi - δ) ∧ Real.sin q = (-1 : ℝ) ^ m * Real.sin q₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : ℤ,
        δ < |scalarStripModeRate j + ((1 - t) * q₀ + t * signedCornerAngle δ out)| := by
  obtain ⟨m, q₀, hEq, h₀, hSin, _⟩ := exists_normalized_cornerAngle_homotopy hδ hGap
  refine ⟨m, q₀, hEq, h₀, hSin, fun t ht j ↦ ?_⟩
  apply scalarModeGap_of_angle_mem _ j
  exact (convex_Ioo δ (Real.pi - δ)) h₀ (signedCornerAngle_mem_gap hδ out)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end JainFirst.CornerCap
