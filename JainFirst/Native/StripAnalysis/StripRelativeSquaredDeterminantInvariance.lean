module

public import JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant
import all JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant
import all JainFirst.Native.StripAnalysis.StripRelativePairMaslov
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov

/-!
# Intrinsic degree of the relative boundary phase

Real changes of boundary frames preserve the squared determinant pointwise.
Independent axial unitary changes of the two ambient strip frames also cancel
pointwise. With literal common end frames, the same invariant equals the
integer Maslov index of the actual relative plane loop.
-/

public noncomputable section

open Matrix Matrix.UnitaryGroup TauCeti
open scoped unitInterval

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ

/-- Independent axial changes of the two ambient frames cancel from their
respective lower-to-upper boundary phases. -/
theorem stripPairSquaredDeterminant_axial_gauge {n : ℕ}
    (A B : Bool → ℝ → U n) (C D : ℝ → U n) :
    stripPairSquaredDeterminant (fun b s ↦ C s * A b s) (fun b s ↦ D s * B b s) =
      stripPairSquaredDeterminant A B := by
  have h (x y z : Circle) : (x * y) ^ 2 * ((x * z) ^ 2)⁻¹ = y ^ 2 * (z ^ 2)⁻¹ := by
    rw [mul_pow, mul_pow, _root_.mul_inv_rev]
    calc
      x ^ 2 * y ^ 2 * ((z ^ 2)⁻¹ * (x ^ 2)⁻¹) =
          (x ^ 2 * (x ^ 2)⁻¹) * (y ^ 2 * (z ^ 2)⁻¹) := by ac_rfl
      _ = _ := by simp
  funext s
  simp only [stripPairSquaredDeterminant, map_mul]
  have hB : ((detCircle (D s) * detCircle (B false s)) ^ 2)⁻¹ *
      (detCircle (D s) * detCircle (B true s)) ^ 2 =
      (detCircle (B false s) ^ 2)⁻¹ * detCircle (B true s) ^ 2 := by
    calc
      _ = (detCircle (D s) * detCircle (B true s)) ^ 2 *
          ((detCircle (D s) * detCircle (B false s)) ^ 2)⁻¹ := mul_comm _ _
      _ = _ := (h _ _ _).trans (mul_comm _ _)
  rw [h, mul_assoc, hB, ← mul_assoc]

/-- The degree is unchanged by replacing any of the four boundary frames with
another frame of the same actual plane. -/
theorem degree_stripRelativeSquaredDeterminantLoop_eq_of_planes {n : ℕ}
    (A B A' B' : Bool → ℝ → U n)
    (hA : ∀ b, Continuous (A b)) (hB : ∀ b, Continuous (B b))
    (hA' : ∀ b, Continuous (A' b)) (hB' : ∀ b, Continuous (B' b)) (R : ℝ)
    (hLeft : ∀ b, (A b (-R) : Mat n).realImage = (B b (-R) : Mat n).realImage)
    (hRight : ∀ b, (A b R : Mat n).realImage = (B b R : Mat n).realImage)
    (hLeft' : ∀ b, (A' b (-R) : Mat n).realImage = (B' b (-R) : Mat n).realImage)
    (hRight' : ∀ b, (A' b R : Mat n).realImage = (B' b R : Mat n).realImage)
    (hPlanesA : ∀ b s, (A b s : Mat n).realImage = (A' b s : Mat n).realImage)
    (hPlanesB : ∀ b s, (B b s : Mat n).realImage = (B' b s : Mat n).realImage) :
    Circle.degree (stripRelativeSquaredDeterminantLoop A B hA hB R hLeft hRight) =
      Circle.degree (stripRelativeSquaredDeterminantLoop A' B' hA' hB' R hLeft' hRight') := by
  apply Circle.degree_congr
  intro t
  simp only [stripRelativeSquaredDeterminantLoop_apply,
    stripPairSquaredDeterminant_eq_of_realImage_eq A B A' B' hPlanesA hPlanesB]

/-- The squared determinant degree is exactly the relative integer Maslov
index whenever the stronger common-frame condition has been arranged. -/
theorem degree_stripRelativeSquaredDeterminantLoop_eq_maslovIndex {n : ℕ}
    (A B : Bool → ℝ → U n) (hA : ∀ b, Continuous (A b)) (hB : ∀ b, Continuous (B b))
    (R : ℝ) (hLeft : ∀ b, A b (-R) = B b (-R)) (hRight : ∀ b, A b R = B b R) :
    Circle.degree (stripRelativeSquaredDeterminantLoop A B hA hB R
      (fun b ↦ congrArg (fun W : U n ↦ (W : Mat n).realImage) (hLeft b))
      (fun b ↦ congrArg (fun W : U n ↦ (W : Mat n).realImage) (hRight b))) =
      (stripRelativePairMaslovLoop A B hA hB R hLeft hRight).maslovIndex := by
  let F := stripRelativeFrame (stripPairRelativeFrame A) (stripPairRelativeFrame B) R
  have hF := continuous_stripRelativeFrame (stripPairRelativeFrame A) (stripPairRelativeFrame B)
    (continuous_stripPairRelativeFrame A hA) (continuous_stripPairRelativeFrame B hB) R
  have hFL : stripPairRelativeFrame A (-R) = stripPairRelativeFrame B (-R) := by
    simp only [stripPairRelativeFrame, hLeft]
  have hFR : stripPairRelativeFrame A R = stripPairRelativeFrame B R := by
    simp only [stripPairRelativeFrame, hRight]
  have hF01 : F 0 = F 1 :=
    (stripRelativeFrame_zero _ _ R hFL).trans (stripRelativeFrame_one _ _ R hFR).symm
  let d := unitaryFrameDeterminantLoop F hF hF01
  have hdeg : Circle.degree (stripRelativeSquaredDeterminantLoop A B hA hB R
      (fun b ↦ congrArg (fun W : U n ↦ (W : Mat n).realImage) (hLeft b))
      (fun b ↦ congrArg (fun W : U n ↦ (W : Mat n).realImage) (hRight b))) =
      Circle.degree (d.mul d) := by
    apply Circle.degree_congr
    intro t
    rw [stripRelativeSquaredDeterminantLoop_apply, stripPairSquaredDeterminant_eq_relativeFrame_sq]
    simp only [Path.mul_apply, d, unitaryFrameDeterminantLoop_apply, F, pow_two]
  rw [hdeg, Circle.degree_mul]
  change Circle.degree d + Circle.degree d = (unitaryFrameMaslovLoop F hF hF01).maslovIndex
  rw [maslovIndex_unitaryFrameMaslovLoop]
  change Circle.degree d + Circle.degree d = 2 * Circle.degree d
  ring

end JainFirst.Native.StripAnalysis
