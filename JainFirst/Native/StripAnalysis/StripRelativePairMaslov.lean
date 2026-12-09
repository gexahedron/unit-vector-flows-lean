module

public import JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov
import Mathlib.Tactic.Group

/-!
# Relative Maslov loops for two moving boundary planes

For a pair of boundary frames the upper frame is first expressed in the lower
frame. Two such pairs with the same end frames determine a concrete loop of
totally real planes. Its Maslov index is unchanged by a common left and right
unitary normalization. Thus the diagonalization of the common ends can be
removed from the relative index formula.
-/

public noncomputable section

open Matrix Matrix.UnitaryGroup TauCeti
open scoped unitInterval

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ

/-- The upper boundary frame expressed in the lower boundary frame. -/
def stripPairRelativeFrame {n : ℕ} (A : Bool → ℝ → U n) (s : ℝ) : U n :=
  (A false s)⁻¹ * A true s

theorem continuous_stripPairRelativeFrame {n : ℕ} (A : Bool → ℝ → U n)
    (hA : ∀ b, Continuous (A b)) : Continuous (stripPairRelativeFrame A) :=
  (hA false).inv.mul (hA true)

/-- Pointwise equality of the actual determinant loops suffices for equality of
the integer Maslov indices. -/
theorem maslovIndex_unitaryFrameMaslovLoop_eq_of_det {n : ℕ}
    (A B : I → U n) (hA : Continuous A) (hB : Continuous B)
    (hA01 : A 0 = A 1) (hB01 : B 0 = B 1)
    (hDet : ∀ t, detCircle (A t) = detCircle (B t)) :
    (unitaryFrameMaslovLoop A hA hA01).maslovIndex =
      (unitaryFrameMaslovLoop B hB hB01).maslovIndex := by
  rw [maslovIndex_unitaryFrameMaslovLoop, maslovIndex_unitaryFrameMaslovLoop]
  congr 1
  exact Circle.degree_congr _ _ hDet

/-- Common left and right factors change the relative frame by conjugation,
and therefore leave its determinant unchanged. -/
theorem det_stripRelativeFrame_common_normalization {n : ℕ}
    (A B L C : ℝ → U n) (R : ℝ) (t : I) :
    detCircle (stripRelativeFrame (fun s ↦ L s * A s * C s)
      (fun s ↦ L s * B s * C s) R t) =
      detCircle (stripRelativeFrame A B R t) := by
  simp [stripRelativeFrame, map_mul, map_inv, mul_left_comm, mul_assoc]

/-- The concrete relative Maslov index is independent of a common smooth
normalization of both boundary curves. Only continuity is needed here. -/
theorem maslovIndex_stripRelativeFrame_common_normalization {n : ℕ}
    (A B L C : ℝ → U n)
    (hA : Continuous A) (hB : Continuous B) (hL : Continuous L) (hC : Continuous C)
    (R : ℝ) (hLeft : A (-R) = B (-R)) (hRight : A R = B R) :
    (stripRelativeFrameMaslovLoop
      (fun s ↦ L s * A s * C s) (fun s ↦ L s * B s * C s)
      ((hL.mul hA).mul hC) ((hL.mul hB).mul hC) R
      (by rw [hLeft]) (by rw [hRight])).maslovIndex =
      (stripRelativeFrameMaslovLoop A B hA hB R hLeft hRight).maslovIndex := by
  apply maslovIndex_unitaryFrameMaslovLoop_eq_of_det
  exact det_stripRelativeFrame_common_normalization A B L C R

/-- The relative loop for two strips with two moving boundary frames. Its
orientation agrees with reversal of the upper edge of the first strip. -/
def stripRelativePairMaslovLoop {n : ℕ} (A B : Bool → ℝ → U n)
    (hA : ∀ b, Continuous (A b)) (hB : ∀ b, Continuous (B b)) (R : ℝ)
    (hLeft : ∀ b, A b (-R) = B b (-R)) (hRight : ∀ b, A b R = B b R) :
    TotallyRealLoop (EuclideanSpace ℂ (Fin n)) :=
  stripRelativeFrameMaslovLoop (stripPairRelativeFrame A) (stripPairRelativeFrame B)
    (continuous_stripPairRelativeFrame A hA) (continuous_stripPairRelativeFrame B hB) R
    (by simp only [stripPairRelativeFrame, hLeft])
    (by simp only [stripPairRelativeFrame, hRight])

@[simp]
theorem stripRelativePairMaslovLoop_apply {n : ℕ} (A B : Bool → ℝ → U n)
    (hA : ∀ b, Continuous (A b)) (hB : ∀ b, Continuous (B b)) (R : ℝ)
    (hLeft : ∀ b, A b (-R) = B b (-R)) (hRight : ∀ b, A b R = B b R) (t : I) :
    stripRelativePairMaslovLoop A B hA hB R hLeft hRight t =
      (((B false (stripFrameTime R t))⁻¹ * B true (stripFrameTime R t) *
        (A true (stripFrameTime R t))⁻¹ * A false (stripFrameTime R t) : U n) :
        Matrix (Fin n) (Fin n) ℂ).realImage := by
  rw [stripRelativePairMaslovLoop, stripRelativeFrameMaslovLoop_apply]
  simp only [stripRelativeFrame, stripPairRelativeFrame, _root_.mul_inv_rev, inv_inv, mul_assoc]

end JainFirst.Native.StripAnalysis
