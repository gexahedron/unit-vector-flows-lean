module

public import JainFirst.Native.StripAnalysis.StripRelativeHalfTurnIndex
public import JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant
import all JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant

/-!
# Integer strip index from the relative determinant-square loop

For a fixed real lower boundary, diagonal representatives of the common
upper end planes may differ by coordinate half-turns. The degree of the
actual relative determinant-square loop is the full operator index
difference. In particular, no matching orientation of the end frames is
required.
-/

public noncomputable section

open Matrix Matrix.UnitaryGroup TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A fixed real lower frame paired with the prescribed upper frame. -/
def stripUpperBoundaryFrames {n : ℕ} (A : ℝ → U n) (b : Bool) (s : ℝ) : U n :=
  if b then A s else 1

theorem continuous_stripUpperBoundaryFrames {n : ℕ} (A : ℝ → U n)
    (hA : Continuous A) (b : Bool) : Continuous (stripUpperBoundaryFrames A b) := by
  cases b
  · exact continuous_const
  · exact hA

/-- The actual relative determinant-square loop for a fixed real lower
boundary and two upper curves with common end planes. -/
@[expose]
def stripRelativeUpperSquaredDeterminantLoop {n : ℕ} (A B : ℝ → U n)
    (hA : Continuous A) (hB : Continuous B) (R : ℝ)
    (hLeft : (A (-R) : Mat n).realImage = (B (-R) : Mat n).realImage)
    (hRight : (A R : Mat n).realImage = (B R : Mat n).realImage) : Path (1 : Circle) 1 :=
  stripRelativeSquaredDeterminantLoop (stripUpperBoundaryFrames A) (stripUpperBoundaryFrames B)
    (continuous_stripUpperBoundaryFrames A hA) (continuous_stripUpperBoundaryFrames B hB) R
    (by intro b; cases b; exact rfl; exact hLeft)
    (by intro b; cases b; exact rfl; exact hRight)

/-- Half-turn changes of the relative determinant angle compute the degree
even when the individual endpoint frames do not agree. -/
theorem degree_stripRelativeUpperSquaredDeterminantLoop_of_phase {n : ℕ}
    (A B : ℝ → U n) (hA : Continuous A) (hB : Continuous B) (R : ℝ)
    (hLeft : (A (-R) : Mat n).realImage = (B (-R) : Mat n).realImage)
    (hRight : (A R : Mat n).realImage = (B R : Mat n).realImage)
    (θA θB : ℝ → ℝ) (hθA : Continuous θA) (hθB : Continuous θB)
    (hPhaseA : ∀ s, Circle.exp (-θA s) = detCircle (A s))
    (hPhaseB : ∀ s, Circle.exp (-θB s) = detCircle (B s))
    (k : ℤ)
    (hChange : (θA R - θB R) - (θA (-R) - θB (-R)) = k * Real.pi) :
    Circle.degree (stripRelativeUpperSquaredDeterminantLoop A B hA hB R hLeft hRight) = k := by
  unfold stripRelativeUpperSquaredDeterminantLoop
  refine degree_stripRelativeSquaredDeterminantLoop_of_phase _ _ _ _ _ _ _
    (fun s ↦ θA s - θB s) (hθA.sub hθB) ?_ k hChange
  intro s
  have hrel : Circle.exp (θA s - θB s) = (detCircle (A s))⁻¹ * detCircle (B s) := by
    rw [← hPhaseA s, ← hPhaseB s, Circle.exp_neg, Circle.exp_neg, inv_inv,
      Circle.exp_sub, div_eq_mul_inv]
  rw [two_mul, Circle.exp_add, hrel]
  simp [stripPairSquaredDeterminant, stripUpperBoundaryFrames,
    pow_two, mul_comm, mul_left_comm, mul_assoc]

/-- The actual integer Fredholm index difference equals the degree of the
frame-independent relative determinant-square loop. The diagonal endpoints
represent the same planes but may differ by arbitrary coordinate half-turns. -/
theorem fredholm_index_difference_eq_squaredDeterminant_degree_of_halfTurns
    {n : ℕ} (A B : ℝ → U (n + 1))
    (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Mat (n + 1))))
    (hB : ContDiff ℝ ∞ (fun s ↦ (B s : Mat (n + 1))))
    (l r : Fin (n + 1) → ℝ) (m k : Fin (n + 1) → ℤ)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hAL : ∀ s ≤ -R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-l i)))
    (hAR : ∀ s ≥ R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-r i)))
    (hBL : ∀ s ≤ -R, B s = unitaryTorusHom _
      (fun i ↦ Circle.exp (-(l i + (m i : ℝ) * Real.pi))))
    (hBR : ∀ s ≥ R, B s = unitaryTorusHom _
      (fun i ↦ Circle.exp (-(r i + (k i : ℝ) * Real.pi))))
    (hLeftGap : ∀ (i : Fin (n + 1)) (j : ℤ), δ < |scalarStripModeRate j + l i|)
    (hRightGap : ∀ (i : Fin (n + 1)) (j : ℤ), δ < |scalarStripModeRate j + r i|)
    (hLeftPlane : (A (-R) : Mat (n + 1)).realImage = (B (-R) : Mat (n + 1)).realImage)
    (hRightPlane : (A R : Mat (n + 1)).realImage = (B R : Mat (n + 1)).realImage) :
    (stripUnitaryBoundaryOperator A δ).IsFredholm ∧
      (stripUnitaryBoundaryOperator B δ).IsFredholm ∧
      (stripUnitaryBoundaryOperator A δ).index -
          (stripUnitaryBoundaryOperator B δ).index =
        Circle.degree (stripRelativeUpperSquaredDeterminantLoop A B
          (continuous_induced_rng.2 hA.continuous)
          (continuous_induced_rng.2 hB.continuous) R hLeftPlane hRightPlane) := by
  obtain ⟨θA, θB, hθA, hθB, hPhaseA, hPhaseB, hFA, hFB, hChange⟩ :=
    exists_phases_index_difference_of_diagonal_halfTurns A B hA hB l r m k
      hR hδ hAL hAR hBL hBR hLeftGap hRightGap
  refine ⟨hFA, hFB, ?_⟩
  exact (degree_stripRelativeUpperSquaredDeterminantLoop_of_phase A B
    (continuous_induced_rng.2 hA.continuous) (continuous_induced_rng.2 hB.continuous)
    R hLeftPlane hRightPlane θA θB hθA.continuous hθB.continuous
    hPhaseA hPhaseB _ hChange).symm

end JainFirst.Native.StripAnalysis
