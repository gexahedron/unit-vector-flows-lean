module

public import JainFirst.Native.StripAnalysis.StripDeterminantPhaseIndex
public import JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov

/-!
# Integer relative index for strip operators with common end frames

The weighted Cauchy--Riemann operators below have real lower boundary values and
the actual upper boundary planes `A(s) ℝⁿ` and `B(s) ℝⁿ`. Their two diagonal end
frames are the same. The existing determinant-phase formula therefore gives an
integer index difference equal to the Maslov index of the concrete relative
frame loop `B(s) A(s)⁻¹`.

The proof cancels the endpoint mode counts. In particular, it does not require
absolute gradings of the endpoints or a second excision theorem. It does not
identify this loop with the tangent determinant section of a capped native
strip; that geometric identification remains a separate input at the point
where the theorem is applied to a labelled relative homology class.
-/

public noncomputable section

open Matrix Matrix.UnitaryGroup TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal weighted strip operator with fixed real lower trace and the prescribed
unitary upper boundary curve. -/
abbrev stripUnitaryBoundaryOperator {n : ℕ} (A : ℝ → U n) (δ : ℝ) :=
  stripConstantPrincipal scalarStripDiagonalPrincipal δ
    (stripMatrixUpperPlanes fun s ↦ (A s : Mat n)) 4

/-- For actual completed strip operators with common diagonal ends, the entire integer
index difference is the Maslov index of the relative upper-frame loop. -/
theorem fredholm_index_difference_eq_relativeFrameMaslov
    {n : ℕ} (A B : ℝ → U (n + 1))
    (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Mat (n + 1))))
    (hB : ContDiff ℝ ∞ (fun s ↦ (B s : Mat (n + 1))))
    (l r : Fin (n + 1) → ℝ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hAL : ∀ s ≤ -R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-l i)))
    (hAR : ∀ s ≥ R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-r i)))
    (hBL : ∀ s ≤ -R, B s = unitaryTorusHom _ (fun i ↦ Circle.exp (-l i)))
    (hBR : ∀ s ≥ R, B s = unitaryTorusHom _ (fun i ↦ Circle.exp (-r i)))
    (hLeftGap : ∀ (i : Fin (n + 1)) (k : ℤ), δ < |scalarStripModeRate k + l i|)
    (hRightGap : ∀ (i : Fin (n + 1)) (k : ℤ), δ < |scalarStripModeRate k + r i|) :
    (stripUnitaryBoundaryOperator A δ).IsFredholm ∧
      (stripUnitaryBoundaryOperator B δ).IsFredholm ∧
      (stripUnitaryBoundaryOperator A δ).index -
          (stripUnitaryBoundaryOperator B δ).index =
        (stripRelativeFrameMaslovLoop A B
          (continuous_induced_rng.2 hA.continuous)
          (continuous_induced_rng.2 hB.continuous) R
          ((hAL (-R) le_rfl).trans (hBL (-R) le_rfl).symm)
          ((hAR R le_rfl).trans (hBR R le_rfl).symm)).maslovIndex := by
  obtain ⟨θA, kA, hθA, hPhaseA, hThetaAL, hThetaAR⟩ :=
    exists_normalized_stripDeterminantPhase A hA l r R hAL hAR
  obtain ⟨θB, kB, hθB, hPhaseB, hThetaBL, hThetaBR⟩ :=
    exists_normalized_stripDeterminantPhase B hB l r R hBL hBR
  have hIndexA := fredholm_index_stripMatrixUpperPlanes_of_determinant_phase
    A hA l r hR hδ hAL hAR hLeftGap hRightGap
    θA hθA hPhaseA kA hThetaAL hThetaAR
  have hIndexB := fredholm_index_stripMatrixUpperPlanes_of_determinant_phase
    B hB l r hR hδ hBL hBR hLeftGap hRightGap
    θB hθB hPhaseB kB hThetaBL hThetaBR
  refine ⟨hIndexA.1, hIndexB.1, ?_⟩
  rw [hIndexA.2, hIndexB.2]
  rw [maslovIndex_stripRelativeFrameMaslovLoop_of_phase A B
    (continuous_induced_rng.2 hA.continuous) (continuous_induced_rng.2 hB.continuous)
    R _ _ θA θB hθA.continuous hθB.continuous hPhaseA hPhaseB (2 * (kA - kB))]
  · ring
  · rw [hThetaAR R le_rfl, hThetaBR R le_rfl,
      hThetaAL (-R) le_rfl, hThetaBL (-R) le_rfl]
    push_cast
    ring

end JainFirst.Native.StripAnalysis
