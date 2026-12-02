module

public import JainFirst.Native.StripAnalysis.StripRelativeMaslovIndex
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes

/-!
# Relative strip index with half-turn differences at the ends

Changing a diagonal endpoint angle by an integral multiple of π leaves its
real boundary plane unchanged. The resulting integer shift of the scalar
mode count is exactly the corresponding shift of the determinant angle.
Thus a relative determinant-square formula does not require the endpoint
frames to agree, or their orientations to agree.
-/

public noncomputable section

open Matrix Matrix.UnitaryGroup TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem scalarStripGap_add_halfTurns {δ θ : ℝ}
    (h : ∀ j : ℤ, δ < |scalarStripModeRate j + θ|) (m j : ℤ) :
    δ < |scalarStripModeRate j + (θ + (m : ℝ) * Real.pi)| := by
  have heq : scalarStripModeRate j + (θ + (m : ℝ) * Real.pi) =
      scalarStripModeRate (j + m) + θ := by
    simp only [scalarStripModeRate, Int.cast_add]
    ring
  rw [heq]
  exact h (j + m)

private theorem floor_halfTurn (a : ℝ) (m : ℤ) :
    ⌊-(a + (m : ℝ) * Real.pi) / Real.pi⌋ = ⌊-a / Real.pi⌋ - m := by
  rw [show -(a + (m : ℝ) * Real.pi) / Real.pi = -a / Real.pi - (m : ℝ) by
    field_simp [Real.pi_ne_zero]
    ring, Int.floor_sub_intCast]

private theorem stripIndex_floor_halfTurns {n : ℕ} (l r : Fin n → ℝ)
    (m k : Fin n → ℤ) :
    (∑ i, (⌊-l i / Real.pi⌋ - ⌊-r i / Real.pi⌋)) -
      (∑ i, (⌊-(l i + (m i : ℝ) * Real.pi) / Real.pi⌋ -
        ⌊-(r i + (k i : ℝ) * Real.pi) / Real.pi⌋)) =
      (∑ i, m i) - ∑ i, k i := by
  simp_rw [floor_halfTurn]
  simp only [Finset.sum_sub_distrib]
  ring

private theorem stripPhase_halfTurns {n : ℕ} (l r : Fin n → ℝ)
    (m k : Fin n → ℤ) (kA kB : ℤ) :
    (((∑ i, r i) + kA * (2 * Real.pi)) -
      ((∑ i, (r i + (k i : ℝ) * Real.pi)) + kB * (2 * Real.pi))) -
      ((∑ i, l i) - ∑ i, (l i + (m i : ℝ) * Real.pi)) =
      (((∑ i, m i) - (∑ i, k i) + 2 * (kA - kB) : ℤ) : ℝ) * Real.pi := by
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast
  ring

/-- Normalized determinant angles compute the exact relative index even when
the actual endpoint frames differ by coordinate half-turns. The spectral
gap is needed only for one representative of each common endpoint plane. -/
theorem exists_phases_index_difference_of_diagonal_halfTurns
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
    (hRightGap : ∀ (i : Fin (n + 1)) (j : ℤ), δ < |scalarStripModeRate j + r i|) :
    ∃ θA θB : ℝ → ℝ,
      ContDiff ℝ ∞ θA ∧ ContDiff ℝ ∞ θB ∧
      (∀ s, Circle.exp (-θA s) = detCircle (A s)) ∧
      (∀ s, Circle.exp (-θB s) = detCircle (B s)) ∧
      (stripUnitaryBoundaryOperator A δ).IsFredholm ∧
      (stripUnitaryBoundaryOperator B δ).IsFredholm ∧
      (θA R - θB R) - (θA (-R) - θB (-R)) =
        (((stripUnitaryBoundaryOperator A δ).index -
          (stripUnitaryBoundaryOperator B δ).index : ℤ) : ℝ) * Real.pi := by
  obtain ⟨θA, kA, hθA, hPhaseA, hThetaAL, hThetaAR⟩ :=
    exists_normalized_stripDeterminantPhase A hA l r R hAL hAR
  obtain ⟨θB, kB, hθB, hPhaseB, hThetaBL, hThetaBR⟩ :=
    exists_normalized_stripDeterminantPhase B hB
      (fun i ↦ l i + (m i : ℝ) * Real.pi)
      (fun i ↦ r i + (k i : ℝ) * Real.pi) R hBL hBR
  have hIA := fredholm_index_stripMatrixUpperPlanes_of_determinant_phase
    A hA l r hR hδ hAL hAR hLeftGap hRightGap
    θA hθA hPhaseA kA hThetaAL hThetaAR
  have hIB := fredholm_index_stripMatrixUpperPlanes_of_determinant_phase
    B hB (fun i ↦ l i + (m i : ℝ) * Real.pi)
    (fun i ↦ r i + (k i : ℝ) * Real.pi) hR hδ hBL hBR
    (fun i j ↦ scalarStripGap_add_halfTurns (hLeftGap i) (m i) j)
    (fun i j ↦ scalarStripGap_add_halfTurns (hRightGap i) (k i) j)
    θB hθB hPhaseB kB hThetaBL hThetaBR
  refine ⟨θA, θB, hθA, hθB, hPhaseA, hPhaseB, hIA.1, hIB.1, ?_⟩
  rw [hThetaAR R le_rfl, hThetaBR R le_rfl,
    hThetaAL (-R) le_rfl, hThetaBL (-R) le_rfl,
    stripPhase_halfTurns l r m k kA kB, hIA.2, hIB.2]
  congr 2
  calc
    _ = ((∑ i, (⌊-l i / Real.pi⌋ - ⌊-r i / Real.pi⌋)) -
        (∑ i, (⌊-(l i + (m i : ℝ) * Real.pi) / Real.pi⌋ -
          ⌊-(r i + (k i : ℝ) * Real.pi) / Real.pi⌋))) + 2 * (kA - kB) := by
      rw [stripIndex_floor_halfTurns]
    _ = _ := by ring

end JainFirst.Native.StripAnalysis
