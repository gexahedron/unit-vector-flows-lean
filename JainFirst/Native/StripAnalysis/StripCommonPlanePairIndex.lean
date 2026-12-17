module

public import JainFirst.Native.StripAnalysis.StripUnitaryPairNormalization
public import JainFirst.Native.StripAnalysis.StripCommonPlaneEndFactor
public import JainFirst.Native.StripAnalysis.StripRelativeHalfTurnIndex
public import JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant
public import JainFirst.Native.StripAnalysis.StripRelativeUnitaryPairIndex
import all JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant

/-!
# Integer relative index from common endpoint planes

For two weighted strip operators with both boundaries moving, equality of the
endpoint planes suffices for the full relative integer index formula. The chosen
unitary end frames may differ by arbitrary real orthogonal matrices. Their
orientation signs enter the diagonal normal forms as half-turns and cancel in
the degree of the actual relative squared determinant.
-/

public noncomputable section

open Matrix Matrix.UnitaryGroup TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual integer index difference of two completed strip operators is the
degree of their actual relative squared determinant. Only the end planes must
agree; no matching frame orientation or absolute endpoint grading is assumed. -/
theorem index_difference_stripUnitaryPair_eq_squaredDeterminant_degree_of_commonPlanes
    {n : ℕ} (A B : Bool → ℝ → U (n + 1))
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat (n + 1))))
    (hB : ∀ b, ContDiff ℝ ∞ (fun s ↦ (B b s : Mat (n + 1))))
    (W Z : Bool → Bool → U (n + 1)) {R ε δ : ℝ}
    (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hATail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hBTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → B b s = Z b d)
    (hPlanes : ∀ b d, (W b d : Mat (n + 1)).realImage = (Z b d : Mat (n + 1)).realImage)
    (hTrans : ∀ d, Disjoint (realSubspace (Fin (n + 1)))
      (((W false d)⁻¹ * W true d : U (n + 1)) : Mat (n + 1)).realImage)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible)
    (hFredA : (stripUnitaryPairOperator A δ).IsFredholm)
    (hFredB : (stripUnitaryPairOperator B δ).IsFredholm) :
    (stripUnitaryPairOperator A δ).index - (stripUnitaryPairOperator B δ).index =
      Circle.degree (stripRelativeSquaredDeterminantLoop A B
        (fun b ↦ continuous_induced_rng.2 (hA b).continuous)
        (fun b ↦ continuous_induced_rng.2 (hB b).continuous) (max R 1)
        (fun b ↦ by
          rw [hATail b false (-(max R 1)) (neg_le_neg (le_max_left R 1)),
            hBTail b false (-(max R 1)) (neg_le_neg (le_max_left R 1))]
          exact hPlanes b false)
        (fun b ↦ by
          rw [hATail b true (max R 1) (le_max_left R 1),
            hBTail b true (max R 1) (le_max_left R 1)]
          exact hPlanes b true)) := by
  classical
  choose L K L' K' q m hL hK hL' hK' hFactor hFactor' using fun d ↦
    exists_commonPlane_oriented_end_factors (W false d) (W true d) (Z false d) (Z true d)
      (hPlanes false d) (hPlanes true d) (hTrans d)
  obtain ⟨NA, hNA, hNAEnd, _, hIA, hDetA, hGap⟩ :=
    exists_stripUnitaryPair_diagonal_normalization A hA W L K q hL hK hFactor hδ hATail hFredA
  let q' (d : Bool) (i : Fin (n + 1)) := q d i + Real.pi * (m d i : ℝ)
  obtain ⟨NB, hNB, hNBEnd, _, hIB, hDetB, _⟩ :=
    exists_stripUnitaryPair_diagonal_normalization B hB Z L' K' q' hL' hK' hFactor' hδ hBTail hFredB
  have hr : 0 < max R 1 := (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_right R 1)
  obtain ⟨θA, θB, hθA, hθB, hPhaseA, hPhaseB, _, _, hChange⟩ :=
    exists_phases_index_difference_of_diagonal_halfTurns NA NB hNA hNB
      (q false) (q true) (m false) (m true) hr hδ
      (hNAEnd false) (hNAEnd true)
      (by intro s hs; simpa only [q', mul_comm Real.pi] using hNBEnd false s hs)
      (by intro s hs; simpa only [q', mul_comm Real.pi] using hNBEnd true s hs)
      (hGap ε hδε hInv false) (hGap ε hδε hInv true)
  rw [hIA, hIB] at hChange
  symm
  apply degree_stripRelativeSquaredDeterminantLoop_of_phase A B
    (fun b ↦ continuous_induced_rng.2 (hA b).continuous)
    (fun b ↦ continuous_induced_rng.2 (hB b).continuous)
    (max R 1) _ _ (fun s ↦ θA s - θB s) (hθA.continuous.sub hθB.continuous)
    ?_ _ hChange
  intro s
  have hPhase : Circle.exp (θA s - θB s) = (detCircle (NA s))⁻¹ * detCircle (NB s) := by
    rw [← hPhaseA s, ← hPhaseB s, Circle.exp_neg, Circle.exp_neg, inv_inv,
      Circle.exp_sub, div_eq_mul_inv]
  rw [two_mul, Circle.exp_add, hPhase, ← pow_two, mul_pow, inv_pow, hDetA, hDetB]
  simp only [stripPairSquaredDeterminant, map_mul, map_inv, mul_pow, inv_pow,
    _root_.mul_inv_rev, inv_inv]
  simp only [mul_comm, mul_left_comm, mul_assoc]

end JainFirst.Native.StripAnalysis
