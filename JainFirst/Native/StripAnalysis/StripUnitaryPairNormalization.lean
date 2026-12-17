module

public import JainFirst.Native.StripAnalysis.StripRelativeMaslovIndex
public import JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
public import JainFirst.Native.StripAnalysis.StripCommonBoundaryFrames
import all JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
import all JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge
import Mathlib.Tactic.Group

/-!
# Concrete diagonal normalization of a pair of boundary curves

Prescribed real orientation-preserving end factors extend over the length
coordinate. Their actual axial gauge carries the two-boundary operator to a
fixed-real-lower-boundary operator without changing its Fredholm index. The
squared determinant is unchanged pointwise, independently of the selected
orthogonal interpolations. The diagonal end spectral gap follows from the
invertibility of the original constant end models when that is available.
-/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000

local notation "Vec" n:max => (Fin n → ℂ)
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Actual normalization of the completed operator with prescribed diagonal
end factors. End invertibility is used only in the final spectral-gap
implication; it is unnecessary for the construction or the index identity. -/
theorem exists_stripUnitaryPair_diagonal_normalization
    {n : ℕ} (A : Bool → ℝ → U (n + 1))
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat (n + 1))))
    (W : Bool → Bool → U (n + 1))
    (L K : Bool → O (n + 1)) (q : Bool → Fin (n + 1) → ℝ)
    (hL : ∀ d, (L d : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1)
    (hK : ∀ d, (K d : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1)
    (hFactor : ∀ d, (W false d)⁻¹ * W true d = stripOrthogonalComplexification (L d) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-q d i)) * stripOrthogonalComplexification (K d))
    {R δ : ℝ} (hδ : 0 ≤ δ)
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hFred : (stripConstantPrincipal scalarStripDiagonalPrincipal δ
      (stripUnitaryPairPlanes A) 4).IsFredholm) :
    ∃ N : ℝ → U (n + 1),
      ContDiff ℝ ∞ (fun s ↦ (N s : Mat (n + 1))) ∧
      (∀ (d : Bool) s, (if d then max R 1 ≤ s else s ≤ -(max R 1)) →
        N s = unitaryTorusHom _ (fun i ↦ Circle.exp (-q d i))) ∧
      (stripUnitaryBoundaryOperator N δ).IsFredholm ∧
      (stripUnitaryBoundaryOperator N δ).index =
        (stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes A) 4).index ∧
      (∀ s, detCircle (N s) ^ 2 = detCircle ((A false s)⁻¹ * A true s) ^ 2) ∧
      (∀ ε : ℝ, δ < ε →
        (∀ (d : Bool) (η : ℝ), |η| < ε →
          (stripConstantPrincipal scalarStripDiagonalPrincipal η
            (stripUnitaryPairPlanes fun b _ ↦ W b d) 4).IsInvertible) →
        ∀ (d : Bool) (i : Fin (n + 1)) (j : ℤ), δ < |scalarStripModeRate j + q d i|) := by
  classical
  obtain ⟨O₁, hO₁, hO₁L, hO₁R⟩ := exists_smooth_stripOrthogonal_plateau
    (L false) (L true) (hL false) (hL true)
  obtain ⟨O₂, hO₂, hO₂L, hO₂R⟩ := exists_smooth_stripOrthogonal_plateau
    (K false) (K true) (hK false) (hK true)
  let C₁ (s : ℝ) := stripOrthogonalComplexification (O₁ s)
  let C₂ (s : ℝ) := stripOrthogonalComplexification (O₂ s)
  let M (s : ℝ) := (C₁ s)⁻¹ * (A false s)⁻¹
  let N (s : ℝ) := M s * A true s * (C₂ s)⁻¹
  let M₀ (d : Bool) := (stripOrthogonalComplexification (L d))⁻¹ * (W false d)⁻¹
  let N₀ (d : Bool) := unitaryTorusHom (Fin (n + 1)) (fun i ↦ Circle.exp (-q d i))
  let r := max R 1
  have hC₁ := contDiff_stripOrthogonalComplexification hO₁
  have hC₂ := contDiff_stripOrthogonalComplexification hO₂
  have hM : ContDiff ℝ ∞ (fun s ↦ (M s : Mat (n + 1))) :=
    contDiff_complexMatrix_mul (contDiff_unitaryMatrix_inv hC₁) (contDiff_unitaryMatrix_inv (hA false))
  have hN : ContDiff ℝ ∞ (fun s ↦ (N s : Mat (n + 1))) :=
    contDiff_complexMatrix_mul (contDiff_complexMatrix_mul hM (hA true)) (contDiff_unitaryMatrix_inv hC₂)
  have hAEnd (b d : Bool) (s : ℝ) (hs : if d then r ≤ s else s ≤ -r) : A b s = W b d := by
    apply hTail
    cases d
    · exact hs.trans (neg_le_neg (le_max_left R 1))
    · exact (le_max_left R 1).trans hs
  have hOEnd (d : Bool) (s : ℝ) (hs : if d then r ≤ s else s ≤ -r) :
      O₁ s = L d ∧ O₂ s = K d := by
    cases d
    · have h : s ≤ -1 := hs.trans (neg_le_neg (le_max_right R 1))
      exact ⟨hO₁L s h, hO₂L s h⟩
    · have h : 1 ≤ s := (le_max_right R 1).trans hs
      exact ⟨hO₁R s h, hO₂R s h⟩
  have hMEnd (d : Bool) (s : ℝ) (hs : if d then r ≤ s else s ≤ -r) : M s = M₀ d := by
    simp only [M, C₁, M₀, hAEnd false d s hs, (hOEnd d s hs).1]
  have hNEnd (d : Bool) (s : ℝ) (hs : if d then r ≤ s else s ≤ -r) : N s = N₀ d := by
    rw [show N s = M s * A true s * (C₂ s)⁻¹ from rfl, hMEnd d s hs, hAEnd true d s hs]
    simp only [M₀, C₂, (hOEnd d s hs).2]
    rw [mul_assoc (stripOrthogonalComplexification (L d))⁻¹,
      hFactor d]
    group
    rfl
  let P := stripUnitaryPairPlanes A
  let Q := stripMatrixUpperPlanes (fun s ↦ (N s : Mat (n + 1)))
  have hMaps (b : Bool) (s : ℝ) :
      (P b s).map (stripMatrixOperator (M s : Mat (n + 1))).toLinearMap = Q b s := by
    change ((stripRealProduct (n + 1)).map (stripMatrixOperator (A b s : Mat (n + 1))).toLinearMap).map
      (stripMatrixOperator (M s : Mat (n + 1))).toLinearMap = _
    rw [← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, ← stripMatrixOperator_mul]
    change (stripRealProduct (n + 1)).map
      (stripMatrixOperator ((M s * A b s : U (n + 1)) : Mat (n + 1))).toLinearMap = Q b s
    cases b
    · rw [show M s * A false s = stripOrthogonalComplexification ((O₁ s)⁻¹) by
        simp [M, C₁, mul_assoc, map_inv]]
      exact stripRealProduct_map_of_orthogonal _
    · rw [show M s * A true s = N s * C₂ s by simp [N, mul_assoc], UnitaryGroup.mul_val]
      change (stripRealProduct (n + 1)).map
        (stripMatrixOperator ((N s : Mat (n + 1)) * (C₂ s : Mat (n + 1)))).toLinearMap =
        (stripRealProduct (n + 1)).map (stripMatrixOperator (N s : Mat (n + 1))).toLinearMap
      rw [stripMatrixOperator_mul, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp]
      congr 1
      exact stripRealProduct_map_of_orthogonal (O₂ s)
  obtain ⟨hNFred, hI⟩ := fredholm_index_stripConstantPrincipal_of_axialMatrixGauge P Q δ hδ
    (fun s ↦ (M s : Mat (n + 1))) hM (fun s ↦ (UnitaryGroup.det_isUnit (M s)).ne_zero)
    (M₀ false : Mat (n + 1)) (M₀ true : Mat (n + 1))
    (fun s hs ↦ congrArg Subtype.val (hMEnd false s hs))
    (fun s hs ↦ congrArg Subtype.val (hMEnd true s hs)) hMaps hFred
  refine ⟨N, hN, hNEnd, hNFred, hI, ?_, ?_⟩
  · intro s
    simp only [N, M, C₁, C₂, map_mul, map_inv, mul_pow, inv_pow,
      detCircle_stripOrthogonalComplexification_sq, inv_one, one_mul, mul_one]
  · intro ε hδε hInv d i k
    let s : ℝ := if d then r else -r
    have hs : if d then r ≤ s else s ≤ -r := by cases d <;> exact le_rfl
    obtain ⟨e, he⟩ := stripMatrixOperator_isInvertible (M s : Mat (n + 1))
      (UnitaryGroup.det_isUnit (M s)).ne_zero
    have hE (v : Vec (n + 1)) : e (scalarStripDiagonalPrincipal v) = scalarStripDiagonalPrincipal (e v) := by
      change e.toContinuousLinearMap (scalarStripDiagonalPrincipal v) =
        scalarStripDiagonalPrincipal (e.toContinuousLinearMap v)
      rw [he, scalarStripDiagonalPrincipal_apply, scalarStripDiagonalPrincipal_apply]
      exact stripMatrixOperator_complex _ _
    let P₀ := fun b ↦ stripUnitaryPairPlanes (fun k _ ↦ W k d) b 0
    have hp₀ (b : Bool) : P b s = P₀ b := by
      dsimp only [P, P₀, stripUnitaryPairPlanes]
      rw [hAEnd b d s hs]
    have hD₀ : (N₀ d : Mat (n + 1)) = diagonal fun j ↦ scalarStripAngleVector (q d j) := by
      rw [coe_unitaryTorusHom]
      rfl
    have heₗ : e.toLinearMap = (stripMatrixOperator (M s : Mat (n + 1))).toLinearMap :=
      congrArg ContinuousLinearMap.toLinearMap he
    have hLo : (P₀ false).map e.toLinearMap = stripRealProduct (n + 1) := by
      rw [← hp₀ false, heₗ]
      exact hMaps false s
    have hUp : (P₀ true).map e.toLinearMap = (stripRealProduct (n + 1)).map
        (stripMatrixOperator (diagonal fun j ↦ scalarStripAngleVector (q d j))).toLinearMap := by
      rw [← hp₀ true, heₗ, hMaps]
      change (stripRealProduct (n + 1)).map (stripMatrixOperator (N s : Mat (n + 1))).toLinearMap = _
      rw [hNEnd d s hs, hD₀]
    have hInv₀ (η : ℝ) (hη : |η| < ε) :
        (stripConstantPrincipal scalarStripDiagonalPrincipal η
          (fun b _ ↦ if b then P₀ true else P₀ false) 4).IsInvertible := by
      have heq : (fun b (_ : ℝ) ↦ if b then P₀ true else P₀ false) =
          stripUnitaryPairPlanes (fun b _ ↦ W b d) := by
        funext b x
        cases b <;> rfl
      rw [heq]
      exact hInv d η hη
    exact hδε.trans_le (le_abs_stripDiagonalEndMode_of_strip_invertible_weights
      scalarStripDiagonalPrincipal (P₀ false) (P₀ true) hInv₀ e hE (q d) hLo hUp i k)

end JainFirst.Native.StripAnalysis
