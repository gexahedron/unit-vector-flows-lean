module

public import JainFirst.Native.StripAnalysis.StripRelativeMaslovIndex
public import JainFirst.Native.StripAnalysis.StripRelativePairMaslov
public import JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
import all JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
import all JainFirst.Native.StripAnalysis.StripRelativePairMaslov
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov
import all JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge
import Mathlib.Tactic.Group

/-!
# Integer relative index with two moving boundary planes

The two operators act on their actual growing weighted Sobolev domains. Common
end frames are diagonalized once, and the same diagonalization is used for both
operators. The exact axial changes of frame preserve the Fredholm indices.
The common endpoint contributions then cancel, and determinant conjugacy
identifies the resulting Maslov loop with that of the original boundary pairs.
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

/-- The literal weighted Cauchy--Riemann operator with both prescribed moving
unitary boundary frames. -/
abbrev stripUnitaryPairOperator {n : ℕ} (A : Bool → ℝ → U n) (δ : ℝ) :=
  stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes A) 4

private theorem pair_contDiff_orthogonalComplexification {n : ℕ} {A : ℝ → O n}
    (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Matrix (Fin n) (Fin n) ℝ))) :
    ContDiff ℝ ∞ (fun s ↦ (stripOrthogonalComplexification (A s) : Mat n)) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  change ContDiff ℝ ∞ fun s ↦ ((A s : Matrix (Fin n) (Fin n) ℝ) i j : ℂ)
  exact Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 (contDiff_pi.1 hA i) j)

/-- For two actual completed strip operators with common transverse end frames,
the full integer index difference is the Maslov index of their relative pair
loop. No endpoint grading or prescribed index comparison occurs in the data. -/
theorem index_difference_stripUnitaryPair_eq_relativeMaslov
    {n : ℕ} (A B : Bool → ℝ → U (n + 1))
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat (n + 1))))
    (hB : ∀ b, ContDiff ℝ ∞ (fun s ↦ (B b s : Mat (n + 1))))
    (W : Bool → Bool → U (n + 1)) {R ε δ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hATail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hBTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → B b s = W b d)
    (hTrans : ∀ d, Disjoint (realSubspace (Fin (n + 1)))
      (((W false d)⁻¹ * W true d : U (n + 1)) : Mat (n + 1)).realImage)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible)
    (hFredA : (stripUnitaryPairOperator A δ).IsFredholm)
    (hFredB : (stripUnitaryPairOperator B δ).IsFredholm) :
    (stripUnitaryPairOperator A δ).index - (stripUnitaryPairOperator B δ).index =
      (stripRelativePairMaslovLoop A B
        (fun b ↦ continuous_induced_rng.2 (hA b).continuous)
        (fun b ↦ continuous_induced_rng.2 (hB b).continuous) (max R 1)
        (fun b ↦ (hATail b false (-(max R 1))
          (neg_le_neg (le_max_left R 1))).trans
          (hBTail b false (-(max R 1)) (neg_le_neg (le_max_left R 1))).symm)
        (fun b ↦ (hATail b true (max R 1) (le_max_left R 1)).trans
          (hBTail b true (max R 1) (le_max_left R 1)).symm)).maslovIndex := by
  classical
  let Z := fun d ↦ ((W false d)⁻¹ * W true d : U (n + 1))
  choose L K q hL hK hFactor using fun d ↦
    exists_stripUnitaryEnd_oriented_factor (Z d) (hTrans d)
  obtain ⟨O₁, hO₁, hO₁L, hO₁R⟩ := exists_smooth_stripOrthogonal_plateau
    (L false) (L true) (hL false) (hL true)
  obtain ⟨O₂, hO₂, hO₂L, hO₂R⟩ := exists_smooth_stripOrthogonal_plateau
    (K false) (K true) (hK false) (hK true)
  let C₁ (s : ℝ) := stripOrthogonalComplexification (O₁ s)
  let C₂ (s : ℝ) := stripOrthogonalComplexification (O₂ s)
  let M (F : Bool → ℝ → U (n + 1)) (s : ℝ) := (C₁ s)⁻¹ * (F false s)⁻¹
  let N (F : Bool → ℝ → U (n + 1)) (s : ℝ) :=
    (C₁ s)⁻¹ * stripPairRelativeFrame F s * (C₂ s)⁻¹
  let M₀ (d : Bool) := (stripOrthogonalComplexification (L d))⁻¹ * (W false d)⁻¹
  let N₀ (d : Bool) := unitaryTorusHom (Fin (n + 1)) (fun i ↦ Circle.exp (-q d i))
  let r := max R 1
  have hr : 0 < r := hR.trans_le (le_max_left _ _)
  have hC₁ := pair_contDiff_orthogonalComplexification hO₁
  have hC₂ := pair_contDiff_orthogonalComplexification hO₂
  have hOEnd (d : Bool) (s : ℝ) (hs : if d then r ≤ s else s ≤ -r) :
      O₁ s = L d ∧ O₂ s = K d := by
    cases d
    · have h : s ≤ -1 := hs.trans (neg_le_neg (le_max_right R 1))
      exact ⟨hO₁L s h, hO₂L s h⟩
    · have h : 1 ≤ s := (le_max_right R 1).trans hs
      exact ⟨hO₁R s h, hO₂R s h⟩
  have hReduce (F : Bool → ℝ → U (n + 1))
      (hF : ∀ b, ContDiff ℝ ∞ (fun s ↦ (F b s : Mat (n + 1))))
      (hFTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F b s = W b d)
      (hFred : (stripUnitaryPairOperator F δ).IsFredholm) :
      ContDiff ℝ ∞ (fun s ↦ (N F s : Mat (n + 1))) ∧
      (∀ (d : Bool) s, (if d then r ≤ s else s ≤ -r) → N F s = N₀ d) ∧
      (stripUnitaryBoundaryOperator (N F) δ).index = (stripUnitaryPairOperator F δ).index ∧
      (∀ (d : Bool) (i : Fin (n + 1)) (k : ℤ), δ < |scalarStripModeRate k + q d i|) := by
    have hM : ContDiff ℝ ∞ (fun s ↦ (M F s : Mat (n + 1))) :=
      contDiff_complexMatrix_mul (contDiff_unitaryMatrix_inv hC₁)
        (contDiff_unitaryMatrix_inv (hF false))
    have hN : ContDiff ℝ ∞ (fun s ↦ (N F s : Mat (n + 1))) := by
      have h := contDiff_complexMatrix_mul
        (contDiff_complexMatrix_mul hM (hF true)) (contDiff_unitaryMatrix_inv hC₂)
      simpa only [M, N, stripPairRelativeFrame, UnitaryGroup.mul_val, mul_assoc] using h
    have hFEnd (b d : Bool) (s : ℝ) (hs : if d then r ≤ s else s ≤ -r) : F b s = W b d := by
      apply hFTail
      cases d
      · exact hs.trans (neg_le_neg (le_max_left R 1))
      · exact (le_max_left R 1).trans hs
    have hMEnd (d : Bool) (s : ℝ) (hs : if d then r ≤ s else s ≤ -r) : M F s = M₀ d := by
      simp only [M, C₁, M₀, hFEnd false d s hs, (hOEnd d s hs).1]
    have hNEnd (d : Bool) (s : ℝ) (hs : if d then r ≤ s else s ≤ -r) : N F s = N₀ d := by
      have hNdef : N F s = M F s * F true s * (C₂ s)⁻¹ := by
        simp only [N, M, stripPairRelativeFrame, mul_assoc]
      rw [hNdef, hMEnd d s hs, hFEnd true d s hs]
      simp only [M₀, C₂, (hOEnd d s hs).2]
      rw [mul_assoc (stripOrthogonalComplexification (L d))⁻¹,
        show (W false d)⁻¹ * W true d = Z d from rfl, hFactor d]
      group
      rfl
    let P := stripUnitaryPairPlanes F
    let Q := stripMatrixUpperPlanes (fun s ↦ (N F s : Mat (n + 1)))
    have hMaps (b : Bool) (s : ℝ) :
        (P b s).map (stripMatrixOperator (M F s : Mat (n + 1))).toLinearMap = Q b s := by
      change ((stripRealProduct (n + 1)).map (stripMatrixOperator (F b s : Mat (n + 1))).toLinearMap).map
        (stripMatrixOperator (M F s : Mat (n + 1))).toLinearMap = _
      rw [← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, ← stripMatrixOperator_mul]
      change (stripRealProduct (n + 1)).map
        (stripMatrixOperator ((M F s * F b s : U (n + 1)) : Mat (n + 1))).toLinearMap = Q b s
      cases b
      · rw [show M F s * F false s = stripOrthogonalComplexification ((O₁ s)⁻¹) by
          simp [M, C₁, mul_assoc, map_inv]]
        exact stripRealProduct_map_of_orthogonal _
      · rw [show M F s * F true s = N F s * C₂ s by
          simp [N, M, stripPairRelativeFrame, mul_assoc], UnitaryGroup.mul_val]
        change (stripRealProduct (n + 1)).map
          (stripMatrixOperator ((N F s : Mat (n + 1)) * (C₂ s : Mat (n + 1)))).toLinearMap =
          (stripRealProduct (n + 1)).map (stripMatrixOperator (N F s : Mat (n + 1))).toLinearMap
        rw [stripMatrixOperator_mul, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp]
        congr 1
        exact stripRealProduct_map_of_orthogonal (O₂ s)
    obtain ⟨_, hI⟩ := fredholm_index_stripConstantPrincipal_of_axialMatrixGauge P Q δ hδ
      (fun s ↦ (M F s : Mat (n + 1))) hM (fun s ↦ (UnitaryGroup.det_isUnit (M F s)).ne_zero)
      (M₀ false : Mat (n + 1)) (M₀ true : Mat (n + 1))
      (fun s hs ↦ congrArg Subtype.val (hMEnd false s hs))
      (fun s hs ↦ congrArg Subtype.val (hMEnd true s hs)) hMaps hFred
    refine ⟨hN, hNEnd, hI, fun d i k ↦ ?_⟩
    let s : ℝ := if d then r else -r
    have hs : if d then r ≤ s else s ≤ -r := by cases d <;> exact le_rfl
    obtain ⟨e, he⟩ := stripMatrixOperator_isInvertible (M F s : Mat (n + 1))
      (UnitaryGroup.det_isUnit (M F s)).ne_zero
    have hE (v : Vec (n + 1)) : e (scalarStripDiagonalPrincipal v) = scalarStripDiagonalPrincipal (e v) := by
      change e.toContinuousLinearMap (scalarStripDiagonalPrincipal v) =
        scalarStripDiagonalPrincipal (e.toContinuousLinearMap v)
      rw [he, scalarStripDiagonalPrincipal_apply, scalarStripDiagonalPrincipal_apply]
      exact stripMatrixOperator_complex _ _
    let P₀ := fun b ↦ stripUnitaryPairPlanes (fun j _ ↦ W j d) b 0
    have hp₀ (b : Bool) : P b s = P₀ b := by
      dsimp only [P, P₀, stripUnitaryPairPlanes]
      rw [hFEnd b d s hs]
    have hD₀ : (N₀ d : Mat (n + 1)) = diagonal fun j ↦ scalarStripAngleVector (q d j) := by
      rw [coe_unitaryTorusHom]
      rfl
    have heₗ : e.toLinearMap = (stripMatrixOperator (M F s : Mat (n + 1))).toLinearMap :=
      congrArg ContinuousLinearMap.toLinearMap he
    have hLo : (P₀ false).map e.toLinearMap = stripRealProduct (n + 1) := by
      rw [← hp₀ false, heₗ]
      exact hMaps false s
    have hUp : (P₀ true).map e.toLinearMap = (stripRealProduct (n + 1)).map
        (stripMatrixOperator (diagonal fun j ↦ scalarStripAngleVector (q d j))).toLinearMap := by
      rw [← hp₀ true, heₗ, hMaps]
      change (stripRealProduct (n + 1)).map (stripMatrixOperator (N F s : Mat (n + 1))).toLinearMap = _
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
  obtain ⟨hNA, hNAEnd, hIA, hGap⟩ := hReduce A hA hATail hFredA
  obtain ⟨hNB, hNBEnd, hIB, _⟩ := hReduce B hB hBTail hFredB
  have hIndex := (fredholm_index_difference_eq_relativeFrameMaslov (N A) (N B)
    hNA hNB (q false) (q true) hr hδ
    (hNAEnd false) (hNAEnd true) (hNBEnd false) (hNBEnd true)
    (hGap false) (hGap true)).2.2
  rw [hIA, hIB] at hIndex
  rw [hIndex]
  have hAc (b : Bool) : Continuous (A b) := continuous_induced_rng.2 (hA b).continuous
  have hBc (b : Bool) : Continuous (B b) := continuous_induced_rng.2 (hB b).continuous
  have hLeft (b : Bool) : A b (-r) = B b (-r) :=
    (hATail b false (-r) (neg_le_neg (le_max_left R 1))).trans
      (hBTail b false (-r) (neg_le_neg (le_max_left R 1))).symm
  have hRight (b : Bool) : A b r = B b r :=
    (hATail b true r (le_max_left R 1)).trans (hBTail b true r (le_max_left R 1)).symm
  exact maslovIndex_stripRelativeFrame_common_normalization
    (stripPairRelativeFrame A) (stripPairRelativeFrame B)
    (fun s ↦ (C₁ s)⁻¹) (fun s ↦ (C₂ s)⁻¹)
    (continuous_stripPairRelativeFrame A hAc) (continuous_stripPairRelativeFrame B hBc)
    (continuous_induced_rng.2 hC₁.continuous).inv
    (continuous_induced_rng.2 hC₂.continuous).inv r
    (by simp only [stripPairRelativeFrame, hLeft])
    (by simp only [stripPairRelativeFrame, hRight])

end JainFirst.Native.StripAnalysis
