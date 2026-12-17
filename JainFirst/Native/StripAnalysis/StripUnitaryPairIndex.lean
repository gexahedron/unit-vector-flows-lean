module

public import JainFirst.Native.StripAnalysis.StripRealProductGauge
public import JainFirst.Native.StripAnalysis.StripUnitaryEndDeterminant
public import JainFirst.Native.StripAnalysis.StripAxialMatrixGauge
public import JainFirst.Native.StripAnalysis.StripDiagonalEndMode
import all JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge
import all JainFirst.Native.StripAnalysis.StripUnitaryBoundaryIndex
import Mathlib.Tactic.Group

/-! The literal weighted strip operator with two moving unitary trace frames is reduced to the diagonal index model. -/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000

local notation "Vec" n:max => ((Fin n → ℂ))
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "U" n:max => (Matrix.unitaryGroup (Fin n) ℂ)
local notation "O" n:max => (Matrix.unitaryGroup (Fin n) ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual moving product trace represented by two unitary boundary frames. -/
def stripUnitaryPairPlanes {n : ℕ} (A : Bool → ℝ → U n) (b : Bool) (s : ℝ) :
    Submodule ℝ (Vec n) :=
  (stripRealProduct n).map (stripMatrixOperator (A b s : Mat n)).toLinearMap

private theorem contDiff_stripOrthogonalComplexification {n : ℕ} {A : ℝ → O n}
    (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Matrix (Fin n) (Fin n) ℝ))) :
    ContDiff ℝ ∞ (fun s ↦ (stripOrthogonalComplexification (A s) : Mat n)) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  change ContDiff ℝ ∞ fun s ↦ ((A s : Matrix (Fin n) (Fin n) ℝ) i j : ℂ)
  exact Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 (contDiff_pi.1 hA i) j)

/-- The index of the genuine growing weighted strip with two smooth moving unitary
boundary frames is the finite scalar index. Its parity is the sign comparison of
the actual ordered transverse determinants. -/
theorem index_stripUnitaryPair_of_plateau
    {n : ℕ} (A : Bool → ℝ → U (n + 1))
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat (n + 1))))
    (W : Bool → Bool → U (n + 1)) {R ε δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hTrans : ∀ d, Disjoint (realSubspace (Fin (n + 1)))
      (((W false d)⁻¹ * W true d : U (n + 1)) : Mat (n + 1)).realImage)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal scalarStripDiagonalPrincipal η
        (stripUnitaryPairPlanes fun b _ ↦ W b d) 4).IsInvertible)
    (hFred : (stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes A) 4).IsFredholm) :
    let D := stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes A) 4
    let Wrel := fun d ↦ ((W false d)⁻¹ * W true d : U (n + 1))
    (∃ (q : Bool → Fin (n + 1) → ℝ) (m k : Fin (n + 1) → ℤ),
      D.index = ∑ i, (⌊-(q false i + m i * (2 * Real.pi)) / Real.pi⌋ -
        ⌊-(q true i + k i * (2 * Real.pi)) / Real.pi⌋)) ∧
    (Even D.index ↔
      0 < (((Wrel false) : Mat (n + 1)).map Complex.im).det *
        (((Wrel true) : Mat (n + 1)).map Complex.im).det) := by
  classical
  let Z := fun d ↦ ((W false d)⁻¹ * W true d : U (n + 1))
  choose L B q hL hB hFactor using fun d ↦ exists_stripUnitaryEnd_oriented_factor (Z d) (hTrans d)
  obtain ⟨O₁, hO₁, hO₁L, hO₁R⟩ := exists_smooth_stripOrthogonal_plateau
    (L false) (L true) (hL false) (hL true)
  obtain ⟨O₂, hO₂, hO₂L, hO₂R⟩ := exists_smooth_stripOrthogonal_plateau
    (B false) (B true) (hB false) (hB true)
  let C₁ (s : ℝ) := stripOrthogonalComplexification (O₁ s)
  let C₂ (s : ℝ) := stripOrthogonalComplexification (O₂ s)
  let M (s : ℝ) := (C₁ s)⁻¹ * (A false s)⁻¹
  let N (s : ℝ) := M s * A true s * (C₂ s)⁻¹
  let M₀ (d : Bool) := (stripOrthogonalComplexification (L d))⁻¹ * (W false d)⁻¹
  let N₀ (d : Bool) := unitaryTorusHom (Fin (n + 1)) (fun i ↦ Circle.exp (-q d i))
  let r := max R 1
  have hr : 0 < r := hR.trans_le (le_max_left _ _)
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
      O₁ s = L d ∧ O₂ s = B d := by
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
      show (W false d)⁻¹ * W true d = Z d from rfl, hFactor d]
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
  obtain ⟨_, hI⟩ := fredholm_index_stripConstantPrincipal_of_axialMatrixGauge P Q δ hδ
    (fun s ↦ (M s : Mat (n + 1))) hM (fun s ↦ (UnitaryGroup.det_isUnit (M s)).ne_zero)
    (M₀ false : Mat (n + 1)) (M₀ true : Mat (n + 1))
    (fun s hs ↦ congrArg Subtype.val (hMEnd false s hs))
    (fun s hs ↦ congrArg Subtype.val (hMEnd true s hs)) hMaps hFred
  have hGap (d : Bool) (i : Fin (n + 1)) (k : ℤ) : δ < |scalarStripModeRate k + q d i| := by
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
  obtain ⟨_, hIndex, hParity⟩ := fredholm_index_stripMatrixUpperPlanes_of_weight_gap N hN
    (q false) (q true) hr hδ (hNEnd false) (hNEnd true) (hGap false) (hGap true)
  obtain ⟨m, k, hIndex⟩ := hIndex
  refine ⟨⟨q, m, k, hI.symm.trans hIndex⟩, ?_⟩
  rw [← hI, hParity, det_imaginary_of_oriented_stripUnitaryEnd
    (Z false) (L false) (B false) (q false) (hL false) (hB false) (hFactor false),
    det_imaginary_of_oriented_stripUnitaryEnd
      (Z true) (L true) (B true) (q true) (hL true) (hB true) (hFactor true)]
  exact (stripUnitaryEnd_oriented_product_pos_iff (q false) (q true)).symm

end JainFirst.Native.StripAnalysis

