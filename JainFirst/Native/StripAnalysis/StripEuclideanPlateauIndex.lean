module

public import JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
public import JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
import all JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
public import JainFirst.Native.StripAnalysis.StripEuclideanProductCoordinates
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex

/-! Compute the literal weighted moving-boundary index in the complex Euclidean fibre. -/

public noncomputable section

open Complex Filter Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "U" n:max => (Matrix.unitaryGroup (Fin n) ℂ)
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The actual operator with Lagrangian boundaries constant on their two tails
has the scalar index and the determinant-sign parity in any true unitary frame. -/
theorem exists_index_stripEuclidean_of_boundaryPlateau {n : ℕ}
    (P : Bool → ℝ → Submodule ℝ (H (n + 1))) (Q : Bool → Bool → Submodule ℝ (H (n + 1)))
    (hP : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection))
    (hRank : ∀ b s, Module.finrank ℝ (P b s) = n + 1)
    (hIso : ∀ b s, ∀ x ∈ P b s, ∀ y ∈ P b s, (inner ℂ x y).im = 0)
    (hEnd : ∀ b d, ∀ᶠ s in stripAxisTail d, P b s = Q d b)
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true)) {ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible)
    (hFred : (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4).IsFredholm) :
    let D := stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4
    ∃ (A : Bool → ℝ → U (n + 1)) (W : Bool → Bool → U (n + 1)) (R : ℝ), 0 < R ∧
      (∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat (n + 1)))) ∧
      (∀ b s, (A b s : Mat (n + 1)).realImage = P b s) ∧
      (∀ b d, (W b d : Mat (n + 1)).realImage = Q d b) ∧
      (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d) ∧
      (∃ (q : Bool → Fin (n + 1) → ℝ) (m k : Fin (n + 1) → ℤ),
        D.index = ∑ i, (⌊-(q false i + m i * (2 * Real.pi)) / Real.pi⌋ -
          ⌊-(q true i + k i * (2 * Real.pi)) / Real.pi⌋)) ∧
      (Even D.index ↔
        0 < ((((W false false)⁻¹ * W true false : U (n + 1)) : Mat (n + 1)).map Complex.im).det *
            ((((W false true)⁻¹ * W true true : U (n + 1)) : Mat (n + 1)).map Complex.im).det) := by
  obtain ⟨A, W, R, hR, hAs, hAP, hWQ, hAW⟩ := exists_stripUnitaryFrames_of_plateau
    P Q hP hRank hIso hEnd
  let e := stripEuclideanProductEquiv (n + 1)
  let J := stripEuclideanPrincipal (n + 1)
  let K : (Fin (n + 1) → ℂ) →L[ℝ] (Fin (n + 1) → ℂ) := scalarStripDiagonalPrincipal
  have hE := stripEuclideanProductEquiv_intertwines (n + 1)
  have hF := stripConstantPrincipal_properties_of_constantFibreEquiv e J K hE δ P 4
  have hP' : (fun b s ↦ (P b s).map e.toLinearMap) = stripUnitaryPairPlanes A := by
    funext b s
    rw [← hAP b s]
    exact stripEuclideanProductEquiv_map_realImage (A b s : Mat (n + 1))
  have hQ' (d : Bool) : (fun b (_ : ℝ) ↦ (Q d b).map e.toLinearMap) =
      stripUnitaryPairPlanes (fun b _ ↦ W b d) := by
    funext b s
    rw [← hWQ b d]
    exact stripEuclideanProductEquiv_map_realImage (W b d : Mat (n + 1))
  rw [hP'] at hF
  have hInv' (d : Bool) (η : ℝ) (hη : |η| < ε) :
      (stripConstantPrincipal K η (stripUnitaryPairPlanes fun b _ ↦ W b d) 4).IsInvertible := by
    have h := stripConstantPrincipal_properties_of_constantFibreEquiv e J K hE η
      (fun b _ ↦ Q d b) 4
    rw [hQ' d] at h
    exact h.2.2.mp (hInv d η hη)
  have hTrans' (d : Bool) : Disjoint (realSubspace (Fin (n + 1)))
      (((W false d)⁻¹ * W true d : U (n + 1)) : Mat (n + 1)).realImage := by
    let U₀ := W false d
    let U₁ := W true d
    have hTrans0 : Disjoint ((Q d false).map e.toLinearMap) ((Q d true).map e.toLinearMap) :=
      Submodule.disjoint_map e.injective (hTrans d)
    have hW (b : Bool) : (Q d b).map e.toLinearMap =
        (stripRealProduct (n + 1)).map (stripMatrixOperator (W b d : Mat (n + 1))).toLinearMap := by
      rw [← hWQ b d]
      exact stripEuclideanProductEquiv_map_realImage (W b d : Mat (n + 1))
    rw [hW false, hW true] at hTrans0
    obtain ⟨g, hg⟩ := stripMatrixOperator_isInvertible ((U₀⁻¹ : U (n + 1)) : Mat (n + 1))
      (UnitaryGroup.det_isUnit U₀⁻¹).ne_zero
    have hi : Injective (stripMatrixOperator ((U₀⁻¹ : U (n + 1)) : Mat (n + 1))) := by rw [← hg]; exact g.injective
    let L := (stripMatrixOperator ((U₀⁻¹ : U (n + 1)) : Mat (n + 1))).toLinearMap
    let p := stripRealProduct (n + 1)
    have hTrans1 : Disjoint
        ((p.map (stripMatrixOperator (W false d : Mat (n + 1))).toLinearMap).map L)
        ((p.map (stripMatrixOperator (W true d : Mat (n + 1))).toLinearMap).map L) :=
      Submodule.disjoint_map hi hTrans0
    unfold L p at hTrans1
    rw [← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, ← stripMatrixOperator_mul,
      ← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, ← stripMatrixOperator_mul] at hTrans1
    change Disjoint ((stripRealProduct (n + 1)).map
      (stripMatrixOperator (((U₀⁻¹ * U₀ : U (n + 1))) : Mat (n + 1))).toLinearMap)
      ((stripRealProduct (n + 1)).map
        (stripMatrixOperator (((U₀⁻¹ * U₁ : U (n + 1))) : Mat (n + 1))).toLinearMap) at hTrans1
    rw [inv_mul_cancel, UnitaryGroup.one_val, stripMatrixOperator_one,
      show (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℂ)).toLinearMap = LinearMap.id from rfl, Submodule.map_id] at hTrans1
    exact disjoint_realImage_of_disjoint_stripProduct _ hTrans1
  obtain ⟨hIndex, hParity⟩ := index_stripUnitaryPair_of_plateau A hAs W hR hδ hδε hAW hTrans'
    hInv' (hF.1.mp hFred)
  rw [hF.2.1] at hIndex hParity
  exact ⟨A, W, R, hR, hAs, hAP, hWQ, hAW, hIndex, hParity⟩

end JainFirst.Native.StripAnalysis

