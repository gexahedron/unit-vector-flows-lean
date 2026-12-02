module

public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryFrameIndex
public import JainFirst.Native.StripAnalysis.StripAxialMatrixGauge
import all JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
import all JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant

/-!
# Axial alignment of actual unitary boundary frames

A smooth unitary change of coordinates, constant on each end, preserves the
integer index of the completed strip operator. Applied to both boundary frames
of one strip, it also leaves its relative squared determinant unchanged.
-/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual weighted boundary operator is unchanged in integer Fredholm index
by one common axial unitary coordinate change on its two boundary edges. -/
theorem fredholm_index_stripUnitaryPair_of_axialUnitary {n : ℕ}
    (A : Bool → ℝ → U n) (C : ℝ → U n)
    (hC : ContDiff ℝ ∞ (fun s ↦ (C s : Mat n)))
    (V : Bool → U n) {R δ : ℝ} (hδ : 0 ≤ δ)
    (hTail : ∀ (d : Bool) s, (if d then R ≤ s else s ≤ -R) → C s = V d)
    (hFred : (stripUnitaryPairOperator A δ).IsFredholm) :
    (stripUnitaryPairOperator (fun b s ↦ C s * A b s) δ).IsFredholm ∧
      (stripUnitaryPairOperator (fun b s ↦ C s * A b s) δ).index =
        (stripUnitaryPairOperator A δ).index := by
  have hMaps (b : Bool) (s : ℝ) :
      (stripUnitaryPairPlanes A b s).map (stripMatrixOperator (C s : Mat n)).toLinearMap =
        stripUnitaryPairPlanes (fun b s ↦ C s * A b s) b s := by
    change ((stripRealProduct n).map (stripMatrixOperator (A b s : Mat n)).toLinearMap).map
      (stripMatrixOperator (C s : Mat n)).toLinearMap = _
    rw [← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, ← stripMatrixOperator_mul]
    rfl
  exact fredholm_index_stripConstantPrincipal_of_axialMatrixGauge
    (stripUnitaryPairPlanes A) (stripUnitaryPairPlanes (fun b s ↦ C s * A b s)) δ hδ
    (fun s ↦ (C s : Mat n)) hC (fun s ↦ (UnitaryGroup.det_isUnit (C s)).ne_zero)
    (V false : Mat n) (V true : Mat n)
    (fun s hs ↦ congrArg Subtype.val (hTail false s hs))
    (fun s hs ↦ congrArg Subtype.val (hTail true s hs)) hMaps hFred

/-- The scalar relative boundary phase is exactly invariant under a common
unitary coordinate change on the two edges of the first strip. -/
theorem stripPairSquaredDeterminant_left_axialUnitary {n : ℕ}
    (A B : Bool → ℝ → U n) (C : ℝ → U n) :
    stripPairSquaredDeterminant (fun b s ↦ C s * A b s) B =
      stripPairSquaredDeterminant A B := by
  funext s
  simp [stripPairSquaredDeterminant, map_mul, mul_pow, mul_comm, mul_left_comm, mul_assoc]

/-- Applying the same unitary matrix to a frame transports its actual real
Lagrangian plane by that matrix's Euclidean linear isometry. -/
theorem realImage_unitary_mul {n : ℕ} (C A : U n) :
    ((C * A : U n) : Mat n).realImage =
      (A : Mat n).realImage.map
        ((UnitaryGroup.toLinearIsometryEquiv C).toLinearEquiv.restrictScalars ℝ).toLinearMap := by
  rw [UnitaryGroup.mul_val, Matrix.realImage_mul]
  congr 1
  ext x i
  simp [UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply]

end JainFirst.Native.StripAnalysis
