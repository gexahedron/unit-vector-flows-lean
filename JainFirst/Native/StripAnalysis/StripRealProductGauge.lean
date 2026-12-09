module

public import JainFirst.Native.StripAnalysis.StripUnitaryBoundaryIndex
public import JainFirst.Native.StripAnalysis.StripRealOrthogonalGauge
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes

/-! Real orthogonal coordinate changes preserve the real trace of the finite strip product. -/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti WithLp

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "Vec" n => (Fin n → ℂ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ

theorem mem_stripRealProduct {n : ℕ} {v : Vec n} :
    v ∈ stripRealProduct n ↔ ∀ i, (v i).im = 0 := by
  simp only [stripRealProduct, Submodule.mem_pi, mem_univ, true_implies, mem_scalarStripRealLine]

/-- Any real orthogonal change of axes preserves the literal finite real trace. -/
theorem stripRealProduct_map_of_orthogonal
    {n : ℕ} (O : unitaryGroup (Fin n) ℝ) :
    (stripRealProduct n).map
      (stripMatrixOperator (stripOrthogonalComplexification O : Mat n)).toLinearMap = stripRealProduct n := by
  have hMap (Q : unitaryGroup (Fin n) ℝ) : MapsTo
      (stripMatrixOperator (stripOrthogonalComplexification Q : Mat n))
      (stripRealProduct n) (stripRealProduct n) := by
    intro v hv
    apply mem_stripRealProduct.mpr
    intro i
    rw [stripMatrixOperator_apply, stripOrthogonalComplexification_matrix, Matrix.mulVec, dotProduct,
      Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Matrix.map_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mem_stripRealProduct.mp hv j, mul_zero, zero_mul, add_zero]
  apply le_antisymm
  · rintro v ⟨w, hw, rfl⟩
    exact hMap O hw
  · intro v hv
    let Z := stripOrthogonalComplexification O
    let W := stripOrthogonalComplexification O⁻¹
    let w := stripMatrixOperator (W : Mat n) v
    refine ⟨w, hMap O⁻¹ hv, ?_⟩
    change stripMatrixOperator (Z : Mat n) (stripMatrixOperator (W : Mat n) v) = v
    rw [← ContinuousLinearMap.comp_apply, ← stripMatrixOperator_mul]
    have h : (Z : Mat n) * (W : Mat n) = 1 := by
      change ((Z * W : unitaryGroup (Fin n) ℂ) : Mat n) = 1
      rw [show W = Z⁻¹ by simp [W, Z], mul_inv_cancel]
      rfl
    rw [h, stripMatrixOperator_one, ContinuousLinearMap.id_apply]

/-- Transversality of the literal product traces is the same as transversality of
the Euclidean real-image planes used for the finite spectral theorem. -/
theorem disjoint_realImage_of_disjoint_stripProduct
    {n : ℕ} (M : Mat n)
    (h : Disjoint (stripRealProduct n) ((stripRealProduct n).map (stripMatrixOperator M).toLinearMap)) :
    Disjoint (realSubspace (Fin n)) M.realImage := by
  refine Submodule.disjoint_def.mpr fun v hv hMv ↦ ?_
  have h0 : ofLp v ∈ stripRealProduct n := mem_stripRealProduct.mpr (mem_realSubspace.mp hv)
  obtain ⟨x, hx⟩ := Matrix.mem_realImage_iff_exists_mulVec.mp hMv
  have h1 : ofLp v ∈ (stripRealProduct n).map (stripMatrixOperator M).toLinearMap := by
    refine ⟨fun i ↦ (x i : ℂ), mem_stripRealProduct.mpr fun i ↦ Complex.ofReal_im _, ?_⟩
    rw [ContinuousLinearMap.coe_coe, stripMatrixOperator_apply]
    exact (WithLp.ofLp_toLp _ _).symm.trans (congrArg WithLp.ofLp hx)
  exact (WithLp.ofLp_injective 2) ((Submodule.disjoint_def.mp h) (ofLp v) h0 h1)

end JainFirst.Native.StripAnalysis

