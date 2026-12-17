module

public import TauCeti.LinearAlgebra.TotallyReal.Euclidean
public import Mathlib.Analysis.Matrix.Spectrum

/-! The real graph coordinates of a transverse unitary boundary pair. -/

public noncomputable section

open Complex Function Matrix Set TauCeti WithLp

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transversality of a unitary real-image plane to the real plane implies that
its imaginary coordinate matrix is invertible. -/
theorem det_imaginary_ne_zero_of_disjoint_unitary_realImage
    (U : unitaryGroup ι ℂ) (hDisj : Disjoint (realSubspace ι) (U : Matrix ι ι ℂ).realImage) :
    ((U : Matrix ι ι ℂ).map Complex.im).det ≠ 0 := by
  let A := (U : Matrix ι ι ℂ)
  let B := A.map Complex.im
  change B.det ≠ 0
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Injective (Matrix.toLin' B)
  rw [← LinearMap.ker_eq_bot]
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hBv : B *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  let z : EuclideanSpace ℂ ι := toLp 2 (A *ᵥ fun j ↦ (v j : ℂ))
  have hZ₀ : z ∈ realSubspace ι := by
    apply mem_realSubspace.mpr
    intro i
    have hi := congrFun hBv i
    simpa only [z, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, B, Matrix.map_apply, mul_zero, zero_add, Pi.zero_apply]
      using hi
  have hZ₁ : z ∈ A.realImage := Matrix.mem_realImage_iff_exists_mulVec.mpr ⟨v, rfl⟩
  have hZ : z = 0 := (Submodule.disjoint_def.mp hDisj) z hZ₀ hZ₁
  have hAv : A *ᵥ (fun j ↦ (v j : ℂ)) = A *ᵥ (0 : ι → ℂ) := by
    simpa only [z, WithLp.ofLp_toLp, WithLp.ofLp_zero, Matrix.mulVec_zero]
      using congrArg WithLp.ofLp hZ
  have hAi : Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (UnitaryGroup.det_isUnit U))
  have hv' := hAi hAv
  funext j
  exact Complex.ofReal_eq_zero.mp (congrFun hv' j)

/-- In the real-chart splitting for a unitary frame, the real and imaginary
parts satisfy the exact symmetry relation needed for spectral diagonalization. -/
theorem imag_transpose_mul_real_of_unitary
    (U : unitaryGroup ι ℂ) :
    ((U : Matrix ι ι ℂ).map Complex.im)ᵀ * (U : Matrix ι ι ℂ).map Complex.re =
      ((U : Matrix ι ι ℂ).map Complex.re)ᵀ * (U : Matrix ι ι ℂ).map Complex.im := by
  let A := (U : Matrix ι ι ℂ)
  let X := A.map Complex.re
  let Y := A.map Complex.im
  have hu : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  ext i j
  have h := congrArg (fun M : Matrix ι ι ℂ ↦ (M i j).im) hu
  have h₁ : ((1 : Matrix ι ι ℂ) i j).im = 0 := by
    simp only [Matrix.one_apply]
    split_ifs <;> rfl
  rw [h₁] at h
  have hterm (k : ι) : ((Aᴴ i k) * A k j).im = X k i * Y k j - Y k i * X k j := by
    change (star (A k i) * A k j).im = (A k i).re * (A k j).im - (A k i).im * (A k j).re
    rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul, sub_eq_add_neg]
  change ((Aᴴ * A) i j).im = 0 at h
  rw [Matrix.mul_apply, Complex.im_sum] at h
  have hh : (Xᵀ * Y) i j - (Yᵀ * X) i j = 0 := by
    simpa only [Matrix.mul_apply, transpose_apply, ← Finset.sum_sub_distrib, hterm] using h
  exact (sub_eq_zero.mp hh).symm

/-- The upper plane of an actual transverse unitary pair is described by a
symmetric real matrix in the lower plane's complementary coordinates. -/
theorem isSymm_real_mul_inv_imag_of_unitary (U : unitaryGroup ι ℂ)
    (hY : ((U : Matrix ι ι ℂ).map Complex.im).det ≠ 0) :
    (((U : Matrix ι ι ℂ).map Complex.re) * ((U : Matrix ι ι ℂ).map Complex.im)⁻¹).IsSymm := by
  let X := (U : Matrix ι ι ℂ).map Complex.re
  let Y := (U : Matrix ι ι ℂ).map Complex.im
  have hu : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  have hY₀ : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul _ hu
  have hY₁ : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hY₂ : (Y⁻¹)ᵀ * Yᵀ = 1 := by
    rw [← Matrix.transpose_mul, hY₁, Matrix.transpose_one]
  have h := congrArg (fun A : Matrix ι ι ℝ ↦ (Y⁻¹)ᵀ * A * Y⁻¹) (imag_transpose_mul_real_of_unitary U)
  change (Y⁻¹)ᵀ * (Yᵀ * X) * Y⁻¹ = (Y⁻¹)ᵀ * (Xᵀ * Y) * Y⁻¹ at h
  have hl : (Y⁻¹)ᵀ * (Yᵀ * X) * Y⁻¹ = X * Y⁻¹ := by
    rw [← Matrix.mul_assoc (Y⁻¹)ᵀ Yᵀ X, hY₂, one_mul]
  have hr : (Y⁻¹)ᵀ * (Xᵀ * Y) * Y⁻¹ = (Y⁻¹)ᵀ * Xᵀ := by
    rw [Matrix.mul_assoc (Y⁻¹)ᵀ (Xᵀ * Y) Y⁻¹, Matrix.mul_assoc Xᵀ Y Y⁻¹, hY₁, mul_one]
  have h' := h
  rw [hl, hr] at h'
  change (X * Y⁻¹)ᵀ = X * Y⁻¹
  exact (Matrix.transpose_mul _ _).trans h'.symm

end JainFirst.Native.StripAnalysis

