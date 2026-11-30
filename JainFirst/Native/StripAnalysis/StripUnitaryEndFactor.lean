module

public import JainFirst.Native.StripAnalysis.StripMatrixEndTransversality
public import JainFirst.Native.StripAnalysis.StripRealOrthogonalGauge
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus

/-! A transverse unitary end admits an exact real-orthogonal, diagonal, real-orthogonal factorization. -/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A transverse upper unitary frame is a real orthogonal change of the lower axes,
diagonal phase rotation, and a real orthogonal change of upper frame. -/
theorem exists_stripUnitaryEnd_factor
    (U : unitaryGroup ι ℂ) (hDisj : Disjoint (realSubspace ι) (U : Matrix ι ι ℂ).realImage) :
    ∃ (O P : unitaryGroup ι ℝ) (θ : ι → ℝ),
      U = stripOrthogonalComplexification O *
        unitaryTorusHom ι (fun i ↦ Circle.exp (-θ i)) * stripOrthogonalComplexification P := by
  let A := (U : Matrix ι ι ℂ)
  let X := A.map Complex.re
  let Y := A.map Complex.im
  let R : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.mpr
    (det_imaginary_ne_zero_of_disjoint_unitary_realImage U hDisj)
  let S := X * Y⁻¹
  have hS : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_real_mul_inv_imag_of_unitary U hY.ne_zero)
  let O := hS.eigenvectorUnitary
  let Q := (O : Matrix ι ι ℝ)
  let Λ := diagonal hS.eigenvalues
  have hSpec : S = Q * Λ * Qᵀ := by
    simpa only [Q, Λ, O, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_comp] using hS.spectral_theorem
  have hQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp O.2
  have hXY : S * Y = X := by
    rw [show S = X * Y⁻¹ from rfl, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hY, mul_one]
  have hA : A = S.lagrangianChartFrame * R Y := by
    rw [Matrix.lagrangianChartFrame_def]
    change A = (R S + Complex.I • 1) * R Y
    rw [add_mul, Matrix.smul_mul, one_mul, ← map_mul, hXY]
    ext i j
    apply Complex.ext
    · simp [X, Y, R, Matrix.map_apply, Complex.mul_re]
    · simp [X, Y, R, Matrix.map_apply, Complex.mul_im]
  have hSF : S.lagrangianChartFrame = R Q * Λ.lagrangianChartFrame * R Qᵀ := by
    simp only [Matrix.lagrangianChartFrame_def]
    change R S + Complex.I • 1 = R Q * (R Λ + Complex.I • 1) * R Qᵀ
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      ← map_mul R Q Qᵀ, hQ, map_one, hSpec, map_mul, map_mul]
  let z (i : ι) := (hS.eigenvalues i : ℂ) + Complex.I
  let θ (i : ι) := -(z i).arg
  let D := unitaryTorusHom ι (fun i ↦ Circle.exp (-θ i))
  let C := diagonal fun i ↦ ‖z i‖
  have hD : Λ.lagrangianChartFrame = (D : Matrix ι ι ℂ) * R C := by
    rw [show (D : Matrix ι ι ℂ) = diagonal (fun i ↦ Complex.exp ((-(θ i) : ℝ) * Complex.I)) by
      simp only [D, coe_unitaryTorusHom, Circle.coe_exp]]
    change Λ.lagrangianChartFrame = _ * C.map ((↑) : ℝ → ℂ)
    rw [show C.map ((↑) : ℝ → ℂ) = diagonal fun i ↦ (‖z i‖ : ℂ) by
      exact Matrix.diagonal_map Complex.ofReal_zero, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.lagrangianChartFrame_apply, Λ, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        mul_one, θ, neg_neg]
      exact (by simpa only [mul_comm] using (Complex.norm_mul_exp_arg_mul_I (z i)).symm)
    · simp only [Matrix.lagrangianChartFrame_apply, Λ, Matrix.diagonal_apply_ne _ h,
        Matrix.one_apply_ne h, Complex.ofReal_zero, mul_zero, add_zero]
  let B := C * Qᵀ * Y
  let K := stripOrthogonalComplexification O * D
  have hAB : A = (K : Matrix ι ι ℂ) * B.map ((↑) : ℝ → ℂ) := by
    rw [hA, hSF, hD]
    change R Q * ((D : Matrix ι ι ℂ) * R C) * R Qᵀ * R Y =
      (R Q * (D : Matrix ι ι ℂ)) * R B
    rw [show B = C * Qᵀ * Y from rfl, map_mul, map_mul]
    simp only [Matrix.mul_assoc]
  have hGram (V : unitaryGroup ι ℂ) : ((V : Matrix ι ι ℂ)ᴴ * V).map Complex.re = 1 := by
    rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem V.2,
      Matrix.map_one _ Complex.zero_re Complex.one_re]
  have hB : B ∈ unitaryGroup ι ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff' ι ℝ).mpr
    have h := Matrix.map_re_conjTranspose_mul_self_mul_map_ofReal (K : Matrix ι ι ℂ) B
    rw [← hAB, show (Aᴴ * A).map Complex.re = 1 from hGram U, hGram K, Matrix.mul_one] at h
    exact h.symm
  exact ⟨O, ⟨B, hB⟩, θ, Subtype.ext hAB⟩

end JainFirst.Native.StripAnalysis

