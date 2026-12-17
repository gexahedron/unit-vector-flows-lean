module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Rotation frames from an orthonormal pair

`frameMatrix x y` has the columns `x`, `y`, `x ⨯₃ y`. For an orthonormal pair it is a rotation;
rotations commute with the cross product, so `frameMatrix (M x) (M y) = M · frameMatrix x y`. These
are the algebraic facts behind the spliced transport (plan `research/agents/stage_gluing/frames/sfa/PLAN.md`).
-/

@[expose] public noncomputable section

open Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.Transport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R³" => Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The matrix with columns `x`, `y`, `x ⨯₃ y`. -/
def frameMatrix (x y : R³) : M₃ := Matrix.of fun i j ↦ ![x, y, x ⨯₃ y] j i

@[simp] theorem frameMatrix_apply (x y : R³) (i j : Fin 3) :
    frameMatrix x y i j = ![x, y, x ⨯₃ y] j i := rfl

theorem frameMatrix_transpose (x y : R³) : (frameMatrix x y)ᵀ = Matrix.of ![x, y, x ⨯₃ y] := by
  ext i j
  rfl

/-- Cross products transform by the transposed adjugate. -/
theorem cross_mulVec_mulVec (M : M₃) (x y : R³) :
    (M *ᵥ x) ⨯₃ (M *ᵥ y) = (M.adjugate)ᵀ *ᵥ (x ⨯₃ y) := by
  funext i
  fin_cases i <;>
  simp [cross_apply, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem transpose_mul_self_of_mem {M : M₃} (hM : M ∈ SO₃) : Mᵀ * M = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hM).1

theorem mul_transpose_self_of_mem {M : M₃} (hM : M ∈ SO₃) : M * Mᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hM).1

/-- For a rotation the adjugate is the transpose. -/
theorem adjugate_eq_transpose_of_mem {M : M₃} (hM : M ∈ SO₃) : M.adjugate = Mᵀ := by
  have hdet := (Matrix.mem_specialOrthogonalGroup_iff.1 hM).2
  have h2 : M * M.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  calc M.adjugate = (Mᵀ * M) * M.adjugate := by rw [transpose_mul_self_of_mem hM, Matrix.one_mul]
    _ = Mᵀ * (M * M.adjugate) := by rw [Matrix.mul_assoc]
    _ = Mᵀ := by rw [h2, Matrix.mul_one]

/-- Rotations commute with the cross product. -/
theorem cross_mulVec_of_mem {M : M₃} (hM : M ∈ SO₃) (x y : R³) :
    (M *ᵥ x) ⨯₃ (M *ᵥ y) = M *ᵥ (x ⨯₃ y) := by
  rw [cross_mulVec_mulVec, adjugate_eq_transpose_of_mem hM, Matrix.transpose_transpose]

/-- The transpose of a rotation is a rotation. -/
theorem transpose_mem_of_mem {M : M₃} (hM : M ∈ SO₃) : Mᵀ ∈ SO₃ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact transpose_mul_self_of_mem hM
  · rw [Matrix.det_transpose]
    exact (Matrix.mem_specialOrthogonalGroup_iff.1 hM).2

/-- Rotations preserve dot products. -/
theorem mulVec_dotProduct_mulVec_of_mem {M : M₃} (hM : M ∈ SO₃) (x y : R³) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    transpose_mul_self_of_mem hM, Matrix.one_mulVec]

/-- An orthonormal pair gives a rotation. -/
theorem frameMatrix_mem {x y : R³} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0) :
    frameMatrix x y ∈ SO₃ := by
  have hyx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hxy
  have hcc : (x ⨯₃ y) ⬝ᵥ (x ⨯₃ y) = 1 := by
    rw [cross_dot_cross, hx, hy, hxy, hyx]; ring
  have hxc : x ⬝ᵥ (x ⨯₃ y) = 0 := dot_self_cross x y
  have hyc : y ⬝ᵥ (x ⨯₃ y) = 0 := dot_cross_self x y
  have hcx : (x ⨯₃ y) ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hxc
  have hcy : (x ⨯₃ y) ⬝ᵥ y = 0 := by rw [dotProduct_comm]; exact hyc
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have hij : ((frameMatrix x y)ᵀ * frameMatrix x y) i j =
        (![x, y, x ⨯₃ y] i) ⬝ᵥ (![x, y, x ⨯₃ y] j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, frameMatrix_apply, dotProduct]
    rw [hij]
    fin_cases i <;> fin_cases j <;> simp [hx, hy, hxy, hyx, hcc, hxc, hyc, hcx, hcy]
  · have hdet : (Matrix.of ![x, y, x ⨯₃ y]).det = x ⬝ᵥ y ⨯₃ (x ⨯₃ y) :=
      (triple_product_eq_det _ _ _).symm
    rw [← Matrix.det_transpose, frameMatrix_transpose, hdet, triple_product_permutation,
      triple_product_permutation, hcc]

theorem frameMatrix_mul_transpose {x y : R³} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hxy : x ⬝ᵥ y = 0) : frameMatrix x y * (frameMatrix x y)ᵀ = 1 :=
  mul_transpose_self_of_mem (frameMatrix_mem hx hy hxy)

/-- The frame of a rotated pair is the rotated frame. -/
theorem frameMatrix_mulVec {M : M₃} (hM : M ∈ SO₃) (x y : R³) :
    frameMatrix (M *ᵥ x) (M *ᵥ y) = M * frameMatrix x y := by
  have h := cross_mulVec_of_mem hM x y
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp only [frameMatrix_apply, Matrix.mul_apply]
    simp only [Fin.reduceFinMk, Matrix.cons_val, h]
    simp [Matrix.mulVec, dotProduct]

/-- The exterior identity: the frame of a rotated orthonormal pair times the transposed frame of the
pair is the rotation. -/
theorem frameMatrix_mulVec_mul_transpose {M : M₃} (hM : M ∈ SO₃) {x y : R³}
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0) :
    frameMatrix (M *ᵥ x) (M *ᵥ y) * (frameMatrix x y)ᵀ = M := by
  rw [frameMatrix_mulVec hM, Matrix.mul_assoc, frameMatrix_mul_transpose hx hy hxy,
    Matrix.mul_one]

/-- The transposed frame sends its first vector to the first basis vector. -/
theorem frameMatrix_transpose_mulVec_self {x y : R³} (hx : x ⬝ᵥ x = 1) (hxy : x ⬝ᵥ y = 0) :
    (frameMatrix x y)ᵀ *ᵥ x = ![1, 0, 0] := by
  have hyx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hxy
  have hcx : (x ⨯₃ y) ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact dot_self_cross x y
  rw [frameMatrix_transpose]
  funext i
  fin_cases i
  · simpa [Matrix.mulVec] using hx
  · simpa [Matrix.mulVec] using hyx
  · simpa [Matrix.mulVec] using hcx

/-- The frame sends the first basis vector to its first column. -/
theorem frameMatrix_mulVec_e₀ (x y : R³) : frameMatrix x y *ᵥ ![1, 0, 0] = x := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Normalization of a vector by its dot-product length. -/
def unitNormalize (h : R³) : R³ := (Real.sqrt (h ⬝ᵥ h))⁻¹ • h

theorem dotProduct_self_nonneg' (h : R³) : 0 ≤ h ⬝ᵥ h := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (h i)

theorem unitNormalize_dotProduct_self {h : R³} (hh : h ⬝ᵥ h ≠ 0) :
    unitNormalize h ⬝ᵥ unitNormalize h = 1 := by
  have hpos : 0 < h ⬝ᵥ h := lt_of_le_of_ne (dotProduct_self_nonneg' h) (Ne.symm hh)
  have hs : Real.sqrt (h ⬝ᵥ h) ^ 2 = h ⬝ᵥ h := Real.sq_sqrt hpos.le
  have hs0 : Real.sqrt (h ⬝ᵥ h) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [unitNormalize, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  rw [hs]

theorem unitNormalize_of_dotProduct_self {h : R³} (hh : h ⬝ᵥ h = 1) : unitNormalize h = h := by
  rw [unitNormalize, hh, Real.sqrt_one, inv_one, one_smul]

theorem dotProduct_unitNormalize (x h : R³) :
    x ⬝ᵥ unitNormalize h = (Real.sqrt (h ⬝ᵥ h))⁻¹ * (x ⬝ᵥ h) := by
  rw [unitNormalize, dotProduct_smul, smul_eq_mul]

/-- Every unit vector has a unit vector orthogonal to it. -/
theorem exists_unit_orthogonal {c : R³} (hc : c ⬝ᵥ c = 1) :
    ∃ f : R³, f ⬝ᵥ f = 1 ∧ c ⬝ᵥ f = 0 := by
  have hc' : c 0 * c 0 + c 1 * c 1 + c 2 * c 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hc
  by_cases h0 : c 0 * c 0 < 1
  · let h : R³ := ![1, 0, 0] - c 0 • c
    have hh : h ⬝ᵥ h = 1 - c 0 * c 0 := by
      simp only [h, dotProduct, Fin.sum_univ_three]
      simp
      nlinarith [hc']
    have hne : h ⬝ᵥ h ≠ 0 := by rw [hh]; linarith
    refine ⟨unitNormalize h, unitNormalize_dotProduct_self hne, ?_⟩
    rw [dotProduct_unitNormalize]
    have : c ⬝ᵥ h = 0 := by
      simp only [h, dotProduct, Fin.sum_univ_three]
      simp
      linear_combination (-(c 0)) * hc'
    rw [this, mul_zero]
  · have h1 : c 1 = 0 := by nlinarith [mul_self_nonneg (c 1), mul_self_nonneg (c 2)]
    refine ⟨![0, 1, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    simp [dotProduct, Fin.sum_univ_three, h1]

/-- Rotation matrices have operator norm at most three (every entry is at most one). -/
theorem norm_le_three_of_mem {M : M₃} (hM : M ∈ SO₃) : ‖M‖ ≤ 3 := by
  have hrow : ∀ i, M i 0 * M i 0 + M i 1 * M i 1 + M i 2 * M i 2 = 1 := by
    intro i
    have h := congrFun (congrFun (mul_transpose_self_of_mem hM) i) i
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hentry : ∀ i j, ‖M i j‖₊ ≤ 1 := by
    intro i j
    have h := hrow i
    have hsq : M i j * M i j ≤ 1 := by
      fin_cases j <;> simp <;>
        nlinarith [mul_self_nonneg (M i 0), mul_self_nonneg (M i 1), mul_self_nonneg (M i 2)]
    have habs : |M i j| ≤ 1 := by
      rw [← abs_mul_abs_self] at hsq
      nlinarith [abs_nonneg (M i j)]
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    simpa using habs
  rw [Matrix.linfty_opNorm_def]
  have : ((Finset.univ : Finset (Fin 3)).sup fun i ↦ ∑ j : Fin 3, ‖M i j‖₊) ≤ 3 := by
    refine Finset.sup_le fun i _ ↦ ?_
    calc ∑ j : Fin 3, ‖M i j‖₊ ≤ ∑ _j : Fin 3, (1 : NNReal) := Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = 3 := by simp
  exact_mod_cast this

/-- A vector with dot-product length at most one has sup norm at most one. -/
theorem norm_le_one_of_dotProduct_self_le {v : R³} (hv : v ⬝ᵥ v ≤ 1) : ‖v‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  have hv' : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 ≤ 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hv
  have hsq : v i * v i ≤ 1 := by
    fin_cases i <;> simp <;>
      nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  rw [Real.norm_eq_abs]
  rw [← abs_mul_abs_self] at hsq
  nlinarith [abs_nonneg (v i)]

/-- The matrix-valued frame is a smooth function of the pair. -/
theorem contDiff_frameMatrix {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : R³ × R³ ↦ frameMatrix p.1 p.2) := by
  let A : (Fin 3 → Fin 3 → ℝ) →L[ℝ] M₃ :=
    (show (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] M₃ from LinearMap.id).toContinuousLinearMap
  have h : ContDiff ℝ n (fun p : R³ × R³ ↦ fun i j ↦ frameMatrix p.1 p.2 i j) := by
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    fin_cases i <;> fin_cases j <;> simp [cross_apply] <;> fun_prop
  exact A.contDiff.comp h

end JainFirst.Unconditional.StageGluing.Frames.Transport
