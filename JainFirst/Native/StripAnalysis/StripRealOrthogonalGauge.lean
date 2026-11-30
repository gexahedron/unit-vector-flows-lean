module

public import JainFirst.Native.StripAnalysis.StripScalarCrossingProfile
public import TauCeti.Analysis.InnerProductSpace.Reflection
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean

/-! Orientation-preserving real end rotations admit exact smooth plateau interpolation. -/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

/-- Complexification of a real orthogonal matrix preserves products and unitarity. -/
@[expose] def stripOrthogonalComplexification {n : Type*} [Fintype n] [DecidableEq n] :
    unitaryGroup n ℝ →* unitaryGroup n ℂ where
  toFun O := ⟨(O : Matrix n n ℝ).map ((↑) : ℝ → ℂ), map_ofReal_mem_unitaryGroup O.2⟩
  map_one' := Subtype.ext (map_one Complex.ofRealHom.mapMatrix)
  map_mul' O P := Subtype.ext (map_mul Complex.ofRealHom.mapMatrix
    (O : Matrix n n ℝ) (P : Matrix n n ℝ))

@[simp] theorem stripOrthogonalComplexification_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (O : unitaryGroup n ℝ) :
    (stripOrthogonalComplexification O : Matrix n n ℂ) = (O : Matrix n n ℝ).map ((↑) : ℝ → ℂ) := rfl

/-- The first real axis can correct the orientation of a real orthogonal frame. -/
theorem exists_stripOrthogonal_det_correction {n : ℕ} (O : unitaryGroup (Fin (n + 1)) ℝ) :
    ∃ (S : unitaryGroup (Fin (n + 1)) ℝ) (d : Fin (n + 1) → ℝ),
      (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = diagonal d ∧ (∀ i, d i ^ 2 = 1) ∧
      ((O * S : unitaryGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 ∧
      ((S * O : unitaryGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 := by
  let a : ℝ := (O : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det
  have ha : a ^ 2 = 1 := by
    simpa only [a, pow_two, star_trivial] using
      Unitary.star_mul_self_of_mem (det_of_mem_unitary O.2)
  let d (i : Fin (n + 1)) := if i = 0 then a else 1
  have hd (i : Fin (n + 1)) : d i ^ 2 = 1 := by
    by_cases hi : i = 0 <;> simp [d, hi, ha]
  have hD : diagonal d ∈ unitaryGroup (Fin (n + 1)) ℝ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    have he : (fun i : Fin (n + 1) ↦ (star d) i * d i) = fun _ ↦ (1 : ℝ) := by
      funext i
      simpa only [Pi.star_apply, star_trivial, ← pow_two] using hd i
    rw [he, diagonal_one]
  let S : unitaryGroup (Fin (n + 1)) ℝ := ⟨diagonal d, hD⟩
  have hS : (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = a := by simp [S, d, Matrix.det_diagonal]
  refine ⟨S, d, rfl, hd, ?_, ?_⟩
  · rw [UnitaryGroup.mul_val, Matrix.det_mul, hS, show (O : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = a from rfl, ← pow_two, ha]
  · rw [UnitaryGroup.mul_val, Matrix.det_mul, hS, show (O : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = a from rfl, ← pow_two, ha]

private theorem exists_smooth_matrix_path_from_one {n : Type*} [Fintype n] [DecidableEq n]
    (O : unitaryGroup n ℝ) (hO : (O : Matrix n n ℝ).det = 1) :
    ∃ U : ℝ → unitaryGroup n ℝ, ContDiff ℝ ∞ (fun t ↦ (U t : Matrix n n ℝ)) ∧
      U 0 = 1 ∧ U 1 = O := by
  let Q := toLinearIsometryEquiv O
  have hQ : (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1 := by
    rw [LinearEquiv.coe_det]
    exact (det_toLinearIsometryEquiv O).trans hO
  obtain ⟨e, he, he₀, he₁⟩ := Q.exists_contDiff_path_of_det_eq_one hQ
  let b := EuclideanSpace.basisFun n ℝ
  let U (t : ℝ) : unitaryGroup n ℝ :=
    ⟨(e t).toLinearIsometry.toLinearMap.toMatrix b.toBasis b.toBasis,
      (e t).toMatrix_mem_unitaryGroup b b⟩
  have hUeq (t : ℝ) : toLinearIsometryEquiv (U t) = e t := by
    have hM : toEuclideanLin (U t : Matrix n n ℝ) = (e t).toLinearIsometry.toLinearMap := by
      change toEuclideanLin
        ((e t).toLinearIsometry.toLinearMap.toMatrix b.toBasis b.toBasis) = _
      rw [toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
    apply LinearIsometryEquiv.ext
    intro v
    rw [toLinearIsometryEquiv_apply]
    exact LinearMap.congr_fun hM v
  refine ⟨U, ?_, toLinearIsometryEquiv_injective ?_, toLinearIsometryEquiv_injective ?_⟩
  · apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    have hj : ContDiff ℝ ∞ (fun t ↦ e t (b j)) :=
      (he.of_le le_top).comp (contDiff_id.prodMk contDiff_const)
    change ContDiff ℝ ∞ (fun t ↦ ((e t).toLinearIsometry.toLinearMap.toMatrix b.toBasis b.toBasis) i j)
    simp only [LinearMap.toMatrix_apply, LinearIsometry.coe_toLinearMap, b, OrthonormalBasis.coe_toBasis]
    exact (EuclideanSpace.proj i).contDiff.comp hj
  · rw [hUeq, map_one]
    exact LinearIsometryEquiv.ext he₀
  · rw [hUeq]
    exact LinearIsometryEquiv.ext he₁

/-- A smooth path of real orthogonal frames can take specified positive-orientation
constant values on its two tails. -/
theorem exists_smooth_stripOrthogonal_plateau {n : Type*} [Fintype n] [DecidableEq n]
    (L R : unitaryGroup n ℝ) (hL : (L : Matrix n n ℝ).det = 1)
    (hR : (R : Matrix n n ℝ).det = 1) :
    ∃ O : ℝ → unitaryGroup n ℝ, ContDiff ℝ ∞ (fun t ↦ (O t : Matrix n n ℝ)) ∧
      (∀ s ≤ -1, O s = L) ∧ (∀ s ≥ 1, O s = R) := by
  obtain ⟨A, hA, ha₀, ha₁⟩ := exists_smooth_matrix_path_from_one L hL
  obtain ⟨B, hB, hb₀, hb₁⟩ := exists_smooth_matrix_path_from_one R hR
  let χ := TauCeti.Floer.pregluingCutoff
  have hχ : ContDiff ℝ ∞ χ := TauCeti.Floer.contDiff_pregluingCutoff
  let O (s : ℝ) := A (χ s) * B (1 - χ s)
  have hA' := hA.comp hχ
  have hB' := hB.comp ((contDiff_const (c := (1 : ℝ))).sub hχ)
  refine ⟨O, ?_, ?_, ?_⟩
  · apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    change ContDiff ℝ ∞ fun s ↦
      ((A (χ s) : Matrix n n ℝ) * (B (1 - χ s) : Matrix n n ℝ)) i j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ ↦
      (contDiff_pi.1 (contDiff_pi.1 hA' i) k).mul (contDiff_pi.1 (contDiff_pi.1 hB' k) j)
  · intro s hs
    simp [O, χ, TauCeti.Floer.pregluingCutoff_of_le_neg_one hs, ha₁, hb₀]
  · intro s hs
    simp [O, χ, TauCeti.Floer.pregluingCutoff_of_one_le hs, ha₀, hb₁]

end JainFirst.Native.StripAnalysis

