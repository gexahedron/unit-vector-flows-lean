module

public import JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge
public import JainFirst.Native.StripAnalysis.StripRealOrthogonalGauge
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.LinearAlgebra.Complex.Module
import all TauCeti.LinearAlgebra.Complex.Module
import all JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge
import Mathlib.Tactic.Group

/-!
# Smooth unitary normalization of the two ends

Two prescribed unitary endpoint changes of coordinates extend to a smooth
longitudinal unitary gauge that is constant on both tails. The construction
diagonalizes one fixed matrix and interpolates its finitely many eigenvalue
angles. It does not choose eigenvectors along the strip.
-/

public noncomputable section

open Complex Matrix Matrix.UnitaryGroup TauCeti
open scoped ContDiff Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ

/-- A real coordinate change which preserves both the complex structure and the
symplectic form is the action of an actual unitary matrix. -/
theorem exists_stripUnitary_of_complex_symplectic_equiv {n : ℕ}
    (e : EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℂ (Fin n))
    (hI : ∀ x, e (Complex.I • x) = Complex.I • e x)
    (hω : ∀ x y, (inner ℂ (e x) (e y)).im = (inner ℂ x y).im) :
    ∃ U₁ : U n, ∀ x, Matrix.UnitaryGroup.toLinearIsometryEquiv U₁ x = e x := by
  let f := e.toLinearMap.complexOfMapISmul hI
  let F : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    LinearEquiv.ofBijective f e.bijective
  have hInner (x y : EuclideanSpace ℂ (Fin n)) : inner ℂ (F x) (F y) = inner ℂ x y := by
    change inner ℂ (e x) (e y) = inner ℂ x y
    apply Complex.ext
    · have h := hω x (Complex.I • y)
      rw [hI, inner_smul_right, inner_smul_right] at h
      simpa only [Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add] using h
    · exact hω x y
  obtain ⟨U₁, hU₁⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (F.isometryOfInner hInner)
  refine ⟨U₁, fun x ↦ ?_⟩
  rw [hU₁]
  rfl

/-- Any two unitary end identifications extend to one smooth unitary gauge with
literal constant tails. The frame choices in the compact part are unrestricted. -/
theorem exists_smooth_stripUnitary_plateau {n : ℕ} (L R : U n) :
    ∃ C : ℝ → U n,
      ContDiff ℝ ∞ (fun s ↦ (C s : Mat n)) ∧
      (∀ s ≤ -1, C s = L) ∧ (∀ s ≥ 1, C s = R) := by
  obtain ⟨V, hV⟩ := exists_conj_mem_unitaryTorus (L⁻¹ * R)
  obtain ⟨z, hz⟩ := mem_unitaryTorus_iff_exists_unitaryTorusHom.mp hV
  choose θ hθ using fun i : Fin n ↦ Circle.exp_surjective (z i)
  let χ := TauCeti.Floer.pregluingCutoff
  have hχ : ContDiff ℝ ∞ χ := TauCeti.Floer.contDiff_pregluingCutoff
  let D (s : ℝ) := unitaryTorusHom (Fin n) (fun i ↦ Circle.exp ((1 - χ s) * θ i))
  have hD : ContDiff ℝ ∞ (fun s ↦ (D s : Mat n)) := by
    apply contDiff_diagonal_unitary
    intro i
    simp only [Circle.coe_exp]
    apply ContDiff.cexp
    exact (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.sub hχ).mul contDiff_const)).mul contDiff_const
  have hDL (s : ℝ) (hs : s ≤ -1) : D s = 1 := by
    simp only [D, χ, TauCeti.Floer.pregluingCutoff_of_le_neg_one hs, sub_self,
      zero_mul, Circle.exp_zero]
    exact map_one (unitaryTorusHom (Fin n))
  have hDR (s : ℝ) (hs : 1 ≤ s) : D s = unitaryTorusHom (Fin n) z := by
    simp only [D, χ, TauCeti.Floer.pregluingCutoff_of_one_le hs, sub_zero, one_mul]
    exact congrArg (unitaryTorusHom (Fin n)) (funext hθ)
  let C (s : ℝ) := L * V⁻¹ * D s * V
  refine ⟨C, ?_, ?_, ?_⟩
  · exact contDiff_complexMatrix_mul
      (contDiff_complexMatrix_mul contDiff_const hD) contDiff_const
  · intro s hs
    change L * V⁻¹ * D s * V = L
    rw [hDL s hs]
    simp [mul_assoc]
  · intro s hs
    change L * V⁻¹ * D s * V = R
    rw [hDR s hs, hz]
    group

end JainFirst.Native.StripAnalysis
