module

public import JainFirst.Floer.Polygon
import Mathlib.Tactic.Module

/-!
# The Cauchy–Riemann residual in a nonzero complex source direction

The perturbed differential is real-linear in its source direction. Evaluating the
residual on a rotated and scaled source basis changes its tangent value by the
corresponding rotated and scaled endomorphism. This is the change required when
passing from the Euclidean disc to a cylindrical strip-like end.
-/

@[expose] public noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Change the complex source direction of the residual by `a`. -/
def crDirectionChange (J : V →ₗ[ℝ] V) (a : ℂ) : V →ₗ[ℝ] V :=
  a.re • LinearMap.id - a.im • J

@[simp]
theorem crDirectionChange_apply (J : V →ₗ[ℝ] V) (a : ℂ) (x : V) :
    crDirectionChange J a x = a.re • x - a.im • J x := rfl

theorem crDirectionChange_conj_apply (J : V →ₗ[ℝ] V) (hJ : ∀ x, J (J x) = -x)
    (a : ℂ) (x : V) :
    crDirectionChange J (star a) (crDirectionChange J a x) = Complex.normSq a • x := by
  simp only [crDirectionChange_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, map_sub,
    map_smul, hJ, Complex.normSq_apply]
  module

theorem crDirectionChange_injective (J : V →ₗ[ℝ] V) (hJ : ∀ x, J (J x) = -x)
    {a : ℂ} (ha : a ≠ 0) : Function.Injective (crDirectionChange J a) := by
  intro x y hxy
  have hs := congrArg (crDirectionChange J (star a)) hxy
  rw [crDirectionChange_conj_apply J hJ, crDirectionChange_conj_apply J hJ] at hs
  have hpos := Complex.normSq_pos.mpr ha
  have hinv := congrArg (fun v : V ↦ (Complex.normSq a)⁻¹ • v) hs
  simpa [smul_smul, hpos.ne'] using hinv

end LinearAlgebra

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_crDirectionChange_apply_le (J : V →L[ℝ] V) (a : ℂ) (x : V) :
    ‖crDirectionChange J.toLinearMap a x‖ ≤ (1 + ‖J‖) * ‖a‖ * ‖x‖ := by
  rw [crDirectionChange_apply]
  calc
    ‖a.re • x - a.im • J x‖ ≤ ‖a.re‖ * ‖x‖ + ‖a.im‖ * ‖J x‖ := by
      simpa only [norm_smul] using norm_sub_le (a.re • x) (a.im • J x)
    _ ≤ ‖a‖ * ‖x‖ + ‖a‖ * (‖J‖ * ‖x‖) := by
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)) ?_
      · simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm a
      · exact mul_le_mul (by simpa only [Real.norm_eq_abs] using Complex.abs_im_le_norm a)
          (J.le_opNorm x) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

end Normed

section Polygon

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {σ : SmoothTwoForm I M}

namespace PolygonData

/-- The Hamiltonian-perturbed differential is linear in the two real source slots. -/
theorem derivative_re_im (Q : PolygonData d σ) (u : ℂ → M) (z a : ℂ) :
    Q.derivative u z a =
      a.re • Q.derivative u z 1 + a.im • Q.derivative u z Complex.I := by
  have ha : a.re • (1 : ℂ) + a.im • Complex.I = a := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hdu : mfderiv 𝓘(ℝ, ℂ) I u z a =
      a.re • mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) + a.im • mfderiv 𝓘(ℝ, ℂ) I u z Complex.I := by
    let D : ℂ →L[ℝ] TangentSpace I (u z) := mfderiv 𝓘(ℝ, ℂ) I u z
    change D a = a.re • D 1 + a.im • D Complex.I
    calc
      D a = D (a.re • (1 : ℂ) + a.im • Complex.I) := congrArg D ha.symm
      _ = _ := (D.map_add _ _).trans (congrArg₂ (· + ·) (D.map_smul a.re 1) (D.map_smul a.im Complex.I))
  simp only [PolygonData.derivative, hdu, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, zero_smul, one_smul, sub_zero]
  module

/-- The actual polygon residual evaluated on a complex source direction. -/
def residualAlong (Q : PolygonData d σ) (u : ℂ → M) (z a : ℂ) :
    TangentSpace I (u z) :=
  Q.derivative u z (Complex.I * a) - Q.complexStructure z (u z) (Q.derivative u z a)

@[simp]
theorem residualAlong_one (Q : PolygonData d σ) (u : ℂ → M) (z : ℂ) :
    Q.residualAlong u z 1 =
      Q.derivative u z Complex.I - Q.complexStructure z (u z) (Q.derivative u z 1) := by
  simp [residualAlong]

/-- Pointwise coordinate conversion of the full residual, including both Hamiltonian fields. -/
theorem residualAlong_eq_crDirectionChange (Q : PolygonData d σ) (u : ℂ → M) (z a : ℂ) :
    Q.residualAlong u z a =
      crDirectionChange ((Q.complexStructure z).toEndomorphism (u z)).toLinearMap a
        (Q.residualAlong u z 1) := by
  rw [residualAlong, derivative_re_im Q u z (Complex.I * a), derivative_re_im Q u z a,
    residualAlong_one, crDirectionChange_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add]
  let J : TangentSpace I (u z) →L[ℝ] TangentSpace I (u z) :=
    (Q.complexStructure z).toEndomorphism (u z)
  change (-a.im) • Q.derivative u z 1 + a.re • Q.derivative u z Complex.I -
      J (a.re • Q.derivative u z 1 + a.im • Q.derivative u z Complex.I) =
    a.re • (Q.derivative u z Complex.I - J (Q.derivative u z 1)) -
      a.im • J (Q.derivative u z Complex.I - J (Q.derivative u z 1))
  have hJ (x : TangentSpace I (u z)) : J (J x) = -x :=
    (Q.complexStructure z).apply_apply _ x
  simp only [map_add, map_sub, map_smul, hJ]
  module

/-- Changing to a nonzero source direction preserves the original physical equation. -/
theorem residualAlong_eq_zero_iff (Q : PolygonData d σ) (u : ℂ → M) (z : ℂ)
    {a : ℂ} (ha : a ≠ 0) :
    Q.residualAlong u z a = 0 ↔
      Q.derivative u z Complex.I = Q.complexStructure z (u z) (Q.derivative u z 1) := by
  rw [residualAlong_eq_crDirectionChange,
    ← (crDirectionChange ((Q.complexStructure z).toEndomorphism (u z)).toLinearMap a).map_zero]
  rw [(crDirectionChange_injective ((Q.complexStructure z).toEndomorphism (u z)).toLinearMap
    ((Q.complexStructure z).apply_apply (u z)) ha).eq_iff, residualAlong_one, sub_eq_zero]

end PolygonData
end Polygon

end JainFirst.Floer
