module

public import JainFirst.DiscSobolev
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import all JainFirst.DiscSobolev

/-!
# Pointwise algebra of the glued Cauchy–Riemann operator (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9): the glued
operator is the conjugate of the pieces through a complex trivialization of the glued bundle; on the
closed disc it is the operator `∂̄ + B` of McDuff–Salamon, *J-holomorphic curves*, 2nd ed.,
Theorem C.1.10. This module contains the pointwise algebra used to identify the literal jet rows of
the polygon and cap operators with `∂̄ + B` after a gauge.

* `apply_add_I_smul_apply`: **Wirtinger identity in a conformal frame.** For a real-linear
  `L : ℂ →L[ℝ] E` and `f : ℂ`, `L f + I • L (I f) = (2 conj f) • conjWirtingerPartL L`.
* `gauge_sub_apply`: a real-linear `G` with `G ∘ J' = I • G` sends the row principal part
  `c - J' b` to `-I • (G b + I • G c)`.
* `gauge_row_conj`: **the conjugation identity** of a row `A₂ (c - J' b) + A₀ a` in a gauge, with
  explicit zeroth-order coefficient.
* `cap_row_conj`: the same for the constant cap row `b + J c` and a constant gauge.
* `exists_complexEquiv`: a complex structure on a real space of dimension `2 r` is complex-linearly
  equivalent to `Fin r → ℂ`.
-/

public noncomputable section

open Complex

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.DiscSobolev

section Wirtinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem conjWirtingerPartL_apply' (L : ℂ →L[ℝ] E) :
    conjWirtingerPartL L = (2 : ℂ)⁻¹ • (L 1 + I • L I) := by
  simp [conjWirtingerPartL]

/-- A real-linear map on `ℂ` in the real basis `1, I`. -/
theorem clm_apply_eq (L : ℂ →L[ℝ] E) (f : ℂ) :
    L f = (f.re : ℂ) • L 1 + (f.im : ℂ) • L I := by
  have hf : f = f.re • (1 : ℂ) + f.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hf]
  rw [map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]

/-- **Wirtinger identity in a conformal frame**: derivatives along `f` and `I f` combine to the
conjugate Wirtinger derivative. -/
theorem apply_add_I_smul_apply (L : ℂ →L[ℝ] E) (f : ℂ) :
    L f + I • L (I * f) = (2 * (starRingEnd ℂ) f) • conjWirtingerPartL L := by
  rw [clm_apply_eq L f, clm_apply_eq L (I * f), conjWirtingerPartL_apply']
  have h1 : (I * f).re = -f.im := by simp
  have h2 : (I * f).im = f.re := by simp
  have hc : (starRingEnd ℂ) f = (f.re : ℂ) - (f.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [h1, h2, hc, smul_smul]
  match_scalars
  · ring
  · linear_combination (f.im : ℂ) * I_sq

end Wirtinger

section Gauge

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A gauge intertwining `J'` with `I` turns the row principal part into `-I` times the
Cauchy–Riemann combination. -/
theorem gauge_sub_apply (G : V →L[ℝ] E) (J' : V →L[ℝ] V) (hG : ∀ v, G (J' v) = I • G v)
    (b c : V) : G (c - J' b) = -(I • (G b + I • G c)) := by
  rw [map_sub, hG, smul_add, smul_smul, I_mul_I, neg_one_smul]
  abel

/-- **Conjugation identity of a row in a gauge.** Let `G : V → E` intertwine `J'` with `I`, let
`A₂` be invertible, and let `L v = DG v a + G (Dξ v)` be the derivative of `z ↦ G(z) ξ(z)` at a point
where `ξ = a`, `DG` the derivative of the gauge and `Dξ` the derivative of the field. For the row
`R (a, b, c) = A₂ (c - J' b) + A₀ a` and a nonzero frame vector `f`,
`(-2 I conj f)⁻¹ • G (A₂⁻¹ (R (a, Dξ f, Dξ (I f)))) = ∂̄ (G ξ) + B a` with the explicit zeroth-order
term `B a = (-2 I conj f)⁻¹ • G (A₂⁻¹ (A₀ a)) - conjWirtingerPartL (DG · a)`. -/
theorem gauge_row_conj (G : V →L[ℝ] E) (J' : V →L[ℝ] V) (hG : ∀ v, G (J' v) = I • G v)
    (A₂ : V ≃L[ℝ] V) (A₀ : V →L[ℝ] V) (DG : ℂ →L[ℝ] V →L[ℝ] E) (Dξ : ℂ →L[ℝ] V) (a : V)
    {f : ℂ} (hf : f ≠ 0) :
    ((-2 * I * (starRingEnd ℂ) f)⁻¹ : ℂ) •
        G (A₂.symm (A₂ (Dξ (I * f) - J' (Dξ f)) + A₀ a)) =
      conjWirtingerPartL (DG.flip a + G.comp Dξ) +
        (((-2 * I * (starRingEnd ℂ) f)⁻¹ : ℂ) • G (A₂.symm (A₀ a)) -
          conjWirtingerPartL (DG.flip a)) := by
  have hcf : (starRingEnd ℂ) f ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hf
  have hne : (-2 * I * (starRingEnd ℂ) f : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hcf
  have hW := apply_add_I_smul_apply (G.comp Dξ) f
  simp only [ContinuousLinearMap.comp_apply] at hW
  have hs : ((-2 * I * (starRingEnd ℂ) f)⁻¹ : ℂ) * I * (2 * (starRingEnd ℂ) f) = -1 := by
    rw [mul_assoc, show (I * (2 * (starRingEnd ℂ) f) : ℂ) = -(-2 * I * (starRingEnd ℂ) f) by ring,
      mul_neg, inv_mul_cancel₀ hne]
  rw [map_add A₂.symm, A₂.symm_apply_apply, map_add G, gauge_sub_apply G J' hG, hW,
    map_add (conjWirtingerPartL (E := E)), smul_add, smul_neg, smul_smul, smul_smul, hs,
    neg_one_smul, neg_neg]
  abel

/-- **The constant cap row in a constant gauge**: for `G ∘ J = I • G`, the row `b + J c` of the
jet `(a, Dη f, Dη (I f))` is `2 conj f` times the conjugate Wirtinger derivative of `G η`. -/
theorem cap_row_conj (G : V →L[ℝ] E) (J : V →L[ℝ] V) (hG : ∀ v, G (J v) = I • G v)
    (Dη : ℂ →L[ℝ] V) {f : ℂ} (hf : f ≠ 0) :
    ((2 * (starRingEnd ℂ) f)⁻¹ : ℂ) • G (Dη f + J (Dη (I * f))) =
      conjWirtingerPartL (G.comp Dη) := by
  have hcf : (starRingEnd ℂ) f ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hf
  have hne : (2 * (starRingEnd ℂ) f : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hcf
  have hW := apply_add_I_smul_apply (G.comp Dη) f
  simp only [ContinuousLinearMap.comp_apply] at hW
  rw [map_add, hG, hW, smul_smul, inv_mul_cancel₀ hne, one_smul]

end Gauge

section ComplexEquiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Complex normal form.** A complex structure `J` on a real space of dimension `2 r` is
complex-linearly equivalent to `Fin r → ℂ`: there is a real-linear isomorphism `A` with
`A (J v) = I • A v`. -/
theorem exists_complexEquiv (J : V →L[ℝ] V) (hJ : J * J = -1) {r : ℕ}
    (hr : Module.finrank ℝ V = 2 * r) :
    ∃ A : V ≃L[ℝ] (Fin r → ℂ), ∀ v, A (J v) = I • A v := by
  let Jl : Module.End ℝ V := J.toLinearMap
  have hJl : Jl * Jl = -1 := by
    ext v
    have := congrArg (fun T : V →L[ℝ] V ↦ T v) hJ
    simpa [Jl] using this
  let φ : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.lift ⟨Jl, hJl⟩
  let _ : Module ℂ V := Module.compHom V φ.toRingHom
  have hsmul : ∀ (c : ℂ) (v : V), c • v = φ c v := fun _ _ ↦ rfl
  have : IsScalarTower ℝ ℂ V := by
    refine ⟨fun x c v ↦ ?_⟩
    rw [hsmul, hsmul, map_smul]
    rfl
  have : Module.Finite ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hfin : Module.finrank ℂ V = r := by
    have h := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex, hr] at h
    omega
  let e : V ≃ₗ[ℂ] (Fin r → ℂ) := LinearEquiv.ofFinrankEq V (Fin r → ℂ) (by simp [hfin])
  let eR : V ≃ₗ[ℝ] (Fin r → ℂ) := e.restrictScalars ℝ
  refine ⟨eR.toContinuousLinearEquiv, fun v ↦ ?_⟩
  have hI : J v = (I : ℂ) • v := by
    rw [hsmul]
    simp [φ, Complex.lift_apply, Jl]
  change eR (J v) = I • eR v
  rw [hI]
  exact e.map_smul I v

end ComplexEquiv

end JainFirst.Unconditional.Polygon.Caps.Excision
