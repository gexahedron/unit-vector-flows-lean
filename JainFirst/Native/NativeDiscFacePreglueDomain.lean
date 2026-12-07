module

public import Mathlib.Analysis.Complex.RealDeriv
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A cutoff Cayley insertion of a marked disc

For a nonnegative real cutoff `β` with `β 0 > 0` and a positive scale `ε`,
the formula `(z - I * ε * β z) / (z + I * ε * β z)` is nonsingular on the
closed upper half-plane. It takes values in the closed unit disc, takes the
real boundary to the unit circle, and equals the marked point `1` wherever
the cutoff vanishes. On the core where the cutoff is one it is the ordinary
Cayley transform at scale `ε`.

All statements concern the explicit map. Its denominator and image properties
are proved, rather than supplied as pregluing assumptions. A concrete cutoff
and attachment to the original marked disc are separate constructions.
-/

@[expose] public noncomputable section

open Complex Set
open scoped ContDiff

namespace JainFirst.NativeDiscFacePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The source half-plane in the original complex orientation. -/
def upperHalfPlane : Set ℂ := {z | 0 ≤ z.im}

/-- The ordinary Cayley map, with the point at infinity marked by `1`. -/
def standardCayley (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

/-- A Cayley insertion with a variable real height that vanishes outside the
chosen cutoff. -/
def cutoffCayley (β : ℂ → ℝ) (ε : ℝ) (z : ℂ) : ℂ :=
  (z - Complex.I * (ε * β z : ℝ)) / (z + Complex.I * (ε * β z : ℝ))

/-- The denominator cannot vanish on the closed half-plane. The only possible
point from its real and imaginary parts would be `0`, where the cutoff is
strictly positive. -/
theorem cutoffCayley_denominator_ne_zero (β : ℂ → ℝ)
    (hβ : ∀ z, 0 ≤ β z) (hβ₀ : 0 < β 0) {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    z + Complex.I * (ε * β z : ℝ) ≠ 0 := by
  intro h
  have hr : z.re = 0 := by
    have := congrArg Complex.re h
    simpa using this
  have hi : z.im + ε * β z = 0 := by
    have := congrArg Complex.im h
    simpa using this
  have ht : 0 ≤ ε * β z := mul_nonneg hε.le (hβ z)
  have hz' : 0 ≤ z.im := hz
  have hi₀ : z.im = 0 := by linarith
  have hz₀ : z = 0 := Complex.ext hr hi₀
  subst z
  have hp : 0 < ε * β 0 := mul_pos hε hβ₀
  simp only [Complex.zero_im, zero_add] at hi
  linarith

/-- The numerator has no larger norm than the denominator on the closed
half-plane. This is the identity with difference `4 * im z * ε * β z`. -/
theorem cutoffCayley_numerator_norm_le (β : ℂ → ℝ)
    (hβ : ∀ z, 0 ≤ β z) {ε : ℝ} (hε : 0 ≤ ε)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖z - Complex.I * (ε * β z : ℝ)‖ ≤ ‖z + Complex.I * (ε * β z : ℝ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add,
    add_zero]
  have ht : 0 ≤ ε * β z := mul_nonneg hε (hβ z)
  have hz' : 0 ≤ z.im := hz
  nlinarith [mul_nonneg hz' ht]

/-- The explicit insertion takes the entire closed upper half-plane into the
closed unit disc. -/
theorem cutoffCayley_norm_le_one (β : ℂ → ℝ)
    (hβ : ∀ z, 0 ≤ β z) (hβ₀ : 0 < β 0) {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ upperHalfPlane) : ‖cutoffCayley β ε z‖ ≤ 1 := by
  rw [cutoffCayley, norm_div]
  exact (div_le_one (norm_pos_iff.mpr
    (cutoffCayley_denominator_ne_zero β hβ hβ₀ hε hz))).2
      (cutoffCayley_numerator_norm_le β hβ hε.le hz)

/-- The straight boundary is mapped to the unit circle, including the marked
insertion centre. -/
theorem cutoffCayley_norm_eq_one_of_im_eq_zero (β : ℂ → ℝ)
    (hβ : ∀ z, 0 ≤ β z) (hβ₀ : 0 < β 0) {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : z.im = 0) : ‖cutoffCayley β ε z‖ = 1 := by
  have hnorm : ‖z - Complex.I * (ε * β z : ℝ)‖ =
      ‖z + Complex.I * (ε * β z : ℝ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, hz]
  rw [cutoffCayley, norm_div, hnorm]
  exact div_self (norm_ne_zero_iff.mpr
    (cutoffCayley_denominator_ne_zero β hβ hβ₀ hε (by simp [upperHalfPlane, hz])))

/-- Outside the cutoff the insertion is exactly the marked boundary value,
without a piecewise definition or a removable-singularity convention. -/
theorem cutoffCayley_eq_one_of_cutoff_eq_zero (β : ℂ → ℝ)
    (hβ₀ : 0 < β 0) (ε : ℝ) {z : ℂ} (hz : β z = 0) :
    cutoffCayley β ε z = 1 := by
  have hzne : z ≠ 0 := by
    intro h
    subst z
    exact hβ₀.ne' hz
  simp [cutoffCayley, hz, hzne]

/-- Exact core rescaling: the same cutoff map, evaluated at `ε * ζ`, recovers
the original Cayley parametrization whenever that point lies in the core. -/
theorem cutoffCayley_rescale_core (β : ℂ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ζ : ℂ) (hcore : β ((ε : ℂ) * ζ) = 1) :
    cutoffCayley β ε ((ε : ℂ) * ζ) = standardCayley ζ := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  unfold cutoffCayley standardCayley
  rw [hcore, mul_one]
  have hn : (ε : ℂ) * ζ - Complex.I * (ε : ℂ) = (ε : ℂ) * (ζ - Complex.I) := by ring
  have hd : (ε : ℂ) * ζ + Complex.I * (ε : ℂ) = (ε : ℂ) * (ζ + Complex.I) := by ring
  rw [hn, hd, mul_div_mul_left _ _ hεc]

/-- Smoothness on the closed half-plane follows from the actual nonvanishing
denominator. Smoothness of the original cutoff is the only regularity input. -/
theorem contDiffOn_cutoffCayley (β : ℂ → ℝ)
    (hβ : ∀ z, 0 ≤ β z) (hβ₀ : 0 < β 0) {ε : ℝ} (hε : 0 < ε)
    (hβs : ContDiffOn ℝ ∞ β upperHalfPlane) :
    ContDiffOn ℝ ∞ (cutoffCayley β ε) upperHalfPlane := by
  have ht : ContDiffOn ℝ ∞ (fun z : ℂ ↦ ε * β z) upperHalfPlane :=
    contDiffOn_const.mul hβs
  have htc : ContDiffOn ℝ ∞ (fun z : ℂ ↦ ((ε * β z : ℝ) : ℂ)) upperHalfPlane :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ht
  have hI : ContDiffOn ℝ ∞ (fun z : ℂ ↦ Complex.I * (ε * β z : ℝ)) upperHalfPlane :=
    contDiffOn_const.mul htc
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ ↦ z - Complex.I * (ε * β z : ℝ)) upperHalfPlane :=
    contDiffOn_id.sub hI
  have hd : ContDiffOn ℝ ∞ (fun z : ℂ ↦ z + Complex.I * (ε * β z : ℝ)) upperHalfPlane :=
    contDiffOn_id.add hI
  unfold cutoffCayley
  simp only [div_eq_mul_inv]
  exact hn.mul (hd.inv (fun z hz ↦ cutoffCayley_denominator_ne_zero β hβ hβ₀ hε hz))

end JainFirst.NativeDiscFacePreglue
