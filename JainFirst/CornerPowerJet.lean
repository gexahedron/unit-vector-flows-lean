module

public import JainFirst.CornerHolomorphicPower
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import all JainFirst.CornerCapWeightedHalfDisc

/-! The weighted radial and angular raw slots under the holomorphic corner multiplier. -/

public noncomputable section

open Complex ComplexConjugate MeasureTheory Set TauCeti
open scoped ContDiff

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The exact scalar multiplying the original value on a weighted four-jet. -/
def fourCornerMultiplier (δ : ℝ) (z : ℂ) : ℂ :=
  (radialWeight (capWeightExponent δ 4) z : ℂ) * upperCornerPower (fourCornerExponent δ) z

theorem norm_fourCornerMultiplier (δ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖fourCornerMultiplier δ z‖ = ‖z‖⁻¹ := norm_fourCornerPower_weighted δ hz

private theorem fderiv_upperCornerPower_smul_apply {a : ℝ} {v : ℂ → V} {z : ℂ}
    (hIm : 0 ≤ z.im) (hz : z ≠ 0) (hv : DifferentiableAt ℝ v z) (b : ℂ) :
    fderiv ℝ (fun z' ↦ upperCornerPower a z' • v z') z b =
      upperCornerPower a z • fderiv ℝ v z b +
        (((a : ℂ) * upperCornerPower a z * z⁻¹) * b) • v z := by
  have hd := (hasDerivAt_upperCornerPower a hIm hz).hasFDerivAt.restrictScalars ℝ
  rw [fderiv_fun_smul hd.differentiableAt hv, hd.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm b]

/-- On an actual smooth jet, the weighted cylindrical derivatives consist of the
rotated Euclidean derivatives and the explicitly prescribed value-slot corrections. -/
theorem weightedCylindricalJet_fourCornerPower (δ : ℝ) {v : ℂ → V} {z : ℂ}
    (hIm : 0 ≤ z.im) (hz : z ≠ 0) (hv : DifferentiableAt ℝ v z) :
    let a := fourCornerExponent δ
    let g := fourCornerMultiplier δ z
    radialWeight (capWeightExponent δ 4) z •
      cylindricalJet (fun w ↦ upperCornerPower a w • v w) z =
      (g • v z,
       g • fderiv ℝ v z (Real.pi • z) + ((Real.pi * a : ℝ) : ℂ) • (g • v z),
       g • fderiv ℝ v z (Real.pi • (Complex.I * z)) +
         ((Real.pi * a : ℝ) * Complex.I) • (g • v z)) := by
  let a := fourCornerExponent δ
  let h := upperCornerPower a z
  let m := radialWeight (capWeightExponent δ 4) z
  have h₁ : ((a : ℂ) * h * z⁻¹) * (Real.pi • z) = ((Real.pi * a : ℝ) : ℂ) * h := by
    rw [Complex.real_smul, Complex.ofReal_mul]
    field_simp
  have h₂ : ((a : ℂ) * h * z⁻¹) * (Real.pi • (Complex.I * z)) =
      ((Real.pi * a : ℝ) * Complex.I) * h := by
    rw [Complex.real_smul, Complex.ofReal_mul]
    field_simp
  have hG : (m : ℂ) * h = fourCornerMultiplier δ z := rfl
  have hG₁ : (m : ℂ) * (((Real.pi * a : ℝ) : ℂ) * h) =
      ((Real.pi * a : ℝ) : ℂ) * fourCornerMultiplier δ z := by
    rw [← hG]
    ring
  have hG₂ : (m : ℂ) * (((Real.pi * a : ℝ) * Complex.I) * h) =
      ((Real.pi * a : ℝ) * Complex.I) * fourCornerMultiplier δ z := by
    rw [← hG]
    ring
  change m • cylindricalJet (fun w ↦ upperCornerPower a w • v w) z = _
  unfold cylindricalJet
  rw [fderiv_upperCornerPower_smul_apply hIm hz hv,
    fderiv_upperCornerPower_smul_apply hIm hz hv]
  change m • (h • v z, h • fderiv ℝ v z (Real.pi • z) +
    (((a : ℂ) * h * z⁻¹) * (Real.pi • z)) • v z,
    h • fderiv ℝ v z (Real.pi • (Complex.I * z)) +
    (((a : ℂ) * h * z⁻¹) * (Real.pi • (Complex.I * z))) • v z) = _
  rw [h₁, h₂]
  simp only [Prod.smul_mk, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_add, smul_smul]
  change (((m : ℂ) * h) • v z,
    ((m : ℂ) * h) • fderiv ℝ v z (Real.pi • z) +
      ((m : ℂ) * (((Real.pi * a : ℝ) : ℂ) * h)) • v z,
    ((m : ℂ) * h) • fderiv ℝ v z (Real.pi • (Complex.I * z)) +
      ((m : ℂ) * (((Real.pi * a : ℝ) * Complex.I) * h)) • v z) = _
  rw [hG, hG₁, hG₂]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), a]

private theorem radialCR_eq_conjWirtinger (v : ℂ → V) (z b : ℂ) :
    fderiv ℝ v z b + Complex.I • fderiv ℝ v z (Complex.I * b) =
      (2 : ℂ) • conjWirtingerDeriv v z b := by
  rw [conjWirtingerDeriv_apply, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, smul_eq_mul]

/-- The bounded target factor contains the area and the complex orientation of the
logarithmic coordinate. Its norm is the constant `π` off the puncture. -/
def fourCornerCRFactor (δ : ℝ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) * conj z * fourCornerMultiplier δ z

theorem norm_fourCornerCRFactor (δ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖fourCornerCRFactor δ z‖ = Real.pi := by
  rw [fourCornerCRFactor, norm_mul, norm_mul, norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, norm_fourCornerMultiplier δ hz, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), mul_one]

/-- The holomorphic multiplier has zero conjugate derivative, so there is exact
intertwining of the weighted cylindrical operator with the unweighted disc operator. -/
theorem weightedCylindricalCR_fourCornerPower (δ : ℝ) {v : ℂ → V} {z : ℂ}
    (hIm : 0 ≤ z.im) (hz : z ≠ 0) (hv : DifferentiableAt ℝ v z) :
    let a := fourCornerExponent δ
    let u (w : ℂ) := upperCornerPower a w • v w
    radialWeight (capWeightExponent δ 4) z •
      (fderiv ℝ u z (Real.pi • z) + Complex.I • fderiv ℝ u z (Real.pi • (Complex.I * z))) =
      fourCornerCRFactor δ z • (fderiv ℝ v z 1 + Complex.I • fderiv ℝ v z Complex.I) := by
  let a := fourCornerExponent δ
  let u (w : ℂ) := upperCornerPower a w • v w
  have h := (hasDerivAt_upperCornerPower a hIm hz).differentiableAt
  have hRot : Real.pi • (Complex.I * z) = Complex.I * (Real.pi • z) := by
    simp only [Complex.real_smul]
    ring
  change radialWeight (capWeightExponent δ 4) z •
    (fderiv ℝ u z (Real.pi • z) + Complex.I • fderiv ℝ u z (Real.pi • (Complex.I * z))) = _
  rw [hRot, radialCR_eq_conjWirtinger, fderiv_apply_one_add_I_smul_fderiv_apply_I,
    conjWirtingerDeriv_smul_apply (h.restrictScalars ℝ) hv, h.conjWirtingerDeriv_eq_zero]
  have hConj : conj (Real.pi • z) = (Real.pi : ℂ) * conj z := by
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
  simp only [zero_apply, zero_smul, add_zero]
  rw [conjWirtingerDeriv_apply_eq_conj_smul_apply_one (f := v) z (Real.pi • z), hConj]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
    fourCornerCRFactor, fourCornerMultiplier]
  congr 1
  dsimp only [a]
  change (radialWeight (capWeightExponent δ 4) z : ℂ) *
      ((2 : ℂ) * (upperCornerPower (fourCornerExponent δ) z * ((Real.pi : ℂ) * conj z))) =
    (Real.pi : ℂ) * conj z * ((radialWeight (capWeightExponent δ 4) z : ℂ) *
      upperCornerPower (fourCornerExponent δ) z) * (2 : ℂ)
  ring

end JainFirst.CornerCap
