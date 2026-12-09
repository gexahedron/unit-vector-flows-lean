module

public import JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.TriangleGauge
import JainFirst.Floer.UnaryStripTransport
import all JainFirst.StableExtraction3Automorphisms
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
After clearing the inverse Cayley denominator, the triangle normalizer is
one fractional linear formula in the marked angles and source point. Its
denominator stays nonzero at the cut point as well.
-/

open Complex Metric Set TauCeti
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

private def inverseCayley (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

private def affineNumerator (a b : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * I * (1 + z) + ((b : ℂ) - I) * (1 - z)

private def affineDenominator (a b : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * I * (1 + z) + ((b : ℂ) + I) * (1 - z)

private theorem affineDenominator_mul (a b : ℝ) {z : ℂ} (hz : z ≠ 1) :
    ((a : ℂ) * inverseCayley z + b + I) * (1 - z) =
      affineDenominator a b z := by
  have hmul : inverseCayley z * (1 - z) = I * (1 + z) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hz.symm)
  unfold affineDenominator
  linear_combination (a : ℂ) * hmul

private theorem affineNumerator_mul (a b : ℝ) {z : ℂ} (hz : z ≠ 1) :
    ((a : ℂ) * inverseCayley z + b - I) * (1 - z) =
      affineNumerator a b z := by
  have hmul : inverseCayley z * (1 - z) = I * (1 + z) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hz.symm)
  unfold affineNumerator
  linear_combination (a : ℂ) * hmul

private theorem affineDenominator_ne_zero (a b : ℝ) (ha : 0 < a) {z : ℂ}
    (hz : z ∈ closedDisc) : affineDenominator a b z ≠ 0 := by
  by_cases h : z = 1
  · subst z
    have h2 : (1 : ℂ) + 1 ≠ 0 := by norm_num
    simpa only [affineDenominator, sub_self, mul_zero, add_zero] using
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') I_ne_zero) h2
  · have hIm : 0 ≤ (inverseCayley z).im :=
      bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo ⟨hz, h⟩
    have hAffineIm : 0 ≤ ((a : ℂ) * inverseCayley z + b).im := by
      simpa only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero] using
        mul_nonneg ha.le hIm
    rw [← affineDenominator_mul a b h]
    exact mul_ne_zero (add_I_ne_zero_of_im_nonneg hAffineIm)
      (sub_ne_zero.mpr fun heq ↦ h heq.symm)

private theorem scaleTranslate_formula (a b : ℝ) (ha : 0 < a) {z : ℂ}
    (hz : z ∈ closedDisc) :
    (translateDisc b).toFun ((scaleDisc a ha).toFun z) =
      affineNumerator a b z / affineDenominator a b z := by
  by_cases h : z = 1
  · subst z
    rw [scaleDisc_one, translateDisc_one]
    have hden := affineDenominator_ne_zero a b ha (show (1 : ℂ) ∈ closedDisc by simp)
    unfold affineNumerator affineDenominator at *
    simp only [sub_self, mul_zero, add_zero] at hden ⊢
    rw [div_self hden]
  · have hIm : 0 ≤ (inverseCayley z).im :=
      bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo ⟨hz, h⟩
    have hScaleIm : 0 ≤ ((a : ℂ) * inverseCayley z).im := by
      simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using
        mul_nonneg ha.le hIm
    rw [scaleDisc_eq_cayley a ha h]
    change (translateDisc b).toFun
      ((((a : ℂ) * inverseCayley z) - I) / (((a : ℂ) * inverseCayley z) + I)) = _
    rw [translateDisc_cayley b hScaleIm, ← affineNumerator_mul a b h,
      ← affineDenominator_mul a b h,
      mul_div_mul_right _ _ (sub_ne_zero.mpr fun heq ↦ h heq.symm)]

private def coordinate (s : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  boundaryCayleyCoordinate (s i - s 0)

private def dilation (s t : Fin 3 → ℝ) : ℝ :=
  (coordinate t 2 - coordinate t 1) / (coordinate s 2 - coordinate s 1)

private def translation (s t : Fin 3 → ℝ) : ℝ :=
  coordinate t 1 - dilation s t * coordinate s 1

private abbrev Parameters := (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℂ

private def rotated (q : Parameters) : ℂ :=
  (phase (q.1 0))⁻¹ * q.2.2

/-- An ambient formula for the normalizer of two triangles. Its arguments are
the source angles, target angles and source point. -/
def triangleGaugeFormula (q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℂ) : ℂ :=
  phase (q.2.1 0) *
    (affineNumerator (dilation q.1 q.2.1) (translation q.1 q.2.1) (rotated q) /
      affineDenominator (dilation q.1 q.2.1) (translation q.1 q.2.1) (rotated q))

private theorem rotated_mem_closedDisc (d e : PolygonDomain 2) {z : ℂ}
    (hz : z ∈ closedDisc) : rotated (d.angle, e.angle, z) ∈ closedDisc := by
  change ((d.puncture 0)⁻¹ * z) ∈ closedDisc
  apply mem_closedBall_zero_iff.2
  rw [norm_mul, norm_inv, norm_puncture d 0, inv_one, one_mul]
  exact mem_closedBall_zero_iff.1 hz

/-- The smooth formula is the actual three-marked disk automorphism, including
at its output puncture. -/
theorem triangleGaugeFormula_eq (d e : PolygonDomain 2) {z : ℂ} (hz : z ∈ closedDisc) :
    triangleGaugeFormula (d.angle, e.angle, z) = (triangleGauge d e).toFun z := by
  simp only [triangleGauge, DiscAutomorphism.trans, DiscAutomorphism.symm,
    StableExtraction.rotationDisc, Function.comp_apply, triangleGaugeFormula]
  change _ = phase (e.angle 0) * (translateDisc (triangleGaugeShift d e)).toFun
    ((scaleDisc (triangleGaugeScale d e) (triangleGaugeScale_pos d e)).toFun
      (rotated (d.angle, e.angle, z)))
  rw [scaleTranslate_formula (triangleGaugeScale d e) (triangleGaugeShift d e)
    (triangleGaugeScale_pos d e) (rotated_mem_closedDisc d e hz)]
  rfl

private theorem contDiffAt_boundaryCoordinate {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    ContDiffAt ℝ ∞ boundaryCayleyCoordinate θ := by
  have hnum : ContDiffAt ℝ ∞ (fun t : ℝ ↦ -Real.cos (t / 2)) θ := by fun_prop
  have hden : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.sin (t / 2)) θ := by fun_prop
  exact hnum.div hden (sin_half_pos hθ).ne'

/-- The actual formula is jointly smooth in both angle triples and the source
point at all valid parameters, including the entire source boundary. -/
theorem contDiffAt_triangleGaugeFormula (d e : PolygonDomain 2) {z : ℂ}
    (hz : z ∈ closedDisc) : ContDiffAt ℝ ∞ triangleGaugeFormula (d.angle, e.angle, z) := by
  let q₀ : Parameters := (d.angle, e.angle, z)
  have hs (i : Fin 3) (hi : i ≠ 0) : ContDiffAt ℝ ∞
      (fun q : Parameters ↦ coordinate q.1 i) q₀ :=
    (contDiffAt_boundaryCoordinate (angle_from_output_mem d i hi)).comp q₀ (by fun_prop)
  have ht (i : Fin 3) (hi : i ≠ 0) : ContDiffAt ℝ ∞
      (fun q : Parameters ↦ coordinate q.2.1 i) q₀ :=
    (contDiffAt_boundaryCoordinate (angle_from_output_mem e i hi)).comp q₀ (by fun_prop)
  have ha : ContDiffAt ℝ ∞ (fun q : Parameters ↦ dilation q.1 q.2.1) q₀ :=
    ((ht 2 (by decide)).sub (ht 1 (by decide))).div
      ((hs 2 (by decide)).sub (hs 1 (by decide)))
      (sub_ne_zero.mpr (triangleCayleyCoordinate_lt d).ne')
  have hb : ContDiffAt ℝ ∞ (fun q : Parameters ↦ translation q.1 q.2.1) q₀ :=
    (ht 1 (by decide)).sub (ha.mul (hs 1 (by decide)))
  have hph : ContDiff ℝ ∞ phase :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hsource : ContDiffAt ℝ ∞ (fun q : Parameters ↦ phase (q.1 0)) q₀ :=
    hph.contDiffAt.comp q₀ (by fun_prop)
  have htarget : ContDiffAt ℝ ∞ (fun q : Parameters ↦ phase (q.2.1 0)) q₀ :=
    hph.contDiffAt.comp q₀ (by fun_prop)
  have hzDiff : ContDiffAt ℝ ∞ (fun q : Parameters ↦ q.2.2) q₀ := by fun_prop
  have hw : ContDiffAt ℝ ∞ rotated q₀ :=
    (hsource.inv (Complex.exp_ne_zero _)).mul hzDiff
  have haC := Complex.ofRealCLM.contDiff.contDiffAt.comp q₀ ha
  have hbC := Complex.ofRealCLM.contDiff.contDiffAt.comp q₀ hb
  have hA := (haC.mul (contDiffAt_const (c := I))).mul
    ((contDiffAt_const (c := (1 : ℂ))).add hw)
  have hB := (contDiffAt_const (c := (1 : ℂ))).sub hw
  have hnum := hA.add ((hbC.sub (contDiffAt_const (c := I))).mul hB)
  have hden := hA.add ((hbC.add (contDiffAt_const (c := I))).mul hB)
  have hne := affineDenominator_ne_zero (dilation d.angle e.angle) (translation d.angle e.angle)
    (triangleGaugeScale_pos d e) (rotated_mem_closedDisc d e hz)
  change ContDiffAt ℝ ∞ (fun q : Parameters ↦ phase (q.2.1 0) *
    (affineNumerator (dilation q.1 q.2.1) (translation q.1 q.2.1) (rotated q) /
      affineDenominator (dilation q.1 q.2.1) (translation q.1 q.2.1) (rotated q))) q₀
  simpa only [affineNumerator, affineDenominator, div_eq_mul_inv,
    Function.comp_apply, Complex.ofRealCLM_apply, Pi.mul_apply, Pi.inv_apply] using!
    htarget.mul (hnum.mul (hden.inv hne))


end JainFirst.NativeInterface.V2
