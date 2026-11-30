module

public import JainFirst.EquatorDisc
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
import TauCeti.Geometry.Manifold.Instances.OnePoint.AreaDisc
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Area normalization for the equator hemispheres

The Fubini–Study density has whole-sphere integral one. Its radial integral
over the unit disc is one half. The chart-invariance identity applies in both
hemisphere charts, so the pullback area of each standard hemisphere at the
round normalization is (2\pi).
-/

public noncomputable section

open Complex MeasureTheory Metric Set TauCeti
open scoped ComplexConjugate Manifold TauCeti.ComplexManifold

namespace JainFirst

private def radialDensity (r : ℝ) : ℝ := (Real.pi * (1 + r ^ 2) ^ 2)⁻¹

private theorem integral_radialDensity :
    ∫ r in Ioo (0 : ℝ) 1, r * radialDensity r = (4 * Real.pi)⁻¹ := by
  have hderiv (r : ℝ) : HasDerivAt (fun r : ℝ ↦ -(2 * Real.pi * (1 + r ^ 2))⁻¹)
      (r * radialDensity r) r := by
    have h := (((hasDerivAt_pow 2 r).const_add 1).const_mul (2 * Real.pi)).inv (by positivity)
    convert h.neg using 1
    unfold radialDensity
    field_simp
    ring
  have hc : Continuous (fun r : ℝ ↦ r * radialDensity r) := by
    unfold radialDensity
    fun_prop (disch := intro r; positivity)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hderiv r) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  rw [restrict_Ioo_eq_restrict_Ioc, h]
  field_simp
  ring

/-- The Fubini–Study two-form scaled to total sphere area (4\pi) has integral
(2\pi) on the unit disc in a hemisphere chart. -/
theorem integral_scaled_fubiniStudyDensity_unitDisc :
    ∫ z in ball (0 : ℂ) 1, (4 * Real.pi) * OnePoint.fubiniStudyDensity z = 2 * Real.pi := by
  let f : ℝ → ℝ := (Iio 1).indicator radialDensity
  have he : (fun z : ℂ ↦ f ‖z‖) = (ball (0 : ℂ) 1).indicator OnePoint.fubiniStudyDensity := by
    funext z
    simp [f, OnePoint.fubiniStudyDensity_def, radialDensity, indicator]
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) f
  rw [he, integral_indicator measurableSet_ball] at h
  simp only [Complex.finrank_real_complex, Measure.real, Complex.volume_ball, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi, Nat.add_one_sub_one, pow_one,
    smul_eq_mul] at h
  have hI : (fun r : ℝ ↦ r * f r) = (Iio 1).indicator (fun r ↦ r * radialDensity r) := by
    funext r
    by_cases hr : r ∈ Iio (1 : ℝ) <;> simp [f, hr]
  rw [hI, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, integral_radialDensity] at h
  rw [integral_const_mul, h]
  field_simp
  ring

/-- In the chart centered at either pole, the area density in the ordered parameter
coordinates (1,i) is the same normalized Fubini–Study density. -/
theorem eval₂_fubiniStudyForm_hemisphereChart (b : Bool) (z : ℂ) :
    let p := (hemisphereChart b).symm z
    let A := tangentCoordChange 𝓘(ℝ, ℂ) (hemispherePole b) p p
    OnePoint.fubiniStudyForm.eval₂ p (A 1) (A Complex.I) = OnePoint.fubiniStudyDensity z := by
  intro p A
  have hp : p ∈ (chartAt ℂ (hemispherePole b)).source := by
    rw [chartAt_hemispherePole, hemisphereChart_source]
    exact hemisphereChart_symm_ne_opposite b z
  rw [OnePoint.eval₂_fubiniStudyForm_tangentCoordChange hp, chartAt_hemispherePole]
  change OnePoint.fubiniStudyDensity (hemisphereChart b ((hemisphereChart b).symm z)) *
    (conj (1 : ℂ) * Complex.I).im = _
  simp

/-- Both standard hemisphere charts have pullback area (2\pi) when the
sphere is normalized to area (4\pi). -/
theorem integral_hemisphereChart_area (b : Bool) :
    (∫ z in ball (0 : ℂ) 1, let p := (hemisphereChart b).symm z
      let A := tangentCoordChange 𝓘(ℝ, ℂ) (hemispherePole b) p p
      (4 * Real.pi) * OnePoint.fubiniStudyForm.eval₂ p (A 1) (A Complex.I)) = 2 * Real.pi := by
  simp only [eval₂_fubiniStudyForm_hemisphereChart]
  exact integral_scaled_fubiniStudyDensity_unitDisc

end JainFirst
