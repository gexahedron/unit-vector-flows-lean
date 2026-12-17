module

public import JainFirst.Pairwise.NativeCollarOverlap
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Complex.Circle

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

/-- The complete rounded handle, before choosing its outgoing semicircle.
The angular parameter is the actual unit circle. -/
def roundedHandle (R : ℝ) (p : ℝ × Circle) : ℂ × ℂ :=
  (((scaled R p.1 : ℂ) - Complex.I * (p.1 : ℂ)) * ((p.2 : ℂ).re : ℂ),
   ((scaled R p.1 : ℂ) - Complex.I * (p.1 : ℂ)) * ((p.2 : ℂ).im : ℂ))

/-- The actual rotation used to place the handle at a transverse crossing. -/
def rotatedRoundedHandle (R : ℝ) (ν : ℂ) (p : ℝ × Circle) : ℂ × ℂ :=
  (ν * (roundedHandle R p).1, ν * (roundedHandle R p).2)

theorem continuous_roundedHandle (R : ℝ) : Continuous (roundedHandle R) := by
  have hF := (contDiff_scaled R).continuous
  unfold roundedHandle
  fun_prop

theorem continuous_rotatedRoundedHandle (R : ℝ) (ν : ℂ) :
    Continuous (rotatedRoundedHandle R ν) := by
  have hh := continuous_roundedHandle R
  exact (continuous_const.mul hh.fst).prodMk (continuous_const.mul hh.snd)

private theorem circle_coordinates (c : Circle) :
    (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
  simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe c

theorem roundedHandle_re (R : ℝ) (p : ℝ × Circle) :
    ((roundedHandle R p).1.re, (roundedHandle R p).2.re) =
      (scaled R p.1 * (p.2 : ℂ).re, scaled R p.1 * (p.2 : ℂ).im) := by
  simp [roundedHandle]

theorem roundedHandle_im (R : ℝ) (p : ℝ × Circle) :
    ((roundedHandle R p).1.im, (roundedHandle R p).2.im) =
      (-p.1 * (p.2 : ℂ).re, -p.1 * (p.2 : ℂ).im) := by
  simp [roundedHandle]

/-- The radius of the real coordinate vector. On the handle it is exactly `F`. -/
def handleRealRadius (z : ℂ × ℂ) : ℝ := Real.sqrt (z.1.re ^ 2 + z.2.re ^ 2)

theorem handleRealRadius_roundedHandle {R : ℝ} (hR : 0 < R) (p : ℝ × Circle) :
    handleRealRadius (roundedHandle R p) = scaled R p.1 := by
  have hc := circle_coordinates p.2
  have he : (roundedHandle R p).1.re ^ 2 + (roundedHandle R p).2.re ^ 2 =
      (scaled R p.1) ^ 2 := by
    simp only [roundedHandle, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      sub_zero]
    linear_combination (scaled R p.1) ^ 2 * hc
  rw [handleRealRadius, he, Real.sqrt_sq (scaled_pos hR p.1).le]

/-- A continuous longitudinal coordinate on the entire ambient space. The
positive truncation affects no point of the rounded handle. -/
def handleTime (R : ℝ) (z : ℂ × ℂ) : ℝ :=
  -(z.1.re * z.1.im + z.2.re * z.2.im) / max (R / 2) (handleRealRadius z)

theorem continuous_handleTime {R : ℝ} (hR : 0 < R) : Continuous (handleTime R) := by
  apply Continuous.div
  · fun_prop
  · unfold handleRealRadius
    fun_prop
  · intro z
    exact ne_of_gt (lt_of_lt_of_le (by positivity : 0 < R / 2) (le_max_left _ _))

/-- The global inverse coordinate is an equality of actual maps. -/
theorem handleTime_roundedHandle {R : ℝ} (hR : 0 < R) (p : ℝ × Circle) :
    handleTime R (roundedHandle R p) = p.1 := by
  have hc := circle_coordinates p.2
  have hn : scaled R p.1 ≠ 0 := (scaled_pos hR p.1).ne'
  rw [handleTime, handleRealRadius_roundedHandle hR,
    max_eq_right (scaled_lower hR p.1)]
  apply (div_eq_iff hn).mpr
  simp only [roundedHandle, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, zero_sub,
    one_mul, zero_add]
  linear_combination (p.1 * scaled R p.1) * hc

theorem roundedHandle_injective {R : ℝ} (hR : 0 < R) :
    Function.Injective (roundedHandle R) := by
  rintro ⟨t,c⟩ ⟨s,d⟩ he
  have ht := congrArg (handleTime R) he
  rw [handleTime_roundedHandle hR, handleTime_roundedHandle hR] at ht
  dsimp only at ht
  subst s
  congr 1
  apply Subtype.ext
  apply Complex.ext
  · have hh := congrArg (fun z : ℂ × ℂ => z.1.re) he
    simp only [roundedHandle, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      sub_zero] at hh
    exact mul_left_cancel₀ (scaled_pos hR t).ne' hh
  · have hh := congrArg (fun z : ℂ × ℂ => z.2.re) he
    simp only [roundedHandle, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      sub_zero] at hh
    exact mul_left_cancel₀ (scaled_pos hR t).ne' hh

/-- Properness follows from the actual recovered time coordinate and compactness
of the circle; no compactness or properness premise is imposed on the image. -/
theorem roundedHandle_isProperMap {R : ℝ} (hR : 0 < R) :
    IsProperMap (roundedHandle R) := by
  apply isProperMap_of_comp_of_t2 (continuous_roundedHandle R) (continuous_handleTime hR)
  have he : handleTime R ∘ roundedHandle R = Prod.fst :=
    funext (handleTime_roundedHandle hR)
  rw [he]
  exact isProperMap_fst_of_compactSpace

theorem roundedHandle_isClosedEmbedding {R : ℝ} (hR : 0 < R) :
    IsClosedEmbedding (roundedHandle R) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_roundedHandle R) (roundedHandle_injective hR)
    (roundedHandle_isProperMap hR).isClosedMap

theorem rotatedRoundedHandle_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : IsClosedEmbedding (rotatedRoundedHandle R ν) :=
  ((Homeomorph.mulLeft₀ ν hν).prodCongr (Homeomorph.mulLeft₀ ν hν)).isClosedEmbedding.comp
    (roundedHandle_isClosedEmbedding hR)

theorem rotatedRoundedHandle_isProperMap {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : IsProperMap (rotatedRoundedHandle R ν) :=
  (rotatedRoundedHandle_isClosedEmbedding hR hν).isProperMap

end JainFirst.Pairwise.GraphTrace
