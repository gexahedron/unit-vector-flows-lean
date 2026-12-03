module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscFiniteCoordinate
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFiniteCoordinate

/-! Explicit boundary-compatible normal coordinates of all nearby
normalized rotated hemispheres.  This return formula is smooth on the
entire source and removes the need to identify an arbitrary weak zero
with a global holomorphic representative by a bootstrap. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer
open scoped ComplexConjugate ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 140000

private def roundTorusMovingHemisphereDiscReturnReal (z : ℂ) : ℝ :=
  Complex.normSq z / (1 + Complex.normSq z) - 1 / 2

private def roundTorusMovingHemisphereDiscReturnDen (r : ℝ) (z : ℂ) : ℂ :=
  1 + I * ((r * roundTorusMovingHemisphereDiscReturnReal z : ℝ) : ℂ)

private theorem roundTorusMovingHemisphereDiscReturnDen_re (r : ℝ) (z : ℂ) :
    (roundTorusMovingHemisphereDiscReturnDen r z).re = 1 := by
  simp [roundTorusMovingHemisphereDiscReturnDen, Complex.mul_re]

private theorem roundTorusMovingHemisphereDiscReturnDen_ne (r : ℝ) (z : ℂ) :
    roundTorusMovingHemisphereDiscReturnDen r z ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [roundTorusMovingHemisphereDiscReturnDen_re, Complex.zero_re, one_ne_zero] at he

/-- Literal varying-boundary return through the first mark, in the same
nonconstant fibre coordinates as the native chart. -/
def roundTorusMovingHemisphereDiscReturnCoordinate (r : ℝ) (z : ℂ) : ℂ :=
  (r : ℂ) * z / roundTorusMovingHemisphereDiscReturnDen r z

theorem contDiff_roundTorusMovingHemisphereDiscReturnCoordinate :
    ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ roundTorusMovingHemisphereDiscReturnCoordinate w.1 w.2) := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    have hr := Complex.reCLM.contDiff (n := ∞)
    have hi := Complex.imCLM.contDiff (n := ∞)
    exact (hr.mul hr).add (hi.mul hi)
  have hc : ContDiff ℝ ∞ roundTorusMovingHemisphereDiscReturnReal := by
    unfold roundTorusMovingHemisphereDiscReturnReal
    have hD : ContDiff ℝ ∞ (fun z : ℂ ↦ 1 + Complex.normSq z) := contDiff_const.add hn
    exact (hn.div hD (fun z ↦ (add_pos_of_pos_of_nonneg zero_lt_one
      (Complex.normSq_nonneg z)).ne')).sub contDiff_const
  have hD : ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ roundTorusMovingHemisphereDiscReturnDen w.1 w.2) := by
    unfold roundTorusMovingHemisphereDiscReturnDen
    exact contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul (hc.comp contDiff_snd))))
  have hN : ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ (w.1 : ℂ) * w.2) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd
  unfold roundTorusMovingHemisphereDiscReturnCoordinate
  simp only [div_eq_mul_inv]
  exact hN.mul (hD.fun_inv (fun w ↦ roundTorusMovingHemisphereDiscReturnDen_ne w.1 w.2))

@[simp] theorem roundTorusMovingHemisphereDiscReturnCoordinate_zero_parameter (z : ℂ) :
    roundTorusMovingHemisphereDiscReturnCoordinate 0 z = 0 := by
  simp [roundTorusMovingHemisphereDiscReturnCoordinate]

@[simp] theorem roundTorusMovingHemisphereDiscReturnCoordinate_zero_source (r : ℝ) :
    roundTorusMovingHemisphereDiscReturnCoordinate r 0 = 0 := by
  simp [roundTorusMovingHemisphereDiscReturnCoordinate]

theorem roundTorusMovingHemisphereDiscReturnCoordinate_boundary (r : ℝ) (z : Circle) :
    roundTorusMovingHemisphereDiscReturnCoordinate r z = (z : ℂ) * r := by
  have h : Complex.normSq (z : ℂ) = 1 := by simp [Complex.normSq_eq_norm_sq]
  have hr : roundTorusMovingHemisphereDiscReturnReal z = 0 := by
    unfold roundTorusMovingHemisphereDiscReturnReal
    rw [h]
    norm_num
  rw [roundTorusMovingHemisphereDiscReturnCoordinate, roundTorusMovingHemisphereDiscReturnDen, hr]
  simp [mul_comm]

theorem norm_roundTorusMovingHemisphereDiscReturnCoordinate_le (r : ℝ) (z : ℂ) :
    ‖roundTorusMovingHemisphereDiscReturnCoordinate r z‖ ≤ |r| * ‖z‖ := by
  have h := Complex.re_le_norm (roundTorusMovingHemisphereDiscReturnDen r z)
  rw [roundTorusMovingHemisphereDiscReturnDen_re] at h
  rw [roundTorusMovingHemisphereDiscReturnCoordinate, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_self (mul_nonneg (abs_nonneg _) (norm_nonneg _)) h

/-- In the actual moving finite coordinate the explicit return is exactly
the standard disk of the newly marked phase, not just its first derivative. -/
theorem roundTorusMovingHemisphereDiscCoordinate_return (a : Circle) (r : ℝ) (z : ℂ) :
    roundTorusMovingHemisphereDiscCoordinate a z (roundTorusMovingHemisphereDiscReturnCoordinate r z) =
      ((a : ℂ) * (I - ((r / 2 : ℝ) : ℂ)) / (((r / 2 : ℝ) : ℂ) + I)) * z := by
  let c : ℂ := Complex.normSq z
  let b : ℂ := r
  let s := roundTorusMovingHemisphereDiscReturnDen r z
  have hs : s ≠ 0 := roundTorusMovingHemisphereDiscReturnDen_ne r z
  have hc : 1 + c ≠ 0 := by
    change (1 : ℂ) + (Complex.normSq z : ℂ) ≠ 0
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)).ne'
  have hb : (1 - I * b / 2).re = 1 := by
    have h : I * b / 2 = I * (((r / 2 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_div]; simp [b]; ring
    rw [h]
    simp [Complex.mul_re]
  have hbase : 1 - I * b / 2 ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hb
    norm_num at hb
  have hk : b / 2 + I ≠ 0 := by
    have h : b / 2 + I = I * (1 - I * b / 2) := by
      calc
        b / 2 + I = I - (I * I) * b / 2 := by rw [Complex.I_mul_I]; ring
        _ = _ := by ring
    rw [h]
    exact mul_ne_zero I_ne_zero hbase
  have hsz : s = 1 + I * b * (c / (1 + c) - 1 / 2) := by
    simp only [s, b, c, roundTorusMovingHemisphereDiscReturnDen, roundTorusMovingHemisphereDiscReturnReal,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hnorm : conj z * z = c := by rw [mul_comm, Complex.mul_conj]
  have hm : 1 - roundTorusMovingHemisphereDiscCoeff z *
      roundTorusMovingHemisphereDiscReturnCoordinate r z = (1 - I * b / 2) / s := by
    change 1 - (I * conj z / (1 + c)) * (b * z / s) = _
    have haux : (I * conj z / (1 + c)) * (b * z / s) = (I * b * c / (1 + c)) / s := by
      rw [← hnorm]; ring
    rw [haux]
    field_simp [hs, hc]
    rw [hsz]
    field_simp [hc]
    ring
  unfold roundTorusMovingHemisphereDiscCoordinate
  rw [hm, Complex.ofReal_div]
  change (a : ℂ) * (z + I * (b * z / s) / ((1 - I * b / 2) / s)) =
    (a : ℂ) * (I - b / 2) / (b / 2 + I) * z
  have H : I * (b * z / s) / ((1 - I * b / 2) / s) = I * b * z / (1 - I * b / 2) := by
    field_simp [hs, hbase]
  have H₁ : z + I * b * z / (1 - I * b / 2) = (1 + I * b / 2) * z / (1 - I * b / 2) := by
    apply (eq_div_iff hbase).2
    rw [add_mul, div_mul_cancel₀ _ hbase]
    ring
  have H₂ : b / 2 + I = I * (1 - I * b / 2) := by
    calc
      b / 2 + I = I - (I * I) * b / 2 := by rw [Complex.I_mul_I]; ring
      _ = _ := by ring
  have H₃ : I - b / 2 = I * (1 + I * b / 2) := by
    calc
      I - b / 2 = I + (I * I) * b / 2 := by rw [Complex.I_mul_I]; ring
      _ = _ := by ring
  rw [H, H₁, H₂, H₃]
  calc
    (a : ℂ) * ((1 + I * b / 2) * z / (1 - I * b / 2)) =
        ((a : ℂ) * (1 + I * b / 2) / (1 - I * b / 2)) * z := by ring
    _ = (I * ((a : ℂ) * (1 + I * b / 2))) / (I * (1 - I * b / 2)) * z := by
      rw [mul_div_mul_left _ _ I_ne_zero]
    _ = _ := by ring_nf

end JainFirst.NativeInterface.V2
