module

public import JainFirst.NativeInterface.V2.AffinePolygonSobolev
import all JainFirst.NativeInterface.V2.AffinePolygonSobolev
import all JainFirst.NativeInterface.V2.AffineEndDifferential
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.Floer.Polygon

/-! The physical simple factors of the selected cylindrical frame and growing weight. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer Floer.CayleyEnds DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

private abbrev a₀ (d : Domain n) : ℂ := d.puncture 0

private theorem a₀_ne_zero (d : Domain n) : a₀ d ≠ 0 := by
  exact Complex.exp_ne_zero _

private def outputDenominator (d : Domain n) (z : ℂ) : ℂ := 1 - (a₀ d)⁻¹ * z

private def centredNumerator (i : Fin (n + 1)) (z : ℂ) : ℂ :=
  (I - (R.center i : ℂ)) + (I + (R.center i : ℂ)) * ((a₀ d)⁻¹ * z)

private theorem outputDenominator_eq (z : ℂ) :
    outputDenominator d z = -(a₀ d)⁻¹ * (z - a₀ d) := by
  unfold outputDenominator
  rw [neg_mul, mul_sub, inv_mul_cancel₀ (a₀_ne_zero d)]
  ring

private theorem outputDenominator_ne {z : ℂ} (hz : z ≠ a₀ d) : outputDenominator d z ≠ 0 := by
  rw [outputDenominator_eq]
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (a₀_ne_zero d))) (sub_ne_zero.mpr hz)

private theorem outputDenominator_ne_surface {z : ℂ} (hz : z ∈ d.surface) :
    outputDenominator d z ≠ 0 :=
  outputDenominator_ne (fun h ↦ hz.2 ⟨0, h.symm⟩)

private theorem upper_sub_centeredNumerator (i : Fin (n + 1)) {z : ℂ} (hz : z ≠ a₀ d) :
    outputHalfPlaneCoordinate d z - (R.center i : ℂ) =
      R.centredNumerator i z / outputDenominator d z := by
  rw [outputHalfPlaneCoordinate, outputFrame_toFun_eq]
  change I * (1 + (a₀ d)⁻¹ * z) / outputDenominator d z - (R.center i : ℂ) = _
  field_simp [outputDenominator_ne hz]
  unfold centredNumerator outputDenominator
  ring

private theorem upper_add_I {z : ℂ} (hz : z ≠ a₀ d) :
    outputHalfPlaneCoordinate d z + I = (2 * I) / outputDenominator d z := by
  rw [outputHalfPlaneCoordinate, outputFrame_toFun_eq]
  change I * (1 + (a₀ d)⁻¹ * z) / outputDenominator d z + I = _
  field_simp [outputDenominator_ne hz]
  unfold outputDenominator
  ring

private theorem centredNumerator_at_output :
    R.centredNumerator 0 (a₀ d) = 2 * I := by
  rw [centredNumerator, inv_mul_cancel₀ (a₀_ne_zero d)]
  ring

private theorem centredNumerator_input (j : Fin n) (z : ℂ) :
    R.centredNumerator j.succ z =
      (I + (R.center j.succ : ℂ)) * (a₀ d)⁻¹ * (z - d.puncture j.succ) := by
  have h0 : d.puncture j.succ ≠ a₀ d :=
    (Floer.V4.polygonDomain_puncture_injective d).ne (Fin.succ_ne_zero j)
  have h : outputHalfPlaneCoordinate d (d.puncture j.succ) = (R.center j.succ : ℂ) :=
    framed_finite_mark (d := d) j
  have hN : R.centredNumerator j.succ (d.puncture j.succ) = 0 := by
    have hC := R.upper_sub_centeredNumerator j.succ h0
    rw [h, sub_self] at hC
    exact (div_eq_zero_iff.mp hC.symm).resolve_right (outputDenominator_ne h0)
  unfold centredNumerator at hN ⊢
  linear_combination hN

/-- The puncture-filling variable on the actual affine charts. The output uses
the reciprocal of the common upper-half-plane coordinate. -/
def discCapVariable (i : Fin (n + 1)) (z : ℂ) : ℂ :=
  if i = 0 then -(R.radius i : ℂ) * outputDenominator d z / R.centredNumerator i z
  else R.centredNumerator i z / ((R.radius i : ℂ) * outputDenominator d z)

theorem discCapVariable_on_chart (i : Fin (n + 1)) {x : ℝ × ℝ}
    (hx : x ∈ endHalfStrip (decide (i = 0))) :
    R.discCapVariable i ((R.chart i).toFun x) =
      if i = 0 then -(stripExp x.1 x.2)⁻¹ else stripExp x.1 x.2 := by
  let z := (R.chart i).toFun x
  have hz : z ∈ d.surface := (R.chart i).mapsTo_surface hx
  have hW := R.strip_coordinate i hx.2
  rw [← R.chart_apply i hx.2] at hW
  change outputHalfPlaneCoordinate d z = _ at hW
  have hN := R.upper_sub_centeredNumerator i (fun e ↦ hz.2 ⟨0, e.symm⟩)
  rw [hW, add_sub_cancel_left] at hN
  have hd := outputDenominator_ne_surface hz
  have hr : (R.radius i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (R.radius_pos i).ne'
  have hEq : R.centredNumerator i z = (R.radius i : ℂ) * stripExp x.1 x.2 *
      outputDenominator d z := ((eq_div_iff hd).mp hN).symm
  change R.discCapVariable i z = _
  by_cases hi : i = 0
  · rw [discCapVariable, ite_eq_left hi, ite_eq_left hi, hEq]
    field_simp [hr, hd, stripExp_ne_zero x.1 x.2]
  · rw [discCapVariable, ite_eq_right hi, ite_eq_right hi, hEq]
    field_simp [hr, hd]

theorem norm_discCapVariable_on_chart (i : Fin (n + 1)) {x : ℝ × ℝ}
    (hx : x ∈ endHalfStrip (decide (i = 0))) :
    ‖R.discCapVariable i ((R.chart i).toFun x)‖ = Real.exp (-Real.pi * |x.1|) := by
  rw [R.discCapVariable_on_chart i hx]
  by_cases hi : i = 0
  · have hx₁ : x.1 ≤ 0 := by simpa [endHalfStrip, hi] using hx.1
    rw [ite_eq_left hi, norm_neg, norm_inv, norm_stripExp, ← Real.exp_neg, abs_of_nonpos hx₁]
    ring_nf
  · have hx₁ : 0 ≤ x.1 := by simpa [endHalfStrip, hi] using hx.1
    rw [ite_eq_right hi, norm_stripExp, abs_of_nonneg hx₁]

private theorem cylindricalEndVector_polynomial (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.surface) :
    R.cylindricalEndVector i z =
      (a₀ d * (Real.pi : ℂ) * I / 2) * outputDenominator d z * R.centredNumerator i z := by
  have hz₀ : z ≠ a₀ d := fun h ↦ hz.2 ⟨0, h.symm⟩
  have hd := outputDenominator_ne hz₀
  rw [cylindricalEndVector, cylindricalFactor, R.upper_sub_centeredNumerator i hz₀, upper_add_I hz₀]
  have h : (2 * I) / ((2 * I) / outputDenominator d z)^2 =
      (outputDenominator d z)^2 / (2 * I) := by
    field_simp [hd, I_ne_zero]
  rw [h]
  field_simp [hd, I_ne_zero]
  simp only [pow_two, I_mul_I, mul_neg, mul_one]
  ring

private theorem contDiff_outputDenominator : ContDiff ℝ ∞ (outputDenominator d) :=
  contDiff_const.sub (contDiff_const.mul contDiff_id)

private theorem contDiff_centredNumerator (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (R.centredNumerator i) :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_id))

/-- The filling variable has one simple zero at its actual marked point, including
the output whose original upper-half-plane coordinate has a pole. -/
theorem exists_discCapVariable_factor (i : Fin (n + 1)) :
    ∃ g : ℂ → ℂ, ContDiffAt ℝ ∞ g (d.puncture i) ∧ g (d.puncture i) ≠ 0 ∧
      ∀ z, R.discCapVariable i z = g z * (z - d.puncture i) := by
  cases i using Fin.cases with
  | zero =>
    let C : ℂ := (R.radius 0 : ℂ) * (a₀ d)⁻¹
    have hC : C ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (R.radius_pos 0).ne')
      (inv_ne_zero (a₀_ne_zero d))
    have hN : R.centredNumerator 0 (d.puncture 0) ≠ 0 := by
      rw [R.centredNumerator_at_output]
      exact mul_ne_zero two_ne_zero I_ne_zero
    refine ⟨fun z ↦ C / R.centredNumerator 0 z,
      UnaryStrip.contDiffAt_complex_div contDiffAt_const (R.contDiff_centredNumerator 0).contDiffAt hN,
      div_ne_zero hC hN, ?_⟩
    intro z
    rw [discCapVariable, ite_eq_left rfl, outputDenominator_eq]
    simp only [C, div_eq_mul_inv]
    ring
  | succ j =>
    let C : ℂ := (I + (R.center j.succ : ℂ)) * (a₀ d)⁻¹
    have hC : C ≠ 0 := mul_ne_zero (by
      intro h
      have he := congrArg Complex.im h
      simp at he) (inv_ne_zero (a₀_ne_zero d))
    have h0 : d.puncture j.succ ≠ a₀ d :=
      (Floer.V4.polygonDomain_puncture_injective d).ne (Fin.succ_ne_zero j)
    have hd : (R.radius j.succ : ℂ) * outputDenominator d (d.puncture j.succ) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr (R.radius_pos j.succ).ne') (outputDenominator_ne h0)
    refine ⟨fun z ↦ C / ((R.radius j.succ : ℂ) * outputDenominator d z),
      UnaryStrip.contDiffAt_complex_div contDiffAt_const
        (contDiffAt_const.mul contDiff_outputDenominator.contDiffAt) hd,
      div_ne_zero hC hd, ?_⟩
    intro z
    rw [discCapVariable, ite_eq_right (Fin.succ_ne_zero j), R.centredNumerator_input j]
    simp only [C, div_eq_mul_inv]
    ring

/-- The original affine frame has a simple zero at each filled point. Its
growing norm is the power of the same physical filling variable. -/
theorem exists_cylindrical_end_simple_factors (δ : ℝ) (i : Fin (n + 1)) :
    ∃ g b : ℂ → ℂ, ContDiffAt ℝ ∞ g (d.puncture i) ∧ ContDiffAt ℝ ∞ b (d.puncture i) ∧
      g (d.puncture i) ≠ 0 ∧ b (d.puncture i) ≠ 0 ∧
      ∀ᶠ z in 𝓝[d.surface] (d.puncture i),
        (R.polygonSobolevData δ).first z = b z * (z - d.puncture i) ∧
        (R.polygonSobolevData δ).weight z =
          Real.exp (-(δ / Real.pi) * Real.log ‖g z * (z - d.puncture i)‖) := by
  obtain ⟨g, hg, hg₀, hgEq⟩ := R.exists_discCapVariable_factor i
  have he (z : ℂ) (himg : z ∈ (R.chart i).toFun '' endHalfStrip (decide (i = 0))) :
      (R.polygonSobolevData δ).first z = R.cylindricalEndVector i z ∧
      (R.polygonSobolevData δ).weight z =
        Real.exp (-(δ / Real.pi) * Real.log ‖g z * (z - d.puncture i)‖) := by
    obtain ⟨x, hx, rfl⟩ := himg
    constructor
    · exact R.firstSourceVector_on_chart i hx
    · change R.cylindricalWeight δ ((R.chart i).toFun x) = _
      rw [R.cylindricalWeight_on_chart δ i hx, ← hgEq, R.norm_discCapVariable_on_chart i hx,
        Real.log_exp]
      congr 1
      field_simp [Real.pi_ne_zero]
  let C : ℂ := a₀ d * (Real.pi : ℂ) * I / 2
  have hC : C ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (a₀_ne_zero d) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) two_ne_zero
  have hTail : ∀ᶠ z in 𝓝[d.surface] (d.puncture i), z ∈ d.surface ∧
      z ∈ (R.chart i).toFun '' endHalfStrip (decide (i = 0)) := by
    have hSurface : ∀ᶠ z in 𝓝[d.surface] (d.puncture i), z ∈ d.surface := self_mem_nhdsWithin
    exact hSurface.and (R.chart i).neighborhood
  cases i using Fin.cases with
  | zero =>
    let b (z : ℂ) := C * (-(a₀ d)⁻¹) * R.centredNumerator 0 z
    have hb₀ : b (d.puncture 0) ≠ 0 := by
      dsimp only [b]
      rw [R.centredNumerator_at_output]
      exact mul_ne_zero (mul_ne_zero hC (neg_ne_zero.mpr (inv_ne_zero (a₀_ne_zero d))))
        (mul_ne_zero two_ne_zero I_ne_zero)
    refine ⟨g, b, hg, contDiffAt_const.mul (R.contDiff_centredNumerator 0).contDiffAt, hg₀, hb₀, ?_⟩
    filter_upwards [hTail] with z hz
    have hh := he z hz.2
    refine ⟨?_, hh.2⟩
    rw [hh.1, R.cylindricalEndVector_polynomial 0 hz.1, outputDenominator_eq]
    change C * (-(a₀ d)⁻¹ * (z - a₀ d)) * R.centredNumerator 0 z = _
    unfold b
    ring
  | succ j =>
    let K : ℂ := (I + (R.center j.succ : ℂ)) * (a₀ d)⁻¹
    let b (z : ℂ) := C * outputDenominator d z * K
    have hK : K ≠ 0 := mul_ne_zero (by
      intro h
      have he := congrArg Complex.im h
      simp at he) (inv_ne_zero (a₀_ne_zero d))
    have h0 : d.puncture j.succ ≠ a₀ d :=
      (Floer.V4.polygonDomain_puncture_injective d).ne (Fin.succ_ne_zero j)
    refine ⟨g, b, hg, (contDiffAt_const.mul contDiff_outputDenominator.contDiffAt).mul contDiffAt_const,
      hg₀, mul_ne_zero (mul_ne_zero hC (outputDenominator_ne h0)) hK, ?_⟩
    filter_upwards [hTail] with z hz
    have hh := he z hz.2
    refine ⟨?_, hh.2⟩
    rw [hh.1, R.cylindricalEndVector_polynomial j.succ hz.1, R.centredNumerator_input j]
    change C * outputDenominator d z * (K * (z - d.puncture j.succ)) = _
    unfold b
    ring

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
