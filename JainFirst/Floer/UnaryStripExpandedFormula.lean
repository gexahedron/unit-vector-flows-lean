module

public import JainFirst.Floer.UnaryStripCompactLength
public import JainFirst.Floer.UnaryStripFullChart
public import JainFirst.Floer.ExplicitPolygonExpansion
public import JainFirst.NativeInterface.V2.Analysis
import all JainFirst.DiscBoundaryExpansionBoundary
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.NativeInterface.V2.Analysis

/-! In the native compactified square, factor the vanishing positive real
magnitudes out of the two arguments in the explicit radial expansion.
The remaining arguments stay in the slit plane, jointly in the marks. -/

public noncomputable section

open Complex Filter Function Set
open scoped BigOperators ContDiff Topology

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open DiscBoundaryExpansion

local notation "Square" => ChordInterval × ChordInterval
local notation "Parameters" => ℝ × Square

private def endRay (t : ChordInterval) : ℂ := stripExp 0 t

private theorem endRay_ne_zero (t : ChordInterval) : endRay t ≠ 0 :=
  stripExp_ne_zero _ _

private theorem endRay_im_nonneg (t : ChordInterval) : 0 ≤ (endRay t).im :=
  stripExp_im_nonneg t.property

private theorem endRay_mul_conj (t : ChordInterval) : endRay t * star (endRay t) = 1 := by
  change endRay t * (starRingEnd ℂ) (endRay t) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [endRay, stripExp, stripPoint, Complex.norm_exp, Complex.mul_re]

@[fun_prop] private theorem continuous_endRay : Continuous endRay := by
  unfold endRay stripExp stripPoint
  fun_prop

private def firstDenominator (q : Parameters) : ℂ :=
  (1 - ((q.2.1 : ℝ) : ℂ)) * endRay q.2.2 + ((q.2.1 : ℝ) : ℂ) * ((q.1 : ℂ) + I)

private def secondDenominator (q : Parameters) : ℂ :=
  (1 - ((q.2.1 : ℝ) : ℂ)) * ((q.1 : ℂ) - I) +
    ((q.2.1 : ℝ) : ℂ) * ((q.1 : ℂ)^2 + 1) * star (endRay q.2.2)

private theorem firstDenominator_im (q : Parameters) : (firstDenominator q).im =
    (1 - (q.2.1 : ℝ)) * (endRay q.2.2).im + (q.2.1 : ℝ) := by
  simp [firstDenominator, Complex.add_im, Complex.sub_im, Complex.sub_re, Complex.mul_im,
    Complex.add_re]

private theorem secondDenominator_im (q : Parameters) : (secondDenominator q).im =
    -(1 - (q.2.1 : ℝ)) - (q.2.1 : ℝ) * (q.1 ^ 2 + 1) * (endRay q.2.2).im := by
  simp [secondDenominator, pow_two, Complex.add_im, Complex.sub_im, Complex.sub_re,
    Complex.mul_im, Complex.mul_re, Complex.add_re]
  ring

private theorem firstDenominator_im_nonneg (q : Parameters) : 0 ≤ (firstDenominator q).im := by
  rw [firstDenominator_im]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr q.2.1.property.2)
    (endRay_im_nonneg _)) q.2.1.property.1

private theorem secondDenominator_im_nonpos (q : Parameters) : (secondDenominator q).im ≤ 0 := by
  rw [secondDenominator_im]
  have hm := mul_nonneg
    (mul_nonneg q.2.1.property.1 (show 0 ≤ q.1 ^ 2 + 1 by positivity)) (endRay_im_nonneg q.2.2)
  linarith [q.2.1.property.2]

private theorem firstDenominator_ne_zero (q : Parameters) : firstDenominator q ≠ 0 := by
  by_cases h : (q.2.1 : ℝ) = 0
  · simpa [firstDenominator, h] using endRay_ne_zero q.2.2
  · intro hz
    have hf := congrArg Complex.im hz
    rw [firstDenominator_im, Complex.zero_im] at hf
    have hm := mul_nonneg (sub_nonneg.mpr q.2.1.property.2) (endRay_im_nonneg q.2.2)
    linarith [lt_of_le_of_ne q.2.1.property.1 (Ne.symm h)]

private theorem secondDenominator_ne_zero (q : Parameters) : secondDenominator q ≠ 0 := by
  by_cases h : (q.2.1 : ℝ) = 1
  · have hr : (q.1 : ℂ)^2 + 1 ≠ 0 := by
      intro hz
      have he := congrArg Complex.re hz
      simp [pow_two, Complex.mul_re, Complex.add_re] at he
      nlinarith [sq_nonneg q.1]
    have ht : star (endRay q.2.2) ≠ 0 := by simpa using endRay_ne_zero q.2.2
    simpa [secondDenominator, h] using mul_ne_zero hr ht
  · intro hz
    have hf := congrArg Complex.im hz
    rw [secondDenominator_im, Complex.zero_im] at hf
    have hm := mul_nonneg
      (mul_nonneg q.2.1.property.1 (show 0 ≤ q.1 ^ 2 + 1 by positivity)) (endRay_im_nonneg q.2.2)
    linarith [lt_of_le_of_ne q.2.1.property.2 h]

private theorem slitPlane_of_nonneg_of_ne_zero {z : ℂ} (hz : 0 ≤ z.re) (hn : z ≠ 0) :
    z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hz.eq_or_lt with h | h
  · exact Or.inr fun hi ↦ hn (Complex.ext h.symm hi)
  · exact Or.inl h

private def firstArgument (q : Parameters) : ℂ := 2 * I / firstDenominator q
private def secondArgument (q : Parameters) : ℂ := -2 * I / secondDenominator q

private theorem firstArgument_mem_slitPlane (q : Parameters) : firstArgument q ∈ slitPlane := by
  have h : 0 ≤ (firstArgument q).re := by
    simpa [firstArgument, Complex.div_re, Complex.mul_re, Complex.mul_im]
      using div_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (firstDenominator_im_nonneg q))
        (Complex.normSq_nonneg (firstDenominator q))
  exact slitPlane_of_nonneg_of_ne_zero h (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
    (firstDenominator_ne_zero q))

private theorem secondArgument_mem_slitPlane (q : Parameters) : secondArgument q ∈ slitPlane := by
  have h : 0 ≤ (secondArgument q).re := by
    simpa [secondArgument, Complex.div_re, Complex.mul_re, Complex.mul_im]
      using div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)
        (secondDenominator_im_nonpos q)) (Complex.normSq_nonneg (secondDenominator q))
  exact slitPlane_of_nonneg_of_ne_zero h (div_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) I_ne_zero)
    (secondDenominator_ne_zero q))

@[fun_prop] private theorem continuous_firstDenominator : Continuous firstDenominator := by
  unfold firstDenominator
  fun_prop

@[fun_prop] private theorem continuous_secondDenominator : Continuous secondDenominator := by
  unfold secondDenominator
  fun_prop

@[fun_prop] private theorem continuous_firstArg : Continuous (Complex.arg ∘ firstArgument) := by
  have h : Continuous firstArgument := continuous_const.div continuous_firstDenominator
    firstDenominator_ne_zero
  exact continuous_iff_continuousAt.2 fun q ↦
    (Complex.continuousAt_arg (firstArgument_mem_slitPlane q)).comp h.continuousAt

@[fun_prop] private theorem continuous_secondArg : Continuous (Complex.arg ∘ secondArgument) := by
  have h : Continuous secondArgument := continuous_const.div continuous_secondDenominator
    secondDenominator_ne_zero
  exact continuous_iff_continuousAt.2 fun q ↦
    (Complex.continuousAt_arg (secondArgument_mem_slitPlane q)).comp h.continuousAt

private def rawCayleyPoint (q : Parameters) : ℂ :=
  ((1 - ((q.2.1 : ℝ) : ℂ)) * endRay q.2.2 + ((q.2.1 : ℝ) : ℂ) * ((q.1 : ℂ) - I)) /
    firstDenominator q

@[fun_prop] private theorem continuous_rawCayleyPoint : Continuous rawCayleyPoint := by
  unfold rawCayleyPoint
  exact (by fun_prop : Continuous fun q : Parameters ↦
    (1 - ((q.2.1 : ℝ) : ℂ)) * endRay q.2.2 + ((q.2.1 : ℝ) : ℂ) * ((q.1 : ℂ) - I))
    |>.div continuous_firstDenominator firstDenominator_ne_zero

private def realInput (d : PolygonDomain 1) : ℝ := (fromDisc (normalizedInput d)).re

private def compactFeatures (x : PolygonDomain 1 × Square) : Parameters :=
  (realInput x.1, (unaryCompactLength x.2.1, x.2.2))

@[fun_prop] private theorem continuous_angle (i : Fin 2) :
    Continuous (fun d : PolygonDomain 1 ↦ d.angle i) :=
  (continuous_apply i).comp continuous_induced_dom

@[fun_prop] private theorem continuous_puncture (i : Fin 2) :
    Continuous (fun d : PolygonDomain 1 ↦ d.puncture i) := by
  unfold PolygonDomain.puncture
  fun_prop

@[fun_prop] private theorem continuous_realInput : Continuous realInput := by
  have hc : Continuous (normalizedInput : PolygonDomain 1 → ℂ) :=
    (continuous_puncture 1).div (continuous_puncture 0) (fun d ↦ Complex.exp_ne_zero _)
  have hh : Continuous (fun d : PolygonDomain 1 ↦
      I * (1 + normalizedInput d) / (1 - normalizedInput d)) :=
    (continuous_const.mul (continuous_const.add hc)).div (continuous_const.sub hc)
      (fun d ↦ sub_ne_zero.mpr (normalizedInput_ne_one d).symm)
  exact Complex.continuous_re.comp hh

@[fun_prop] private theorem continuous_expansionRotation :
    Continuous (rotationAngle : PolygonDomain 1 → ℝ) := by
  have hsum (d : PolygonDomain 1) : (∑ i, d.angle i) = d.angle 0 + d.angle 1 :=
    Fin.sum_univ_two d.angle
  have hc : Continuous (fun d : PolygonDomain 1 ↦ ∑ i, d.angle i) := by
    have he : (fun d : PolygonDomain 1 ↦ ∑ i, d.angle i) =
        (fun d : PolygonDomain 1 ↦ d.angle 0) + (fun d : PolygonDomain 1 ↦ d.angle 1) :=
      funext hsum
    rw [he]
    exact (continuous_angle 0).add (continuous_angle 1)
  change Continuous (fun d : PolygonDomain 1 ↦ rotationAngle d)
  simp only [rotationAngle, epsilon]
  exact ((continuous_const (y := Real.pi / 2)).sub
    (hc.div_const (2 * ((1 : ℕ) + 1 : ℝ)))).add
    (((continuous_const (y := 2 * Real.pi)).sub (continuous_angle (Fin.last 1))).div_const 4)

@[fun_prop] private theorem continuous_compactFeatures : Continuous compactFeatures :=
  (continuous_realInput.comp continuous_fst).prodMk
    ((unaryCompactLength.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

/-- The explicit radial expansion on the whole native square, with its two
continuously extended end intervals and its actual marked dependence. -/
def expandedUnaryStripValue (x : PolygonDomain 1 × Square) : ℂ :=
  let q := compactFeatures x
  x.1.puncture 0 * rawCayleyPoint q *
    Complex.exp ((((rotationAngle x.1 -
      ((Complex.arg ∘ firstArgument) q + (Complex.arg ∘ secondArgument) q) / 2) : ℝ) : ℂ) * I)

theorem continuous_expandedUnaryStripValue : Continuous expandedUnaryStripValue := by
  have harg₀ := continuous_firstArg.comp continuous_compactFeatures
  have harg₁ := continuous_secondArg.comp continuous_compactFeatures
  have hangle := (continuous_expansionRotation.comp continuous_fst).sub
    ((harg₀.add harg₁).div_const 2)
  have hphase := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp hangle).mul (continuous_const (y := I)))
  exact (((continuous_puncture 0).comp continuous_fst).mul
    (continuous_rawCayleyPoint.comp continuous_compactFeatures)).mul hphase

end JainFirst.Floer.UnaryStrip
