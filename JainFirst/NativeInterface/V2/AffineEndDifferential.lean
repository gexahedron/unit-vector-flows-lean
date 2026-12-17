module

public import JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.Cards.ClassInvariant3Germ
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The full real differential of the chosen affine strip charts. -/

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.CayleyEnds DomainTree

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- The common cylinder factor for the inverse Cayley coordinate of a marked disc. -/
def cylindricalFactor (d : Domain n) (w : ℂ) : ℂ :=
  d.puncture 0 * ((2 * I) / (w + I)^2) * (-(Real.pi : ℂ))

theorem cylindricalFactor_ne_zero (d : Domain n) {w : ℂ} (hw : 0 ≤ w.im) :
    cylindricalFactor d w ≠ 0 := by
  have h0 : d.puncture 0 ≠ 0 := by
    have h := d.puncture_mem_discBoundary 0
    exact fun he ↦ by
      rw [discBoundary, mem_sphere_zero_iff_norm, he, norm_zero] at h
      exact zero_ne_one h
  unfold cylindricalFactor
  exact mul_ne_zero (mul_ne_zero h0 (div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    (pow_ne_zero _ (add_I_ne_zero_of_im_nonneg hw)))) (neg_ne_zero.mpr (ofReal_ne_zero.mpr Real.pi_ne_zero))

namespace AffineEndRadii

variable {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- The first cylinder vector, read in the original marked disc. -/
def cylindricalEndVector (i : Fin (n+1)) (z : ℂ) : ℂ :=
  cylindricalFactor d (outputHalfPlaneCoordinate d z) *
    (outputHalfPlaneCoordinate d z - (R.center i : ℂ))

theorem endDisplacement_ne_zero (i : Fin (n+1)) {z : ℂ} (hz : z ∈ d.surface) :
    outputHalfPlaneCoordinate d z - (R.center i : ℂ) ≠ 0 := by
  apply sub_ne_zero.mpr
  cases i using Fin.cases with
  | zero => exact outputHalfPlaneCoordinate_ne_mark d hz ⟨0,hn⟩
  | succ i => exact outputHalfPlaneCoordinate_ne_mark d hz i

theorem cylindricalEndVector_ne_zero (i : Fin (n+1)) {z : ℂ} (hz : z ∈ d.surface) :
    R.cylindricalEndVector i z ≠ 0 :=
  mul_ne_zero (cylindricalFactor_ne_zero d (outputHalfPlaneCoordinate_im_nonneg d hz))
    (R.endDisplacement_ne_zero i hz)

private def endExponential (c r : ℝ) (x : ℂ) : ℂ :=
  (c : ℂ) - (r : ℂ) * exp (-(Real.pi : ℂ) * x)

private theorem hasDerivAt_endExponential (c r : ℝ) (x : ℂ) :
    HasDerivAt (endExponential c r)
      (-(Real.pi : ℂ) * (endExponential c r x - (c : ℂ))) x := by
  have h := ((((hasDerivAt_id x).const_mul (-(Real.pi : ℂ))).cexp).const_mul (r : ℂ)).const_sub (c : ℂ)
  change HasDerivAt (endExponential c r)
    (-((r : ℂ) * (exp (-(Real.pi : ℂ) * x) * (-(Real.pi : ℂ) * 1)))) x at h
  have he : (-((r : ℂ) * (exp (-(Real.pi : ℂ) * x) * (-(Real.pi : ℂ) * 1)))) =
      -(Real.pi : ℂ) * (endExponential c r x - (c : ℂ)) := by
    unfold endExponential
    ring
  rwa [he] at h

private def rotatedCayley (d : Domain n) (w : ℂ) : ℂ :=
  d.puncture 0 * ((w - I) / (w + I))

private theorem hasDerivAt_rotatedCayley (d : Domain n) {w : ℂ} (hw : w + I ≠ 0) :
    HasDerivAt (rotatedCayley d) (d.puncture 0 * ((2 * I) / (w + I)^2)) w := by
  have h := (((hasDerivAt_id w).sub_const I).div ((hasDerivAt_id w).add_const I) hw).const_mul (d.puncture 0)
  change HasDerivAt (rotatedCayley d)
    (d.puncture 0 * ((1 * (w + I) - (w - I) * 1) / (w + I)^2)) w at h
  have he : 1 * (w + I) - (w - I) * 1 = 2 * I := by ring
  rwa [he] at h

/-- The literal affine chart differential on the whole closed half-strip. -/
theorem chart_fderivWithin_apply (i : Fin (n+1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    fderivWithin ℝ (R.chart i).toFun (endHalfStrip (decide (i = 0))) p v =
      equivRealProdCLM.symm v * R.cylindricalEndVector i ((R.chart i).toFun p) := by
  let c := R.center i
  let r := R.radius i
  let q (x : ℝ × ℝ) := endExponential c r (equivRealProdCLM.symm x)
  have hQ (x : ℝ × ℝ) : q x = (c : ℂ) + (r : ℂ) * stripExp x.1 x.2 := by
    have hPoint : Floer.stripPoint x.1 x.2 = equivRealProdCLM.symm x := by
      simpa using Floer.stripPoint_re_im (equivRealProdCLM.symm x)
    simp only [q,endExponential,stripExp,hPoint,mul_neg,sub_eq_add_neg]
  have hChart (x : ℝ × ℝ) (hx : x ∈ endHalfStrip (decide (i = 0))) :
      (R.chart i).toFun x = rotatedCayley d (q x) := by
    rw [R.chart_apply i hx.2]
    simp only [strip,rotatedCayley,hQ,centeredStrip,outputFrame_invFun_eq,c,r]
  have hW : outputHalfPlaneCoordinate d ((R.chart i).toFun p) = q p := by
    rw [R.chart_apply i hp.2, R.strip_coordinate i hp.2, hQ]
  have hz := (R.chart i).mapsTo_surface hp
  have hw := outputHalfPlaneCoordinate_im_nonneg d hz
  rw [hW] at hw
  have hF := (hasDerivAt_rotatedCayley d (add_I_ne_zero_of_im_nonneg hw)).comp
    (equivRealProdCLM.symm p) (hasDerivAt_endExponential c r (equivRealProdCLM.symm p))
  have h := (hF.hasFDerivAt.restrictScalars ℝ).comp p equivRealProdCLM.symm.hasFDerivAt
  have hEq : EqOn (R.chart i).toFun ((rotatedCayley d ∘ endExponential c r) ∘ equivRealProdCLM.symm)
      (endHalfStrip (decide (i = 0))) := hChart
  have hD := (h.hasFDerivWithinAt.congr' hEq hp).fderivWithin (UnaryStrip.uniqueDiffOn_endHalfStrip _ p hp)
  rw [hD]
  change equivRealProdCLM.symm v *
      (d.puncture 0 * (2 * I / (q p + I)^2) * (-(Real.pi : ℂ) * (q p - (c : ℂ)))) = _
  rw [cylindricalEndVector, hW, cylindricalFactor]
  ring

/-- The full real derivative on the open cylinder, using the original chart. -/
theorem chart_fderiv_apply (i : Fin (n+1)) {p : ℝ × ℝ}
    (hp : p ∈ interior (endHalfStrip (decide (i = 0)))) (v : ℝ × ℝ) :
    fderiv ℝ (R.chart i).toFun p v =
      equivRealProdCLM.symm v * R.cylindricalEndVector i ((R.chart i).toFun p) := by
  rw [← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hp)]
  exact R.chart_fderivWithin_apply i (interior_subset hp) v

end AffineEndRadii
end JainFirst.NativeInterface.V2.MarkedAffineSplice
