module

public import JainFirst.NativeInterface.V2.OneNodeInheritedEnds
public import JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariant3Log

/-!
# Strip ends with a prescribed centered Cayley radius

Positive affine maps of the upper half-plane give a common parametrization
of every selected strip end. The center fixes the affine time coordinate,
while the positive radius controls the retained length of the end.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.Floer.CayleyEnds

open JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2

/-- The Cayley coordinate on the disc away from the output at one. -/
def halfPlaneCoordinate (z : ℂ) : ℂ := Complex.I * (1 + z) / (1 - z)

/-- A centered strip in the disc, scaled by the given positive radius. -/
def centeredStrip (c ρ : ℝ) (p : ℝ × ℝ) : ℂ :=
  let w := (c : ℂ) + (ρ : ℂ) * stripExp p.1 p.2
  (w - Complex.I) / (w + Complex.I)

theorem stripExp_length_translate (a s t : ℝ) :
    stripExp (s + a) t = (Real.exp (-Real.pi * a) : ℂ) * stripExp s t := by
  have h := stripExp_translate (Real.exp_pos (-Real.pi * a)) s t
  rw [Real.log_exp] at h
  have he : -(-Real.pi * a) / Real.pi = a := by field_simp [Real.pi_ne_zero]
  rwa [he] at h

theorem halfPlaneCoordinate_centeredStrip (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    halfPlaneCoordinate (centeredStrip c ρ p) = (c : ℂ) + (ρ : ℂ) * stripExp p.1 p.2 := by
  have hi : 0 ≤ ((c : ℂ) + (ρ : ℂ) * stripExp p.1 p.2).im := by
    simpa only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] using
      mul_nonneg hρ.le (stripExp_im_nonneg hp)
  exact I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hi)

theorem centeredStrip_closed_ne_one (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) : centeredStrip c ρ p ∈ closedDisc ∧ centeredStrip c ρ p ≠ 1 := by
  have hi : 0 ≤ ((c : ℂ) + (ρ : ℂ) * stripExp p.1 p.2).im := by
    simpa only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] using
      mul_nonneg hρ.le (stripExp_im_nonneg hp)
  have h := bijOn_sub_I_div_add_I_im_nonneg.mapsTo hi
  change centeredStrip c ρ p ∈ closedBall (0 : ℂ) 1 \ {1} at h
  exact ⟨h.1, fun hw ↦ h.2 (mem_singleton_iff.mpr hw)⟩

private def scaleGauge (c ρ : ℝ) (hρ : 0 < ρ) (j : Fin 2) : BoundaryAffine :=
  ⟨ρ / Real.exp (-Real.pi * endOffset j), div_pos hρ (Real.exp_pos _), c⟩

private theorem scaleGauge_strip (c ρ : ℝ) (hρ : 0 < ρ) (j : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) :
    (scaleGauge c ρ hρ j).gauge.toFun ((canonicalEndChart j).toFun p) = centeredStrip c ρ p := by
  rw [canonicalEndChart_apply, fullStripChart]
  have hpi : 0 ≤ (stripExp (p.1 + endOffset j) p.2).im :=
    stripExp_im_nonneg (show (p.1 + endOffset j, p.2) ∈ closedStrip from hp)
  have he : (((scaleGauge c ρ hρ j).scale : ℝ) : ℂ) *
        (Real.exp (-Real.pi * endOffset j) : ℂ) = (ρ : ℂ) := by
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    exact div_mul_cancel₀ ρ (Real.exp_ne_zero _)
  change (scaleGauge c ρ hρ j).gauge.toFun
      (cayley (stripExp (p.1 + endOffset j) p.2)) =
    cayley ((c : ℂ) + (ρ : ℂ) * stripExp p.1 p.2)
  rw [(scaleGauge c ρ hρ j).gauge_cayley hpi, stripExp_length_translate, ← mul_assoc, he, add_comm]
  rfl

private theorem scaleGauge_input (c ρ : ℝ) (hρ : 0 < ρ) (j : Fin 2) :
    (scaleGauge c ρ hρ j).gauge.toFun (canonicalDomain.puncture 1) =
      ((c : ℂ) - Complex.I) / ((c : ℂ) + Complex.I) := by
  have hc := (scaleGauge c ρ hρ j).gauge_cayley (z := (0 : ℂ)) (by simp)
  rw [mul_zero, zero_add] at hc
  change (scaleGauge c ρ hρ j).gauge.toFun (cayley 0) = cayley (c : ℂ) at hc
  rw [puncture_one]
  change (scaleGauge c ρ hρ j).gauge.toFun (-1) = cayley (c : ℂ)
  rw [← hc]
  simp [cayley, Complex.I_ne_zero]

/-- Use a centered affine chart at a marked output or input, provided the
selected closed half-strip lies in the punctured polygon. -/
def centeredEndChart {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (j : Fin 2)
    (c ρ : ℝ) (hρ : 0 < ρ) (hout : (j = 0) ↔ (i = 0))
    (hmark : d.puncture i = if j = 0 then 1 else ((c : ℂ) - Complex.I) / ((c : ℂ) + Complex.I))
    (hcont : MapsTo (centeredStrip c ρ) (endHalfStrip (decide (i = 0))) d.surface) : StripLikeEnd d i := by
  refine (canonicalEndChart j).transportMarked (scaleGauge c ρ hρ j).gauge ?_ hout ?_
  · rw [hmark]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
    rcases hj with rfl | rfl
    · rw [puncture_zero, (scaleGauge c ρ hρ 0).gauge_one, ite_eq_left rfl]
    · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      exact scaleGauge_input c ρ hρ 1
  · intro p hp
    rw [Function.comp_apply, scaleGauge_strip c ρ hρ j hp.2]
    have he : decide (j = 0) = decide (i = 0) := decide_eq_decide.mpr hout
    exact hcont (he ▸ hp)

theorem centeredEndChart_apply {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (j : Fin 2)
    (c ρ : ℝ) (hρ : 0 < ρ) (hout : (j = 0) ↔ (i = 0)) (hmark) (hcont)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (centeredEndChart d i j c ρ hρ hout hmark hcont).toFun p = centeredStrip c ρ p := by
  unfold centeredEndChart StripLikeEnd.transportMarked
  exact scaleGauge_strip c ρ hρ j hp

/-- The actual transverse time of a centered upper-half-plane coordinate. -/
def centeredTime (c : ℝ) (z : ℂ) : ℝ :=
  (stripLog (halfPlaneCoordinate z - (c : ℂ))).im

theorem centeredTime_centeredStrip (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) : centeredTime c (centeredStrip c ρ p) = p.2 := by
  rw [centeredTime, halfPlaneCoordinate_centeredStrip c hρ hp, add_sub_cancel_left, ← stripExp_translate hρ,
    stripLog_stripExp (show (p.1 + (-Real.log ρ / Real.pi), p.2) ∈ closedStrip from hp)]
  simp [stripPoint]

end JainFirst.Floer.CayleyEnds
