module

public import JainFirst.NativeInterface.V2.AffineCylindricalSourceFrame
public import JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.Cards.ClassInvariant3Log
public import JainFirst.Floer.QuadrilateralBaselineSmooth
import all JainFirst.Floer.Cards.ClassInvariant3Germ
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.Floer.AffineAnchoredEndCharts
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The actual affine end coordinates have smooth inverses at all points of
the punctured closed disc, including both real strip edges. -/

@[expose] public noncomputable section

open Complex Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer Floer.CayleyEnds Floer.UnaryStrip DomainTree

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- The inverse normalized upper-half-plane coordinate of the actual affine end. -/
def chartCoordinate (i : Fin (n + 1)) (z : ℂ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (stripLog
    ((outputHalfPlaneCoordinate d z - (R.center i : ℂ)) / (R.radius i : ℂ)))

theorem chartCoordinate_chart (i : Fin (n + 1)) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) :
    R.chartCoordinate i ((R.chart i).toFun p) = p := by
  rw [chartCoordinate, R.chart_apply i hp, R.strip_coordinate i hp, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (R.radius_pos i).ne'), stripLog_stripExp hp]
  have heq : Floer.stripPoint p.1 p.2 = Complex.equivRealProdCLM.symm p := by
    simpa using Floer.stripPoint_re_im (Complex.equivRealProdCLM.symm p)
  rw [heq, ContinuousLinearEquiv.apply_symm_apply]

private theorem chartDisplacement_spec (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.surface) :
    let a := (outputHalfPlaneCoordinate d z - (R.center i : ℂ)) / (R.radius i : ℂ)
    0 ≤ a.im ∧ a ≠ 0 := by
  constructor
  · rw [Complex.div_ofReal_im, sub_im, ofReal_im, sub_zero]
    exact div_nonneg (outputHalfPlaneCoordinate_im_nonneg d hz) (R.radius_pos i).le
  · exact div_ne_zero (R.endDisplacement_ne_zero i hz) (ofReal_ne_zero.mpr (R.radius_pos i).ne')

theorem chartCoordinate_mem_closedStrip (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.surface) :
    R.chartCoordinate i z ∈ closedStrip :=
  stripLog_im_mem (R.chartDisplacement_spec i hz).1

/-- The inverse is ambient smooth at every point of the punctured closed disc. -/
theorem chartCoordinate_contDiffAt (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (R.chartCoordinate i) z := by
  let W (q : ℂ) := (outputHalfPlaneCoordinate d q - (R.center i : ℂ)) / (R.radius i : ℂ)
  have hW : ContDiffAt ℝ ∞ W z :=
    ((outputHalfPlaneCoordinate_contDiffAt d hz).sub contDiffAt_const).div_const _
  have hSpec := R.chartDisplacement_spec i hz
  have hlog := ((analyticAt_clog (rotated_mem_slitPlane hSpec.1 hSpec.2)).restrictScalars
    (𝕜 := ℝ)).contDiffAt.comp z
      (contDiffAt_const.mul hW : ContDiffAt ℝ ∞ (fun q ↦ -Complex.I * W q) z)
  have hl : ContDiffAt ℝ ∞ (fun q ↦ stripLog (W q)) z :=
    (hlog.neg.div_const _).add contDiffAt_const
  exact Complex.equivRealProdCLM.contDiff.contDiffAt.comp z hl

theorem chart_chartCoordinate (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.surface) :
    (R.chart i).toFun (R.chartCoordinate i z) = z := by
  let W := outputHalfPlaneCoordinate d z
  let a := (W - (R.center i : ℂ)) / (R.radius i : ℂ)
  have ha : a ≠ 0 := (R.chartDisplacement_spec i hz).2
  have hR : (R.radius i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (R.radius_pos i).ne'
  have hCoord : (R.center i : ℂ) + (R.radius i : ℂ) * a = W := by
    dsimp only [a]
    field_simp [hR]
    ring
  rw [R.chart_apply i (R.chartCoordinate_mem_closedStrip i hz), strip, centeredStrip]
  change (outputFrame d).invFun (cayley ((R.center i : ℂ) +
    (R.radius i : ℂ) * stripExp (stripLog a).re (stripLog a).im)) = z
  rw [stripExp_stripLog ha, hCoord]
  change (outputFrame d).invFun (cayley (outputHalfPlaneCoordinate d z)) = z
  rw [outputHalfPlaneCoordinate, cayley_inverseCayley (outputFrame_on_surface hz).2,
    (outputFrame d).inverse.1 hz.1]

/-- The explicit physical strip formula is ambient smooth at each unpunctured
closed strip point, also before imposing an end sign. -/
theorem strip_contDiffAt (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    ContDiffAt ℝ ∞ (R.strip i) p := by
  have hc : ContDiffAt ℝ ∞ (centeredStrip (R.center i) (R.radius i)) p :=
    (centeredStrip_joint_contDiffAt (R.center i) (R.radius_pos i) hp).comp p
      ((contDiffAt_const (c := R.center i)).prodMk
        ((contDiffAt_const (c := R.radius i)).prodMk contDiffAt_id))
  change ContDiffAt ℝ ∞ (fun x ↦ (outputFrame d).invFun (centeredStrip (R.center i) (R.radius i) x)) p
  simp only [outputFrame_invFun_eq]
  exact contDiffAt_const.mul hc

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
