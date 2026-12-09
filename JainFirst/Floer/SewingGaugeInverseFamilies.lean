module

public import JainFirst.Floer.TwoInputCayleyInheritance
public import JainFirst.Floer.CenteredCayleyTime
public import JainFirst.NativeInterface.V2.CommonOutputSewingSurface
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.TwoInputCayleyEndCharts
import all JainFirst.Floer.SecondInputHamiltonianRegions
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import all JainFirst.NativeInterface.V2.CommonOutputSewingGaugeFormula

/-! Ambient-smooth formulas for the actual inverse gauges on both sewing families. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff

namespace JainFirst.Floer.CayleyEnds

/-- Invert a positive affine half-plane map in the Cayley chart. -/
def inverseAffineOnDisc (m b : ℝ) (z : ℂ) : ℂ :=
  let u := (halfPlaneCoordinate z - (b : ℂ)) / (m : ℂ)
  (u - Complex.I) / (u + Complex.I)

end JainFirst.Floer.CayleyEnds

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds

private theorem affineInverse_eq {m b : ℝ} (hm : 0 < m) {z w : ℂ} (hw : w ≠ 1)
    (h : halfPlaneCoordinate z = (m : ℂ) * halfPlaneCoordinate w + (b : ℂ)) :
    inverseAffineOnDisc m b z = w := by
  unfold inverseAffineOnDisc
  rw [h, add_sub_cancel_right, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hm.ne')]
  exact cayley_inverseCayley hw

private theorem affineInverse_contDiffAt {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {m b : A → ℝ} {p : A × ℂ} (hm : ContDiffAt ℝ ∞ m p.1) (hb : ContDiffAt ℝ ∞ b p.1)
    (hmp : 0 < m p.1) (hz : p.2 ∈ closedDisc) (h1 : p.2 ≠ 1) :
    ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ inverseAffineOnDisc (m q.1) (b q.1) q.2) p := by
  let W : A × ℂ → ℂ := fun q ↦ (halfPlaneCoordinate q.2 - (b q.1 : ℂ)) / (m q.1 : ℂ)
  have hC := (halfPlaneCoordinate_contDiffAt h1).comp p (contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd p)
  have hmC : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ (m q.1 : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (hm.comp p contDiffAt_fst)
  have hbC : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ (b q.1 : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (hb.comp p contDiffAt_fst)
  have hW : ContDiffAt ℝ ∞ W p :=
    UnaryStrip.contDiffAt_complex_div (hC.sub hbC) hmC (ofReal_ne_zero.mpr hmp.ne')
  have hIm : 0 ≤ (W p).im := by
    unfold W
    rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
    exact div_nonneg (inverseCayley_im_nonneg hz h1) hmp.le
  exact UnaryStrip.contDiffAt_complex_div (hW.sub contDiffAt_const)
    (hW.add contDiffAt_const) (add_I_ne_zero_of_im_nonneg hIm)

/-- The first child inverse, in coordinates that are smooth in the positive scale. -/
def firstInputInverseFormula (p : ℝ × ℂ) : ℂ :=
  inverseAffineOnDisc p.1 ((1 - p.1) * a) p.2

theorem firstInputInverseFormula_eq (s : ℝ) (hs : 0 < s) (hlim : s < 1 / 3)
    {z : ℂ} (hz : z ∈ (oneNodeRawParentDomain s hs hlim).surface) :
    firstInputInverseFormula (s, z) = (oneNodeChildGauge s hs).invFun z := by
  let g := oneNodeChildGauge s hs
  let w := g.invFun z
  have hw : w ∈ normalizedTriangle.surface := oneNodeRawChild_inv_mapsTo_surface s hs hlim hz
  have h := oneNodeChildGauge_offset s hs hw.1 (contour_ne_one hw)
  change halfPlaneCoordinate (g.toFun w) - (a : ℂ) = (s : ℂ) * (halfPlaneCoordinate w - (a : ℂ)) at h
  rw [g.inverse.2 hz.1] at h
  apply affineInverse_eq hs (contour_ne_one hw)
  rw [sub_eq_iff_eq_add.mp h]
  push_cast
  ring

theorem firstInputInverseFormula_contDiffAt {p : ℝ × ℂ} (hs : 0 < p.1)
    (hz : p.2 ∈ closedDisc) (h1 : p.2 ≠ 1) : ContDiffAt ℝ ∞ firstInputInverseFormula p :=
  affineInverse_contDiffAt contDiffAt_id ((contDiffAt_const.sub contDiffAt_id).mul contDiffAt_const) hs hz h1

namespace CommonOutputSewing

private def secondSlope (s : ℝ) (v : Fin 2) : ℝ :=
  (if v = 0 then 1 else s) / (1 + s)

private def secondIntercept (s : ℝ) (v : Fin 2) : ℝ :=
  (if v = 0 then s * a else b) / (1 + s)

private theorem secondSlope_pos {s : ℝ} (hs : 0 < s) (v : Fin 2) :
    0 < secondSlope s v := div_pos (by split <;> positivity) (by positivity)

/-- Inverse normalized second component gauges with the shared child output. -/
def secondInputInverseFormula (v : Fin 2) (p : ℝ × ℂ) : ℂ :=
  let s := secondInputDilationLinear p.1
  inverseAffineOnDisc (secondSlope s v) (secondIntercept s v) p.2

theorem secondInputInverseFormula_eq (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (v : Fin 2)
    {z : ℂ} (hz : z ∈ (secondInputParent r hr hr').val.surface) :
    secondInputInverseFormula v (r, z) = (secondInputComponentGauge r hr hr' v).invFun z := by
  let g := secondInputComponentGauge r hr hr' v
  let w := g.invFun z
  let s := secondInputDilation r hr
  have hs : 0 < s := secondInputDilation_pos r hr
  have hw : w ∈ normalizedTriangle.surface := by
    fin_cases v
    · exact secondInputRootGauge_inv_mapsTo_surface r hr hr' hz
    · exact secondInputChildGauge_inv_mapsTo_surface r hr hr' hz
  have h := secondInputComponentGauge_coordinate r hr hr' v hw.1 (contour_ne_one hw)
  change halfPlaneCoordinate (g.toFun w) = _ at h
  rw [g.inverse.2 hz.1] at h
  unfold secondInputInverseFormula
  dsimp only
  rw [← secondInputDilation_eq_linear r hr]
  apply affineInverse_eq (secondSlope_pos hs v) (contour_ne_one hw)
  rw [h]
  have h1 : 1 + s ≠ 0 := by linarith
  have h1c : ((1 + s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1
  fin_cases v
  · change (halfPlaneCoordinate w + (s : ℂ) * (a : ℂ)) / ((1 + s : ℝ) : ℂ) =
      ((1 / (1 + s) : ℝ) : ℂ) * halfPlaneCoordinate w + ((s * a / (1 + s) : ℝ) : ℂ)
    push_cast at h1c ⊢
    field_simp [h1c]
  · change ((b : ℂ) + (s : ℂ) * halfPlaneCoordinate w) / ((1 + s : ℝ) : ℂ) =
      ((s / (1 + s) : ℝ) : ℂ) * halfPlaneCoordinate w + ((b / (1 + s) : ℝ) : ℂ)
    push_cast at h1c ⊢
    field_simp [h1c]
    ring

theorem secondInputInverseFormula_contDiffAt (v : Fin 2) {p : ℝ × ℂ} (hr : 0 < p.1)
    (hz : p.2 ∈ closedDisc) (h1 : p.2 ≠ 1) :
    ContDiffAt ℝ ∞ (secondInputInverseFormula v) p := by
  have hs : 0 < secondInputDilationLinear p.1 := by
    rw [← secondInputDilation_eq_linear p.1 hr]
    exact secondInputDilation_pos p.1 hr
  have hS : ContDiff ℝ ∞ secondInputDilationLinear := by
    unfold secondInputDilationLinear
    exact (contDiff_const.mul contDiff_id).div_const _
  have hm : ContDiffAt ℝ ∞ (fun r : ℝ ↦ secondSlope (secondInputDilationLinear r) v) p.1 := by
    have h₁ : ContDiff ℝ ∞ (fun r : ℝ ↦ if v = 0 then 1 else secondInputDilationLinear r) := by
      by_cases hv : v = 0
      · simpa only [hv, ite_true] using (contDiff_const (c := (1 : ℝ)))
      · simpa only [hv, ite_false] using hS
    exact h₁.contDiffAt.div (contDiffAt_const.add hS.contDiffAt) (by linarith)
  have hb : ContDiffAt ℝ ∞ (fun r : ℝ ↦ secondIntercept (secondInputDilationLinear r) v) p.1 := by
    have h₁ : ContDiff ℝ ∞ (fun r : ℝ ↦ if v = 0 then secondInputDilationLinear r * a else b) := by
      by_cases hv : v = 0
      · simpa only [hv, ite_true] using (hS.mul contDiff_const)
      · simpa only [hv, ite_false] using (contDiff_const (c := b))
    exact h₁.contDiffAt.div (contDiffAt_const.add hS.contDiffAt) (by linarith)
  exact affineInverse_contDiffAt hm hb (secondSlope_pos hs v) hz h1

end CommonOutputSewing
end JainFirst.NativeInterface.V2
