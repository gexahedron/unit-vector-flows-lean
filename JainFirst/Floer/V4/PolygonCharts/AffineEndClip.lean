module

public import JainFirst.Floer.V4.PolygonCharts.AffineEndInverse
public import JainFirst.Floer.V4.PolygonCharts.CollarLengthClip

/-! Smoothly shorten the actual reference polygon collars in their own
coordinates. Only the longitudinal coordinate changes. -/

@[expose] public noncomputable section

open Finset Function Set
open scoped BigOperators ContDiff

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- The longitudinal coordinate strictly exceeds the signed cutoff. -/
def endLengthExceeds (out : Bool) (cutoff s : ℝ) : Prop :=
  if out then s < -cutoff else cutoff < s

private theorem endHalfStrip_of_endLengthExceeds {out : Bool} {cutoff : ℝ} (hcutoff : 0 ≤ cutoff)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) (hdeep : endLengthExceeds out cutoff p.1) :
    p ∈ endHalfStrip out := by
  cases out
  · have h : cutoff < p.1 := hdeep
    exact ⟨hcutoff.trans h.le, hp⟩
  · have h : p.1 < -cutoff := hdeep
    exact ⟨h.le.trans (neg_nonpos.mpr hcutoff), hp⟩

private theorem lengthClip_eq_self_of_not_deep {out : Bool} {cutoff s : ℝ}
    (h : ¬ endLengthExceeds out cutoff s) : collarLengthClip out cutoff s = s := by
  cases out
  · exact collarLengthClip_eq_self (out := false) (le_of_not_gt h)
  · exact collarLengthClip_eq_self (out := true) (le_of_not_gt h)

private theorem clipped_mem_endHalfStrip {out : Bool} {cutoff : ℝ} (hcutoff : 0 ≤ cutoff)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) (hdeep : endLengthExceeds out cutoff p.1) :
    (collarLengthClip out cutoff p.1, p.2) ∈ endHalfStrip out := by
  cases out
  · have h : cutoff < p.1 := hdeep
    exact ⟨hcutoff.trans (collarLengthClip_bounds (out := false) h.le).1, hp⟩
  · have h : p.1 < -cutoff := hdeep
    exact ⟨(collarLengthClip_bounds (out := true) h.le).2.trans (neg_nonpos.mpr hcutoff), hp⟩

/-- The signed depth change, made in the true end and glued through the
identity in the complementary region. -/
def clipCorrection (cutoff : ℝ) (i : Fin (n + 1)) (z : ℂ) : ℂ :=
  let p := R.chartCoordinate i z
  R.strip i (collarLengthClip (decide (i = 0)) cutoff p.1, p.2) - z

/-- The actual fixed-reference shortening on the original punctured source. -/
def clippedSource (cutoff : ℝ) (z : ℂ) : ℂ :=
  z + ∑ i, R.clipCorrection cutoff i z

theorem clippedSource_contDiffAt (cutoff : ℝ) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (R.clippedSource cutoff) z := by
  apply contDiffAt_id.add
  apply ContDiffAt.sum
  intro i _
  let p := R.chartCoordinate i
  let C (w : ℂ) := (collarLengthClip (decide (i = 0)) cutoff (p w).1, (p w).2)
  have hp := R.chartCoordinate_contDiffAt i hz
  have hC : ContDiffAt ℝ ∞ C z :=
    (((contDiff_collarLengthClip (decide (i = 0)) cutoff).contDiffAt).comp z hp.fst).prodMk hp.snd
  have hmem : C z ∈ closedStrip := R.chartCoordinate_mem_closedStrip i hz
  exact ((R.strip_contDiffAt i hmem).comp z hC).sub contDiffAt_id

private theorem clipCorrection_eq_zero (cutoff : ℝ) (i : Fin (n + 1))
    {z : ℂ} (hz : z ∈ d.surface)
    (h : ¬ endLengthExceeds (decide (i = 0)) cutoff (R.chartCoordinate i z).1) :
    R.clipCorrection cutoff i z = 0 := by
  rw [clipCorrection, lengthClip_eq_self_of_not_deep h, Prod.mk.eta,
    ← R.chart_apply i (R.chartCoordinate_mem_closedStrip i hz), R.chart_chartCoordinate i hz,
    sub_self]

private theorem mem_chartImage_of_endLengthExceeds {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) (i : Fin (n + 1))
    {z : ℂ} (hz : z ∈ d.surface)
    (h : endLengthExceeds (decide (i = 0)) cutoff (R.chartCoordinate i z).1) :
    z ∈ (R.chart i).toFun '' endHalfStrip (decide (i = 0)) :=
  ⟨R.chartCoordinate i z, endHalfStrip_of_endLengthExceeds hcutoff (R.chartCoordinate_mem_closedStrip i hz) h,
    R.chart_chartCoordinate i hz⟩

theorem clippedSource_eq_self_of_no_deep (cutoff : ℝ) {z : ℂ} (hz : z ∈ d.surface)
    (h : ∀ i : Fin (n + 1), ¬ endLengthExceeds (decide (i = 0)) cutoff (R.chartCoordinate i z).1) :
    R.clippedSource cutoff z = z := by
  simp only [clippedSource, R.clipCorrection_eq_zero cutoff _ hz (h _), sum_const_zero, add_zero]

/-- Only one end acts at a deep point, so the clip is exactly the original
strip chart evaluated at the clipped length and the same time. -/
theorem clippedSource_eq_chart (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) (i : Fin (n + 1))
    {z : ℂ} (hz : z ∈ d.surface)
    (h : endLengthExceeds (decide (i = 0)) cutoff (R.chartCoordinate i z).1) :
    R.clippedSource cutoff z =
      (R.chart i).toFun (collarLengthClip (decide (i = 0)) cutoff (R.chartCoordinate i z).1,
        (R.chartCoordinate i z).2) := by
  classical
  have hi := R.mem_chartImage_of_endLengthExceeds hcutoff i hz h
  have hj (j : Fin (n + 1)) (hji : j ≠ i) :
      ¬ endLengthExceeds (decide (j = 0)) cutoff (R.chartCoordinate j z).1 := fun hj ↦
    (Set.disjoint_left.1 (R.chart_separated hji)) (R.mem_chartImage_of_endLengthExceeds hcutoff j hz hj) hi
  have hsum : (∑ j, R.clipCorrection cutoff j z) = R.clipCorrection cutoff i z :=
    sum_eq_single i (fun j _ hji ↦ R.clipCorrection_eq_zero cutoff j hz (hj j hji))
      (fun hm ↦ (hm (mem_univ i)).elim)
  have hclip := clipped_mem_endHalfStrip hcutoff (R.chartCoordinate_mem_closedStrip i hz) h
  rw [clippedSource, hsum, clipCorrection, ← R.chart_apply i hclip.2]
  abel

theorem clippedSource_mapsTo_surface {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) :
    MapsTo (R.clippedSource cutoff) d.surface d.surface := by
  intro z hz
  by_cases h : ∃ i : Fin (n + 1), endLengthExceeds (decide (i = 0)) cutoff (R.chartCoordinate i z).1
  · obtain ⟨i, hi⟩ := h
    rw [R.clippedSource_eq_chart cutoff hcutoff i hz hi]
    exact (R.chart i).mapsTo_surface (clipped_mem_endHalfStrip hcutoff
      (R.chartCoordinate_mem_closedStrip i hz) hi)
  · rw [R.clippedSource_eq_self_of_no_deep cutoff hz (not_exists.1 h)]
    exact hz

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
