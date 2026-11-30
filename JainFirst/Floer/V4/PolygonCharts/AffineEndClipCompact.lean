module

public import JainFirst.Floer.V4.PolygonCharts.AffineEndClip
public import JainFirst.Floer.StripLikeEndShortening
import all JainFirst.Floer.StripLikeEndShortening

/-! The actual clipped source takes values in a compact set of the original
punctured surface. No added boundary point is visited in the contraction. -/

public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

private def clipWindow (out : Bool) (cutoff : ℝ) : Set (ℝ × ℝ) :=
  (if out then Icc (-(cutoff + 1)) (-cutoff) else Icc cutoff (cutoff + 1)) ×ˢ Icc 0 1

private theorem isCompact_clipWindow (out : Bool) (cutoff : ℝ) :
    IsCompact (clipWindow out cutoff) := by
  cases out <;> exact isCompact_Icc.prod isCompact_Icc

private theorem clipWindow_subset_endHalfStrip (out : Bool) {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) :
    clipWindow out cutoff ⊆ endHalfStrip out := by
  intro p hp
  cases out
  · exact ⟨hcutoff.trans hp.1.1, hp.2⟩
  · exact ⟨hp.1.2.trans (neg_nonpos.mpr hcutoff), hp.2⟩

private theorem clipped_mem_clipWindow {out : Bool} {cutoff : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) (hdeep : endLengthExceeds out cutoff p.1) :
    (collarLengthClip out cutoff p.1, p.2) ∈ clipWindow out cutoff := by
  cases out
  · exact ⟨collarLengthClip_bounds (out := false) (le_of_lt hdeep), hp⟩
  · exact ⟨collarLengthClip_bounds (out := true) (le_of_lt hdeep), hp⟩

private theorem shortened_mem_exceeds {out : Bool} {cutoff : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip out) :
    endLengthExceeds out cutoff (StripLikeEnd.shortenParameter out (cutoff + 1) q).1 := by
  cases out
  · change cutoff < q.1 + (cutoff + 1)
    linarith [show 0 ≤ q.1 from hq.1]
  · change q.1 + -(cutoff + 1) < -cutoff
    linarith [show q.1 ≤ 0 from hq.1]

/-- Compactness of the actual clipped image in the original punctured surface.
The middle is the disc minus genuine puncture neighborhoods, and each moved
point lands in a fixed closed rectangle of its own original collar. -/
theorem exists_compact_clippedSource {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ d.surface ∧ MapsTo (R.clippedSource cutoff) d.surface K := by
  let a (i : Fin (n + 1)) := (R.chart i).shorten (cutoff + 1) (by positivity)
  have hBall (i : Fin (n + 1)) : ∃ r : ℝ, 0 < r ∧
      ball (d.puncture i) r ∩ d.surface ⊆ (a i).toFun '' endHalfStrip (decide (i = 0)) :=
    Metric.mem_nhdsWithin_iff.1 (a i).neighborhood
  choose r hR htail using hBall
  let K₀ := closedDisc \ ⋃ i, ball (d.puncture i) (r i)
  let K₁ (i : Fin (n + 1)) := (R.chart i).toFun '' clipWindow (decide (i = 0)) cutoff
  have hK₀ : IsCompact K₀ := (isCompact_closedBall _ _).diff (isOpen_iUnion (fun _ ↦ isOpen_ball))
  have hK₁ (i : Fin (n + 1)) : IsCompact (K₁ i) :=
    (isCompact_clipWindow _ _).image_of_continuousOn ((R.chart i).smooth.continuousOn.mono
      (clipWindow_subset_endHalfStrip _ hcutoff))
  have hK₀s : K₀ ⊆ d.surface := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    rintro ⟨i, rfl⟩
    exact hz.2 (mem_iUnion.2 ⟨i, mem_ball_self (hR i)⟩)
  have hK₁s (i : Fin (n + 1)) : K₁ i ⊆ d.surface :=
    (image_mono (clipWindow_subset_endHalfStrip _ hcutoff)).trans (R.chart i).mapsTo_surface.image_subset
  refine ⟨K₀ ∪ ⋃ i, K₁ i, hK₀.union (isCompact_iUnion hK₁), union_subset hK₀s (iUnion_subset hK₁s), ?_⟩
  intro z hz
  by_cases h : ∃ i : Fin (n + 1), endLengthExceeds (decide (i = 0)) cutoff (R.chartCoordinate i z).1
  · obtain ⟨i, hi⟩ := h
    right
    apply mem_iUnion.2
    rw [R.clippedSource_eq_chart cutoff hcutoff i hz hi]
    exact ⟨i, mem_image_of_mem _ (clipped_mem_clipWindow (R.chartCoordinate_mem_closedStrip i hz) hi)⟩
  · have hn := not_exists.1 h
    rw [R.clippedSource_eq_self_of_no_deep cutoff hz hn]
    left
    refine ⟨hz.1, ?_⟩
    rintro hBall
    obtain ⟨i, hi⟩ := mem_iUnion.1 hBall
    obtain ⟨p, hp, hEq⟩ := htail i ⟨hi, hz⟩
    let q := StripLikeEnd.shortenParameter (decide (i = 0)) (cutoff + 1) p
    have hq : q ∈ endHalfStrip (decide (i = 0)) :=
      StripLikeEnd.shortenParameter_mapsTo _ (by positivity : 0 ≤ cutoff + 1) hp
    have he : (R.chart i).toFun q = z := hEq
    have hcoord : R.chartCoordinate i z = q := by rw [← he, R.chartCoordinate_chart i hq.2]
    apply hn i
    rw [hcoord]
    exact shortened_mem_exceeds (cutoff := cutoff) hp

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
