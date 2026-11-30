module

public import JainFirst.Floer.V4.PolygonCharts.AffineEndClipCompact
public import JainFirst.Floer.V4.PolygonCharts.PolygonSideSeparation
import all JainFirst.Floer.V4.PolygonCharts.AffineEndClip

/-! The fixed reference shortening preserves every literal labelled side.
An edge is followed at its original time while only the longitudinal length moves. -/

public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

private theorem mem_interior_endHalfStrip_of_deep {out : Bool} {cutoff : ℝ} (hcutoff : 0 ≤ cutoff)
    {p : ℝ × ℝ} (hTime : p.2 ∈ Ioo (0 : ℝ) 1) (hDeep : endLengthExceeds out cutoff p.1) :
    p ∈ interior (endHalfStrip out) := by
  cases out
  · change p ∈ interior (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
    rw [interior_prod_eq, interior_Ici, interior_Icc]
    exact ⟨hcutoff.trans_lt (show cutoff < p.1 from hDeep), hTime⟩
  · change p ∈ interior (Iic (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
    rw [interior_prod_eq, interior_Iic, interior_Icc]
    exact ⟨(show p.1 < -cutoff from hDeep).trans_le (neg_nonpos.mpr hcutoff), hTime⟩

/-- The clipped source maps each original open side to precisely the same labelled side. -/
theorem clippedSource_mapsTo_side {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) (j : Fin (n + 1)) :
    MapsTo (R.clippedSource cutoff) (d.side j) (d.side j) := by
  intro z hz
  have hzd : z ∈ d.surface ∩ discBoundary := by
    rw [← DiscBoundaryExpansion.originalSides_partition d]
    exact mem_iUnion.2 ⟨j, hz⟩
  by_cases h : ∃ i : Fin (n + 1), endLengthExceeds (decide (i = 0)) cutoff (R.chartCoordinate i z).1
  · obtain ⟨i, hi⟩ := h
    let p := R.chartCoordinate i z
    let out := decide (i = 0)
    let q := (collarLengthClip out cutoff p.1, p.2)
    let arc := (R.chart i).toFun
    have hpClosed : p ∈ closedStrip := R.chartCoordinate_mem_closedStrip i hzd.1
    have hp : p ∈ endHalfStrip out := endHalfStrip_of_endLengthExceeds hcutoff hpClosed hi
    have hq : q ∈ endHalfStrip out := clipped_mem_endHalfStrip hcutoff hpClosed hi
    have h₀ : arc p = z := R.chart_chartCoordinate i hzd.1
    have ht : p.2 = 0 ∨ p.2 = 1 := by
      by_contra hNot
      push Not at hNot
      have hInt := mem_interior_endHalfStrip_of_deep hcutoff
        ⟨lt_of_le_of_ne hpClosed.1 hNot.1.symm, lt_of_le_of_ne hpClosed.2 hNot.2⟩ hi
      have hDisc := (R.chart i).mapsTo_interior p hInt
      change arc p ∈ openDisc at hDisc
      rw [h₀] at hDisc
      exact (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hzd.2).ge) (mem_ball_zero_iff.1 hDisc)
    let γ (t : ℝ) : ℝ × ℝ := ((1 - t) * p.1 + t * q.1, p.2)
    have hγ : Continuous γ := by fun_prop
    have hMaps : MapsTo γ (Icc 0 1) (endHalfStrip out) := by
      intro t htI
      refine ⟨?_, hpClosed⟩
      cases hout : out
      · change 0 ≤ (1 - t) * p.1 + t * q.1
        have hP : 0 ≤ p.1 := by simpa [hout, endHalfStrip] using hp.1
        have hQ : 0 ≤ q.1 := by simpa [hout, endHalfStrip] using hq.1
        exact add_nonneg (mul_nonneg (sub_nonneg.2 htI.2) hP) (mul_nonneg htI.1 hQ)
      · change (1 - t) * p.1 + t * q.1 ≤ 0
        have hP : p.1 ≤ 0 := by simpa [hout, endHalfStrip] using hp.1
        have hQ : q.1 ≤ 0 := by simpa [hout, endHalfStrip] using hq.1
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 htI.2) hP)
          (mul_nonpos_of_nonneg_of_nonpos htI.1 hQ)
    let K := (arc ∘ γ) '' Icc (0 : ℝ) 1
    have hC : ContinuousOn (arc ∘ γ) (Icc 0 1) :=
      (R.chart i).smooth.continuousOn.comp hγ.continuousOn hMaps
    have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hC
    have hConn : IsPreconnected K := isPreconnected_Icc.image _ hC
    have hSub : K ⊆ d.surface ∩ discBoundary := by
      rintro _ ⟨t, htt, rfl⟩
      exact ⟨(R.chart i).mapsTo_surface (hMaps htt), (R.chart i).boundary _ (hMaps htt) ht⟩
    have hStart : z ∈ K := by
      refine ⟨0, by simp, ?_⟩
      have hγ₀ : γ 0 = p := by simp [γ]
      rw [Function.comp_apply, hγ₀, h₀]
    have hEnd : arc q ∈ K := by
      refine ⟨1, by simp, ?_⟩
      have hγ₁ : γ 1 = q := by simp [γ, q]
      rw [Function.comp_apply, hγ₁]
    rw [R.clippedSource_eq_chart cutoff hcutoff i hzd.1 hi]
    exact DiscBoundaryExpansion.compact_preconnected_subset_originalSide d hK hConn hSub
      ⟨z, hStart, hz⟩ hEnd
  · rw [R.clippedSource_eq_self_of_no_deep cutoff hzd.1 (not_exists.1 h)]
    exact hz

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
