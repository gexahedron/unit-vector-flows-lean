module

public import JainFirst.Floer.V4.PolygonCharts.AffineEndClip
public import JainFirst.Floer.PolygonFilling

/-! A fixed reference solution and its clipped source pullback are uniformly
close once the clipping starts far enough along all the actual chord ends. -/

public noncomputable section

open Filter Function Metric Set
open scoped BigOperators Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- Clipping can keep a map within any prescribed distance of itself. The
only input on the map is its actual uniform timewise limit on every collar. -/
theorem exists_clippedSource_close {M : Type*} [MetricSpace M]
    (u : ℂ → M) (ends : Fin (n + 1) → C(ChordInterval, M))
    (hEnd : ∀ i, TendstoUniformlyOn
      (fun s (t : ChordInterval) ↦ u ((R.chart i).toFun (s, t)))
      (ends i) (endFilter (decide (i = 0))) univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ cutoff : ℝ, 0 ≤ cutoff ∧ ∀ z ∈ d.surface,
      dist (u (R.clippedSource cutoff z)) (u z) < ε := by
  have hone (i : Fin (n + 1)) : ∃ r : ℝ, 0 ≤ r ∧
      ∀ s : ℝ, (if decide (i = 0) then s ≤ -r else r ≤ s) →
        ∀ t : ChordInterval, dist (ends i t) (u ((R.chart i).toFun (s, t))) < ε / 2 := by
    have hf := Metric.tendstoUniformlyOn_iff.1 (hEnd i) (ε / 2) (by positivity)
    by_cases hi : i = 0
    · subst i
      simp only [decide_true, ite_true]
      have hf' : ∀ᶠ s in atBot, ∀ t : ChordInterval,
          dist (ends 0 t) (u ((R.chart 0).toFun (s, t))) < ε / 2 := by
        simpa only [endFilter, decide_true, ite_true, mem_univ, true_implies] using hf
      obtain ⟨s, hs⟩ := eventually_atBot.1 hf'
      refine ⟨max 0 (-s), le_max_left _ _, fun l hl ↦ hs l ?_⟩
      linarith only [hl, le_max_right (0 : ℝ) (-s)]
    · simp only [hi, decide_false, Bool.false_eq_true, ite_false]
      have hf' : ∀ᶠ s in atTop, ∀ t : ChordInterval,
          dist (ends i t) (u ((R.chart i).toFun (s, t))) < ε / 2 := by
        simpa only [endFilter, hi, decide_false, Bool.false_eq_true, ite_false, mem_univ, true_implies] using hf
      obtain ⟨s, hs⟩ := eventually_atTop.1 hf'
      exact ⟨max 0 s, le_max_left _ _, fun l hl ↦ hs l ((le_max_right _ _).trans hl)⟩
  choose r hr hnear using hone
  let cutoff := ∑ i, r i
  have hc : 0 ≤ cutoff := Finset.sum_nonneg fun i _ ↦ hr i
  have hcut (i : Fin (n + 1)) : r i ≤ cutoff :=
    Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i)
  refine ⟨cutoff, hc, fun z hz ↦ ?_⟩
  by_cases h : ∃ i : Fin (n + 1), endLengthExceeds (decide (i = 0)) cutoff (R.chartCoordinate i z).1
  · obtain ⟨i, hi⟩ := h
    let p := R.chartCoordinate i z
    let t : ChordInterval := ⟨p.2, R.chartCoordinate_mem_closedStrip i hz⟩
    let l := collarLengthClip (decide (i = 0)) cutoff p.1
    have hDepth : if decide (i = 0) then p.1 ≤ -cutoff else cutoff ≤ p.1 := by
      cases hout : decide (i = 0)
      · exact le_of_lt (show cutoff < p.1 from by simpa [p, endLengthExceeds, hout] using hi)
      · exact le_of_lt (show p.1 < -cutoff from by simpa [p, endLengthExceeds, hout] using hi)
    have hClipped : if decide (i = 0) then l ≤ -cutoff else cutoff ≤ l := by
      have hb := collarLengthClip_bounds hDepth
      cases hout : decide (i = 0)
      · exact (show cutoff ≤ l ∧ l ≤ cutoff + 1 from by simpa [l, hout] using hb).1
      · exact (show -(cutoff + 1) ≤ l ∧ l ≤ -cutoff from by simpa [l, hout] using hb).2
    have hcompare (s : ℝ) (hs : if decide (i = 0) then s ≤ -cutoff else cutoff ≤ s) :
        if decide (i = 0) then s ≤ -(r i) else r i ≤ s := by
      cases hout : decide (i = 0)
      · exact (hcut i).trans (by simpa [hout] using hs)
      · exact (by simpa [hout] using hs : s ≤ -cutoff).trans (neg_le_neg (hcut i))
    have hz' : (R.chart i).toFun (p.1, t) = z := by
      change (R.chart i).toFun p = z
      exact R.chart_chartCoordinate i hz
    have hcz : R.clippedSource cutoff z = (R.chart i).toFun (l, t) :=
      R.clippedSource_eq_chart cutoff hc i hz hi
    rw [hcz, ← hz']
    exact (dist_triangle _ (ends i t) _).trans_lt (by
      have h₁ := hnear i l (hcompare l hClipped) t
      have h₂ := hnear i p.1 (hcompare p.1 hDepth) t
      rw [dist_comm] at h₁
      linarith)
  · rw [R.clippedSource_eq_self_of_no_deep cutoff hz (not_exists.1 h), dist_self]
    exact hε

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
