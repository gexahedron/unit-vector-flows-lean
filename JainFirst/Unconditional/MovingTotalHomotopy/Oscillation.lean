module
public import JainFirst.Unconditional.MovingTotalHomotopy.Tracks
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! The oscillation near a long gluing length tends to zero before any continuity of the correction is known. -/

@[expose] public noncomputable section

open Filter Function Set Topology

namespace JainFirst.Unconditional.MovingTotalHomotopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Native.BlockG2

local notation "CI" => ChordInterval
local notation "Square" => CI × CI
variable {M : Type} [MetricSpace M]
variable {u v : C(ChordInterval × ChordInterval,M)}
  {c : ℝ → C(ChordInterval × ChordInterval,M)} {l r : ℝ → ℝ}


theorem Tracks.oscillation (h : Tracks u v c l r) (hl : Continuous l) (hr : Continuous r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ S in 𝓝 R, dist (c S) (c R) ≤ ε := by
  let e := ε/3
  have he : 0 < e := by unfold e; positivity
  have hm : Continuous (middle l r) := (hl.add hr).div_const _
  have hs (x : C(Square,M)) (f : ℝ → ℝ) (hf : Continuous f) (R : ℝ) :
      ∀ᶠ S in 𝓝 R, dist (compactStripShift (-(f S)) x) (compactStripShift (-(f R)) x) < e :=
    Metric.tendsto_nhds.1
      ((continuous_compactStripShift.comp (hf.neg.prodMk (continuous_const (y := x)))).tendsto R) _ he
  have ev := h e he
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  filter_upwards [ev,eventually_gt_atTop N] with R hR hNR
  have hS := (lt_mem_nhds hNR).mono fun S (h : N < S) ↦ hN S h.le
  filter_upwards [hS,hs u l hl R,hs v r hr R,
    (hm.tendsto R).eventually (lt_mem_nhds (sub_one_lt (middle l r R))),
    (hm.tendsto R).eventually (gt_mem_nhds (lt_add_one (middle l r R)))] with S hS hu hv hlo hhi
  have fin (s : ℝ) (t : CI) :
      dist (c S (stripParameter s,t)) (c R (stripParameter s,t)) ≤ ε := by
    have comp (w : C(Square,M)) (a b : ℝ)
        (hw : dist (compactStripShift (-a) w) (compactStripShift (-b) w) < e)
        (h₁ : dist (c S (stripParameter s,t)) (w (stripParameter (s-a),t)) < e)
        (h₂ : dist (c R (stripParameter s,t)) (w (stripParameter (s-b),t)) < e) :
        dist (c S (stripParameter s,t)) (c R (stripParameter s,t)) ≤ ε := by
      have hh := (ContinuousMap.dist_apply_le_dist (stripParameter s,t)).trans_lt hw
      rw [compactStripShift_finite,compactStripShift_finite,← sub_eq_add_neg,← sub_eq_add_neg] at hh
      rw [dist_comm] at h₂
      refine (dist_triangle _ (w (stripParameter (s-a),t)) _).trans ?_
      refine (add_le_add le_rfl (dist_triangle _ (w (stripParameter (s-b),t)) _)).trans ?_
      linarith [show e = ε/3 from rfl]
    rcases le_total s (middle l r R) with h'|h'
    · exact comp u (l S) (l R) hu (hS.1 s (by linarith) t) (hR.1 s (by linarith) t)
    exact comp v (r S) (r R) hv (hS.2 s (by linarith) t) (hR.2 s (by linarith) t)
  refine (ContinuousMap.dist_le hε.le).2 ?_
  rintro ⟨q,t⟩
  have atEnd {f : Filter ℝ} [NeBot f] {a : CI} (ha : Tendsto stripParameter f (𝓝 a)) :
      dist (c S (a,t)) (c R (a,t)) ≤ ε := by
    have ht := ha.prodMk_nhds (tendsto_const_nhds (x := t))
    exact le_of_tendsto (((c S).continuous.continuousAt.tendsto.comp ht).dist
      ((c R).continuous.continuousAt.tendsto.comp ht)) (Eventually.of_forall fun s ↦ fin s t)
  rcases chordInterval_cases q with rfl|rfl|⟨s,rfl⟩
  · exact atEnd stripParameter_tendsto_atBot
  · exact atEnd stripParameter_tendsto_atTop
  exact fin s t

end JainFirst.Unconditional.MovingTotalHomotopy
