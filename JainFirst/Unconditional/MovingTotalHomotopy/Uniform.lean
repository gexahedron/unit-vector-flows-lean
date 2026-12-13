module
public import JainFirst.Unconditional.MovingTotalHomotopy.Tracks
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! Uniform control of a physical readout over compact reference data. -/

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


theorem compact_readout {X V Y : Type} [MetricSpace X] [NormedAddCommGroup V]
    [ProperSpace V] [MetricSpace Y] {K : Set X} (hK : IsCompact K)
    {p : X × V → Y} (h : Continuous p) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ z ∈ K, ∀ b : V, ‖b‖ < r → dist (p (z,b)) (p (z,0)) < ε := by
  have hc := (hK.prod (isCompact_closedBall (0 : V) 1)).uniformContinuousOn_of_continuous
    h.continuousOn
  obtain ⟨r,hr,hd⟩ := Metric.uniformContinuousOn_iff.1 hc ε hε
  refine ⟨min r 1,lt_min hr one_pos,fun z hz b hb ↦ ?_⟩
  have hm : b ∈ Metric.closedBall (0 : V) 1 :=
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact (lt_min_iff.mp hb).2.le)
  exact hd (z,b) ⟨hz,hm⟩ (z,0) ⟨hz,Metric.mem_closedBall_self zero_le_one⟩
    (by rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_zero_right]
        exact (lt_min_iff.mp hb).1)

theorem compact_bound {ε : ℝ} (hε : 0 < ε)
    (h : ∀ z ∈ closedStrip, dist (stripMap u z) (stripMap v z) < ε / 2) :
    dist u v < ε := by
  have hh (s : ℝ) (t : CI) :
      dist (u (stripParameter s,t)) (v (stripParameter s,t)) ≤ ε / 2 := by
    simpa only [stripMap,projIcc_of_mem zero_le_one t.property] using
      (h (s,t.val) t.property).le
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 ?_) (half_lt_self hε)
  rintro ⟨x,t⟩
  have atEnd {f : Filter ℝ} [NeBot f] {a : CI} (ha : Tendsto stripParameter f (𝓝 a)) :
      dist (u (a,t)) (v (a,t)) ≤ ε/2 := by
    have ht := ha.prodMk_nhds (tendsto_const_nhds (x := t))
    exact le_of_tendsto ((u.continuous.continuousAt.tendsto.comp ht).dist
      (v.continuous.continuousAt.tendsto.comp ht)) (Eventually.of_forall fun s ↦ hh s t)
  rcases chordInterval_cases x with rfl|rfl|⟨s,rfl⟩
  · exact atEnd stripParameter_tendsto_atBot
  · exact atEnd stripParameter_tendsto_atTop
  exact hh s t

end JainFirst.Unconditional.MovingTotalHomotopy
