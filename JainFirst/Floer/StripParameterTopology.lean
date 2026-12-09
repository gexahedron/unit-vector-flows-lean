module

public import JainFirst.Floer.StripDomain
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Native strip compactification topology, independent of Floer analysis. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Floer

private theorem length_ratio_tendsto_one :
    Tendsto (fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2)) atTop (𝓝 1) := by
  have hden : Tendsto (fun s : ℝ ↦ 1 + s ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hinv : Tendsto (fun s : ℝ ↦ 1 / (1 + s ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hroot : Tendsto (fun s : ℝ ↦ Real.sqrt (1 - 1 / (1 + s ^ 2)))
      atTop (𝓝 1) := by
    simpa using (hinv.const_sub (1 : ℝ)).sqrt
  apply hroot.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hdenne : 1 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
  rw [show 1 - 1 / (1 + s ^ 2) = s ^ 2 / (1 + s ^ 2) by
    field_simp [hdenne]
    ring, Real.sqrt_div (sq_nonneg s), Real.sqrt_sq_eq_abs, abs_of_pos hs]

/-- The native compactifying length parameter tends to the input edge. -/
theorem stripParameter_tendsto_atTop : Tendsto stripParameter atTop (𝓝 chordFinish) := by
  apply tendsto_subtype_rng.2
  change Tendsto (fun s : ℝ ↦ (1 + s / Real.sqrt (1 + s ^ 2)) / 2) atTop (𝓝 1)
  simpa using (length_ratio_tendsto_one.const_add 1).div_const 2

/-- The native compactifying length parameter tends to the output edge. -/
theorem stripParameter_tendsto_atBot : Tendsto stripParameter atBot (𝓝 chordStart) := by
  have hr := (tendsto_subtype_rng.1 stripParameter_tendsto_atTop).comp
    tendsto_neg_atBot_atTop
  have h : Tendsto (fun s : ℝ ↦ 1 - (stripParameter (-s) : ℝ)) atBot (𝓝 0) := by
    simpa using hr.const_sub (1 : ℝ)
  apply tendsto_subtype_rng.2
  exact h.congr fun s ↦ by
    dsimp only [stripParameter]
    rw [neg_sq]
    ring

theorem continuous_stripParameter : Continuous stripParameter := by
  apply Continuous.subtype_mk
  change Continuous (fun s : ℝ ↦ (1 + s / Real.sqrt (1 + s ^ 2)) / 2)
  exact (continuous_const.add (continuous_id.div
    (continuous_const.add (continuous_id.pow 2)).sqrt
    (fun s ↦ ne_of_gt (Real.sqrt_pos.2
      (show 0 < 1 + s ^ 2 by positivity))))).div_const 2

theorem tendstoUniformly_stripMap_atTop {M : Type*} [MetricSpace M]
    (u : C(ChordInterval × ChordInterval, M)) :
    TendstoUniformly (fun s (t : ChordInterval) ↦ u (stripParameter s, t))
      (fun t ↦ u (chordFinish, t)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous u.continuous) ε hε
  filter_upwards [Metric.tendsto_nhds.mp stripParameter_tendsto_atTop δ hδ] with s hs t
  apply hd
  simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist _ _), dist_comm]
    using hs

theorem tendstoUniformly_stripMap_atBot {M : Type*} [MetricSpace M]
    (u : C(ChordInterval × ChordInterval, M)) :
    TendstoUniformly (fun s (t : ChordInterval) ↦ u (stripParameter s, t))
      (fun t ↦ u (chordStart, t)) atBot := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous u.continuous) ε hε
  filter_upwards [Metric.tendsto_nhds.mp stripParameter_tendsto_atBot δ hδ] with s hs t
  apply hd
  simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist _ _), dist_comm]
    using hs

end JainFirst.Floer
