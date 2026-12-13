module
public import JainFirst.Unconditional.MovingTotalHomotopy.Rays
public import JainFirst.Unconditional.MovingTotalHomotopy.Germ
public import JainFirst.Topology.CutWeightedEnds
public import JainFirst.Analysis.CompactEscape

/-! A regular identity solution gives exactly one weighted half-line in the positive-time fibre. -/

@[expose] public noncomputable section

open Filter Function Set Topology TopologicalSpace

namespace JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Topology.ProperRay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {Z B R : Type} [TopologicalSpace Z] {A : Set Z}


open JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart

theorem stationary_ray {w : Z → R} (hw : IsLocallyConstant w)
    {τ : Z → ℝ} (hτ : Continuous τ) {z : Z} (hz : τ z = 0)
    (h : TimeGerm τ z) {B : Set Z} (hb : ∀ᶠ y in 𝓝 z, y ∈ B) :
    let X := {y | 0 < τ y ∧ y ∈ B}
    ∃ c : ℝ → Z, GoodTail X w (w z) c ∧ Tendsto c atTop (𝓝 z) ∧
      ∀ u : ℕ → X, Tendsto (fun n ↦ (u n).val) atTop (𝓝 z) →
        Hit c (fun n ↦ (u n).val) := by
  obtain ⟨γ,h0,hξ,hη⟩ := h
  let c (t : ℝ) := γ t⁻¹
  have hc : Tendsto c atTop (𝓝 z) := by
    rw [← h0]
    exact hξ.self_of_nhds.1.tendsto.comp tendsto_inv_atTop_zero
  refine ⟨c,?_,hc,?_⟩
  · filter_upwards [hc.eventually hb,hc.eventually ((IsLocallyConstant.iff_eventually_eq _).1 hw z),
        tendsto_inv_atTop_zero.eventually hξ,eventually_gt_atTop (0 : ℝ)] with t hB hW hg ht
    have hp : 0 < τ (c t) := hg.2.symm ▸ inv_pos.mpr ht
    exact ⟨⟨hp,hB⟩,hg.1.comp (continuousAt_id.inv₀ ht.ne'),hW⟩
  · intro u hu M
    have ht : Tendsto (fun n ↦ τ (u n).val) atTop (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa only [hz,comp_def] using (hτ.tendsto z).comp hu,
        Eventually.of_forall fun n ↦ (u n).property.1⟩
    filter_upwards [hu.eventually hη,(tendsto_inv_nhdsGT_zero.comp ht).eventually
      (eventually_ge_atTop M)] with n hn hm
    exact ⟨(τ (u n).val)⁻¹,hm,by simpa only [c,inv_inv] using hn⟩

theorem no_limit_at_missing_point [T2Space Z] {z : Z} (hz : z ∉ A)
    {c : ℝ → Z} (hc : Tendsto c atTop (𝓝 z)) : NoLimit A c := by
  intro t ht x hx h
  exact hz ((tendsto_nhds_unique h (hc.comp ht)) ▸ hx)

end JainFirst.Unconditional.MovingTotalHomotopy
