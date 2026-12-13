module
public import JainFirst.Floer.StripParameterTopology
public import JainFirst.Topology.CutWeightedEnds
public import JainFirst.Analysis.CompactEscape

/-! A translated level close to a fixed compactified square has close endpoint paths. -/

@[expose] public noncomputable section

open Filter Function Set Topology TopologicalSpace

namespace JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Topology.ProperRay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {Z B R : Type} [TopologicalSpace Z] {A : Set Z}


open JainFirst.Floer
local notation "CI" => ChordInterval
local notation "Square" => CI × CI
variable {M : Type} [MetricSpace M]

theorem escaping_endpoints_close {w p : C(Square,M)} {u : ℕ → C(Square,M)}
    {s : ℕ → ℝ} (hs : Tendsto s atTop atBot ∨ Tendsto s atTop atTop)
    {ε : ℝ} (hd : ∀ᶠ n in atTop, dist (u n) p ≤ ε)
    (hu : ∀ x : ℝ, ∀ t : CI,
      Tendsto (fun n ↦ u n (stripParameter (x + s n), t)) atTop (𝓝 (w (stripParameter x,t)))) :
    ∀ t : CI, dist (w (chordStart,t)) (w (chordFinish,t)) ≤ ε+ε := by
  obtain ⟨e,he⟩ : ∃ e : CI, ∀ x : ℝ,
      Tendsto (fun n ↦ stripParameter (x + s n)) atTop (𝓝 e) := by
    rcases hs with hs|hs
    · exact ⟨chordStart,fun x ↦ stripParameter_tendsto_atBot.comp
        (tendsto_atBot_add_const_left _ x hs)⟩
    exact ⟨chordFinish,fun x ↦ stripParameter_tendsto_atTop.comp
      (tendsto_atTop_add_const_left _ x hs)⟩
  intro t
  have h (x : ℝ) : dist (w (stripParameter x,t)) (p (e,t)) ≤ ε := by
    have hp := (p.continuous.tendsto (e,t)).comp ((he x).prodMk_nhds tendsto_const_nhds)
    apply le_of_tendsto ((hu x t).dist hp)
    filter_upwards [hd] with n hn
    exact (ContinuousMap.dist_apply_le_dist (stripParameter (x+s n),t)).trans hn
  have h0 := (w.continuous.tendsto (chordStart,t)).comp
    (stripParameter_tendsto_atBot.prodMk_nhds tendsto_const_nhds)
  have h1 := (w.continuous.tendsto (chordFinish,t)).comp
    (stripParameter_tendsto_atTop.prodMk_nhds tendsto_const_nhds)
  refine (dist_triangle_right _ _ (p (e,t))).trans (add_le_add ?_ ?_)
  · exact le_of_tendsto (h0.dist tendsto_const_nhds) (Eventually.of_forall h)
  · exact le_of_tendsto (h1.dist tendsto_const_nhds) (Eventually.of_forall h)

theorem chord_gap {I : Type} [Finite I] (p : I → C(CI,M)) (hp : Injective p) :
    ∃ ε > (0 : ℝ), ∀ i j, (∀ t, dist (p i t) (p j t) ≤ ε+ε) → i = j := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, (∀ t, dist (p i t) (p j t) ≤ ε+ε) → i = j := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ ↦ hij
    obtain ⟨t,ht⟩ : ∃ t, p i t ≠ p j t := by
      by_contra! h
      exact hij (hp (ContinuousMap.ext h))
    have hpos := dist_pos.mpr ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hpos))] with ε hε he
    exact False.elim (by linarith [he t,show ε < dist (p i t) (p j t) / 2 from hε])
  obtain ⟨ε,hε,h⟩ := (h.and (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin)).exists
  exact ⟨ε,h,hε⟩

end JainFirst.Unconditional.MovingTotalHomotopy
