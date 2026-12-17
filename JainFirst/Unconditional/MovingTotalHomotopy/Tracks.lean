module
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! Uniform tracking on the two overlapping half strips of a long gluing. -/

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


def middle (l r : ℝ → ℝ) (R : ℝ) := (l R + r R) / 2

def Tracks (u v : C(Square,M)) (c : ℝ → C(Square,M)) (l r : ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
    (∀ s ≤ middle l r R + 1, ∀ t : CI,
      dist (c R (stripParameter s,t)) (u (stripParameter (s-l R),t)) < ε) ∧
    (∀ s ≥ middle l r R - 1, ∀ t : CI,
      dist (c R (stripParameter s,t)) (v (stripParameter (s-r R),t)) < ε)

theorem Tracks.close (h : Tracks u v c l r) {p : ℝ → C(Square,M)}
    (hp : Tendsto (fun R ↦ dist (p R) (c R)) atTop (𝓝 0)) :
    Tracks u v p l r := by
  intro ε he
  filter_upwards [h _ (half_pos he),hp.eventually (gt_mem_nhds (half_pos he))] with R hR hd
  have hh (q : Square) {y : M} (hy : dist (c R q) y < ε/2) :
      dist (p R q) y < ε := by
    refine lt_of_le_of_lt (dist_triangle _ (c R q) _) ?_
    exact (add_lt_add ((ContinuousMap.dist_apply_le_dist q).trans_lt hd) hy).trans_eq
      (add_halves ε)
  exact ⟨fun s hs t ↦ hh _ (hR.1 s hs t), fun s hs t ↦ hh _ (hR.2 s hs t)⟩

theorem middle_left (h : Tendsto (fun R ↦ r R - l R) atTop atTop) :
    Tendsto (fun R ↦ middle l r R - l R) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [h.eventually (eventually_ge_atTop (2*b))] with R hR
  unfold middle
  linarith

theorem middle_right (h : Tendsto (fun R ↦ r R - l R) atTop atTop) :
    Tendsto (fun R ↦ middle l r R - r R) atTop atBot := by
  refine tendsto_atBot.2 fun b ↦ ?_
  filter_upwards [h.eventually (eventually_ge_atTop (-2*b))] with R hR
  unfold middle
  linarith

theorem tracks_of_neck {g : C(CI,M)}
    (hg : ∀ t, u (chordFinish,t) = g t) (hg' : ∀ t, v (chordStart,t) = g t)
    (h : Tendsto (fun R ↦ r R - l R) atTop atTop)
    (he : ∀ᶠ R in atTop,
      (∀ s ≤ middle l r R - 1, ∀ t : CI,
        c R (stripParameter s,t) = u (stripParameter (s-l R),t)) ∧
      (∀ s ≥ middle l r R + 1, ∀ t : CI,
        c R (stripParameter s,t) = v (stripParameter (s-r R),t)))
    (hn : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ s ∈ Icc (middle l r R-1) (middle l r R+1),
      ∀ t : CI, dist (c R (stripParameter s,t)) (g t) < ε) :
    Tracks u v c l r := by
  intro ε hε
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.1 (tendstoUniformly_stripMap_atTop u) _ (half_pos hε))
  obtain ⟨b,hb⟩ := eventually_atBot.1
    (Metric.tendstoUniformly_iff.1 (tendstoUniformly_stripMap_atBot v) _ (half_pos hε))
  filter_upwards [he,hn _ (half_pos hε),(middle_left h).eventually (eventually_ge_atTop (a+1)),
    (middle_right h).eventually (eventually_le_atBot (b-1))] with R hR hN hL hU
  constructor
  · intro s hs t
    rcases le_or_gt s (middle l r R - 1) with h'|h'
    · simpa only [hR.1 s h' t,dist_self] using hε
    have hu := ha (s-l R) (by linarith) t
    rw [hg] at hu
    exact lt_of_le_of_lt (dist_triangle _ (g t) _)
      ((add_lt_add (hN s ⟨h'.le,hs⟩ t) hu).trans_eq (add_halves ε))
  intro s hs t
  rcases le_or_gt (middle l r R + 1) s with h'|h'
  · simpa only [hR.2 s h' t,dist_self] using hε
  have hv := hb (s-r R) (by linarith) t
  rw [hg'] at hv
  exact lt_of_le_of_lt (dist_triangle _ (g t) _)
    ((add_lt_add (hN s ⟨hs,h'.le⟩ t) hv).trans_eq (add_halves ε))

end JainFirst.Unconditional.MovingTotalHomotopy
