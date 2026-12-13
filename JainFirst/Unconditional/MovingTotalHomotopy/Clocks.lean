module
public import JainFirst.Unconditional.MovingTotalHomotopy.Tracks
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! Clamped translations give continuous clocks covering both full component squares. -/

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


def leftClock (m a : ℝ) : Path chordStart (stripParameter m) where
  toFun x := min (lengthShift a x) (stripParameter m)
  continuous_toFun := (continuous_lengthShift.comp
    (continuous_const.prodMk continuous_id)).min continuous_const
  source' := by
    rw [show lengthShift a 0 = chordStart from lengthShift_start a,min_eq_left (show chordStart ≤ stripParameter m from
      (stripParameter m).property.1)]
  target' := by
    rw [show lengthShift a 1 = chordFinish from lengthShift_finish a,min_eq_right (show stripParameter m ≤ chordFinish from
      (stripParameter m).property.2)]

def rightClock (m a : ℝ) : Path (stripParameter m) chordFinish where
  toFun x := max (lengthShift a x) (stripParameter m)
  continuous_toFun := (continuous_lengthShift.comp
    (continuous_const.prodMk continuous_id)).max continuous_const
  source' := by
    rw [show lengthShift a 0 = chordStart from lengthShift_start a,max_eq_right (show chordStart ≤ stripParameter m from
      (stripParameter m).property.1)]
  target' := by
    rw [show lengthShift a 1 = chordFinish from lengthShift_finish a,max_eq_left (show stripParameter m ≤ chordFinish from
      (stripParameter m).property.2)]

theorem Tracks.clocks (h : Tracks u v c l r)
    (hg : Tendsto (fun R ↦ r R - l R) atTop atTop)
    (ho : ∀ᶠ R in atTop, ∀ t, c R (chordStart,t) = u (chordStart,t))
    (hi : ∀ᶠ R in atTop, ∀ t, c R (chordFinish,t) = v (chordFinish,t))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop,
      (∀ s t, dist (c R (leftClock (middle l r R) (l R) s,t)) (u (s,t)) < ε) ∧
      (∀ s t, dist (c R (rightClock (middle l r R) (r R) s,t)) (v (s,t)) < ε) := by
  let e := ε/3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.1 (tendstoUniformly_stripMap_atTop u) _ he)
  obtain ⟨b,hb⟩ := eventually_atBot.1
    (Metric.tendstoUniformly_iff.1 (tendstoUniformly_stripMap_atBot v) _ he)
  filter_upwards [h e he,ho,hi,(middle_left hg).eventually (eventually_ge_atTop a),
    (middle_right hg).eventually (eventually_le_atBot b)] with R hR h₀ h₁ hL hU
  let m := middle l r R
  change a ≤ m-l R at hL
  change m-r R ≤ b at hU
  have bound {w x y z : M} (h₁ : dist w x < e) (h₂ : dist y x < e) (h₃ : dist y z < e) :
      dist w z < ε := by
    linarith [dist_triangle w x z,dist_triangle x y z,dist_comm x y,show e = ε/3 from rfl]
  constructor
  · intro s t
    have clamped {x : M} (hx : dist (u (chordFinish,t)) x < e) :
        dist (c R (stripParameter m,t)) x < ε :=
      bound (hR.1 m (le_add_of_nonneg_right zero_le_one) t) (ha _ hL t) hx
    rcases chordInterval_cases s with rfl|rfl|⟨z,rfl⟩
    · change dist (c R (leftClock m (l R) 0,t)) _ < _
      rw [Path.source,h₀,dist_self]
      exact hε
    · change dist (c R (leftClock m (l R) 1,t)) _ < _
      rw [Path.target]
      exact clamped (by simpa only [dist_self] using he)
    change dist (c R (min (lengthShift (l R) (stripParameter z)) (stripParameter m),t)) _ < _
    rw [lengthShift_stripParameter]
    rcases le_total (z+l R) m with hz|hz
    · rw [min_eq_left (stripParameter_strictMono.monotone hz)]
      have hh := hR.1 (z+l R) (hz.trans (le_add_of_nonneg_right zero_le_one)) t
      rw [add_sub_cancel_right] at hh
      exact hh.trans (by unfold e; linarith)
    rw [min_eq_right (stripParameter_strictMono.monotone hz)]
    exact clamped (ha z (by linarith) t)
  intro s t
  have clamped {x : M} (hx : dist (v (chordStart,t)) x < e) :
      dist (c R (stripParameter m,t)) x < ε :=
    bound (hR.2 m (sub_le_self _ zero_le_one) t) (hb _ hU t) hx
  rcases chordInterval_cases s with rfl|rfl|⟨z,rfl⟩
  · change dist (c R (rightClock m (r R) 0,t)) _ < _
    rw [Path.source]
    exact clamped (by simpa only [dist_self] using he)
  · change dist (c R (rightClock m (r R) 1,t)) _ < _
    rw [Path.target,h₁,dist_self]
    exact hε
  change dist (c R (max (lengthShift (r R) (stripParameter z)) (stripParameter m),t)) _ < _
  rw [lengthShift_stripParameter]
  rcases le_total m (z+r R) with hz|hz
  · rw [max_eq_left (stripParameter_strictMono.monotone hz)]
    have hh := hR.2 (z+r R) ((sub_le_self _ zero_le_one).trans hz) t
    rw [add_sub_cancel_right] at hh
    exact hh.trans (by unfold e; linarith)
  rw [max_eq_right (stripParameter_strictMono.monotone hz)]
  exact clamped (hb z (by linarith) t)

end JainFirst.Unconditional.MovingTotalHomotopy
