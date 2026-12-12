module

public import JainFirst.Floer.SpliceDistance
public import JainFirst.Floer.CompactStripShift
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of two profiles on a common sequence

The cuts may differ. Even beyond the other cut, far enough from the
other centre the estimate extends across the gap by matching the full
chord. This gives limits along moving test points for either profile.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace JainFirst.Floer.Splice

set_option autoImplicit false
set_option maxHeartbeats 850000

local notation "T" => ChordInterval
local notation "Sq" => T × T

variable {M : Type} [MetricSpace M]

/-- These are exactly the simultaneous estimates from `half_strip_limits`.
Both profiles are defined on the original compact squares. -/
structure Description (g : ℕ → ℝ → T → M) (u v : C(Sq, M)) (a b m : ℕ → ℝ) : Prop where
  joint : ∀ t, u (chordFinish, t) = v (chordStart, t)
  leftGap : Tendsto (fun n ↦ m n - a n) atTop atTop
  rightGap : Tendsto (fun n ↦ b n - m n) atTop atTop
  errors : ∀ ε > 0, ∀ᶠ n in atTop,
    (∀ s ≤ m n, ∀ t, dist (g n s t) (profile u (a n) s t) < ε) ∧
    (∀ s ≥ m n, ∀ t, dist (g n s t) (profile v (b n) s t) < ε)

/-- Nonstationarity is detected at a single time on the strip. -/
def Varies (u : C(Sq, M)) : Prop :=
  ∃ (s s' : ℝ) (t : T), u (stripParameter s, t) ≠ u (stripParameter s', t)

namespace Description

variable {g : ℕ → ℝ → T → M} {u v U V : C(Sq, M)} {a b m A B k : ℕ → ℝ}

private theorem gap (h : Description g u v a b m) :
    Tendsto (fun n ↦ b n - a n) atTop atTop := by
  apply tendsto_atTop.2
  intro L
  filter_upwards [tendsto_atTop.1 h.leftGap L, tendsto_atTop.1 h.rightGap 0] with n hl hr
  linarith

private theorem left_far (h : Description g u v a b m) (q : ℕ → ℝ)
    (hq : Tendsto (fun n ↦ b n - q n) atTop atTop) (t : T) :
    ∀ ε > 0, ∀ᶠ n in atTop, dist (g n (q n) t) (profile u (a n) (q n) t) < ε := by
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨L, hl⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atTop u) _ he)
  obtain ⟨R, hr⟩ := eventually_atBot.1
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atBot v) _ he)
  filter_upwards [h.errors _ he, tendsto_atTop.1 h.leftGap L,
    tendsto_atTop.1 hq (-R)] with n en hn hn'
  rcases le_total (q n) (m n) with hs | hs
  · exact (en.1 _ hs t).trans (by linarith)
  have hu := hl (q n - a n) (by linarith) t
  have hv := hr (q n - b n) (by linarith) t
  rw [h.joint] at hu
  rw [dist_comm] at hv
  have hd := (dist_triangle _ _ _).trans_lt (add_lt_add hv hu)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (en.2 _ hs t) hd).trans_eq (by ring))

private theorem right_far (h : Description g u v a b m) (q : ℕ → ℝ)
    (hq : Tendsto (fun n ↦ q n - a n) atTop atTop) (t : T) :
    ∀ ε > 0, ∀ᶠ n in atTop, dist (g n (q n) t) (profile v (b n) (q n) t) < ε := by
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨L, hl⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atTop u) _ he)
  obtain ⟨R, hr⟩ := eventually_atBot.1
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atBot v) _ he)
  filter_upwards [h.errors _ he, tendsto_atTop.1 h.rightGap (-R),
    tendsto_atTop.1 hq L] with n en hn hn'
  rcases le_total (m n) (q n) with hs | hs
  · exact (en.2 _ hs t).trans (by linarith)
  have hu := hl (q n - a n) hn' t
  have hv := hr (q n - b n) (by linarith) t
  rw [h.joint, dist_comm] at hu
  have hd := (dist_triangle _ _ _).trans_lt (add_lt_add hu hv)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (en.1 _ hs t) hd).trans_eq (by ring))

private def Align (u U : C(Sq, M)) (d : ℕ → ℝ) : Prop :=
  ∀ s t, Tendsto (fun n ↦ U (stripParameter (s + d n), t))
    atTop (𝓝 (u (stripParameter s, t)))

private theorem compare_left (h : Description g u v a b m)
    (H : Description g U V A B k) (hg : Tendsto (fun n ↦ B n - a n) atTop atTop) :
    Align u U (fun n ↦ a n - A n) := by
  intro s t
  let q (n : ℕ) := s + a n
  have far {y : ℕ → ℝ} (hy : Tendsto (fun n ↦ y n - a n) atTop atTop) :
      Tendsto (fun n ↦ y n - q n) atTop atTop := by
    refine (tendsto_atTop_add_const_right _ (-s) hy).congr (fun n ↦ ?_)
    dsimp only [q]
    ring
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.left_far q (far h.gap) t _ (half_pos hε),
    H.left_far q (far hg) t _ (half_pos hε)] with n hx hy
  rw [dist_comm] at hy
  have he := (dist_triangle _ _ _).trans_lt ((add_lt_add hy hx).trans_eq (add_halves ε))
  simpa only [profile, q, add_sub_cancel_right, ← add_sub_assoc] using he

private theorem compare_right (h : Description g u v a b m)
    (H : Description g U V A B k) (hg : Tendsto (fun n ↦ b n - A n) atTop atTop) :
    Align v V (fun n ↦ b n - B n) := by
  intro s t
  let q (n : ℕ) := s + b n
  have far {x : ℕ → ℝ} (hx : Tendsto (fun n ↦ b n - x n) atTop atTop) :
      Tendsto (fun n ↦ q n - x n) atTop atTop := by
    refine (tendsto_atTop_add_const_left _ s hx).congr (fun n ↦ ?_)
    dsimp only [q]
    ring
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.right_far q (far h.gap) t _ (half_pos hε),
    H.right_far q (far hg) t _ (half_pos hε)] with n hx hy
  rw [dist_comm] at hy
  have he := (dist_triangle _ _ _).trans_lt ((add_lt_add hy hx).trans_eq (add_halves ε))
  simpa only [profile, q, add_sub_cancel_right, ← add_sub_assoc] using he

private theorem align_fixed {d : ℕ → ℝ} (h : Align u U (fun n ↦ d n - d n)) : u = U := by
  apply compactStripMap_ext
  intro s t
  have ht := h s t
  simp only [sub_self, add_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private theorem probe (hu : Varies u) (c : T → M) :
    ∃ (s : ℝ) (t : T), u (stripParameter s, t) ≠ c t := by
  by_contra! h
  obtain ⟨s, r, t, hne⟩ := hu
  exact hne ((h s t).trans (h r t).symm)

private theorem align_bounds {d : ℕ → ℝ} (hu : Varies u) (h : Align u U d) :
    ∃ L R : ℝ, ∀ᶠ n in atTop, d n ∈ Icc L R := by
  have above : ∃ R : ℝ, ∀ᶠ n in atTop, d n ≤ R := by
    obtain ⟨s, t, hne⟩ := probe hu (fun t ↦ U (chordFinish, t))
    obtain ⟨P, Q, hP, hQ, hx, hy, hd⟩ := t2_separation hne
    have he : Tendsto (fun z ↦ U (stripParameter z, t)) atTop
        (𝓝 (U (chordFinish, t))) :=
      (U.continuous.tendsto _).comp
        (stripParameter_tendsto_atTop.prodMk_nhds tendsto_const_nhds)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (he.eventually (hQ.eventually_mem hy))
    refine ⟨R - s, ?_⟩
    filter_upwards [(h s t).eventually (hP.eventually_mem hx)] with n hn
    by_contra! hh
    exact Set.disjoint_left.mp hd hn (hR (s + d n) (by linarith))
  have below : ∃ L : ℝ, ∀ᶠ n in atTop, L ≤ d n := by
    obtain ⟨s, t, hne⟩ := probe hu (fun t ↦ U (chordStart, t))
    obtain ⟨P, Q, hP, hQ, hx, hy, hd⟩ := t2_separation hne
    have he : Tendsto (fun z ↦ U (stripParameter z, t)) atBot
        (𝓝 (U (chordStart, t))) :=
      (U.continuous.tendsto _).comp
        (stripParameter_tendsto_atBot.prodMk_nhds tendsto_const_nhds)
    obtain ⟨L, hL⟩ := eventually_atBot.1 (he.eventually (hQ.eventually_mem hy))
    refine ⟨L - s, ?_⟩
    filter_upwards [(h s t).eventually (hP.eventually_mem hx)] with n hn
    by_contra! hh
    exact Set.disjoint_left.mp hd hn (hL (s + d n) (by linarith))
  obtain ⟨L, hL⟩ := below
  obtain ⟨R, hR⟩ := above
  exact ⟨L, R, hL.and hR⟩

private theorem align_free {d : ℕ → ℝ} (hu : Varies u) (h : Align u U d) :
    ∃ r : ℝ, u = compactStripShift r U := by
  obtain ⟨L, R, hd⟩ := align_bounds hu h
  obtain ⟨r, _, σ, hσ, hs⟩ := isCompact_Icc.tendsto_subseq' hd.frequently
  refine ⟨r, compactStripMap_ext fun s t ↦ ?_⟩
  rw [compactStripShift_finite]
  have hc : Continuous (fun z : ℝ ↦ U (stripParameter (s + z), t)) :=
    U.continuous.comp ((continuous_stripParameter.comp
      (continuous_const.add continuous_id)).prodMk continuous_const)
  exact tendsto_nhds_unique ((h s t).comp hσ.tendsto_atTop) ((hc.tendsto r).comp hs)

/-- A composition has two prescribed centres. The cuts need not coincide. -/
theorem prescribed (h : Description g u v a b m) (H : Description g U V a b k) :
    u = U ∧ v = V :=
  ⟨align_fixed (compare_left h H h.gap), align_fixed (compare_right h H h.gap)⟩

/-- Only the autonomous right profile can be translated. -/
theorem free_right (h : Description g u v a b m) (H : Description g U V a B k)
    (hv : Varies v) : u = U ∧ ∃ r : ℝ, v = compactStripShift r V :=
  ⟨align_fixed (compare_left h H H.gap), align_free hv (compare_right h H h.gap)⟩

/-- Only the autonomous left profile can be translated. -/
theorem free_left (h : Description g u v a b m) (H : Description g U V A b k)
    (hu : Varies u) : (∃ r : ℝ, u = compactStripShift r U) ∧ v = V :=
  ⟨align_free hu (compare_left h H h.gap), align_fixed (compare_right h H H.gap)⟩

/-- An escaping component cannot be read on opposite sides of the
same prescribed centre in two descriptions. -/
theorem opposite (h : Description g u v a b m) (H : Description g U V A a k)
    (hv : Varies v) : False := by
  have hg : Tendsto (fun n ↦ b n - A n) atTop atTop := by
    apply tendsto_atTop.2
    intro L
    filter_upwards [tendsto_atTop.1 h.gap L, tendsto_atTop.1 H.gap 0] with n hl hr
    linarith
  obtain ⟨_, R, hd⟩ := align_bounds hv (compare_right h H hg)
  obtain ⟨_, hx, hy⟩ := (hd.and (h.gap.eventually (eventually_gt_atTop R))).exists
  exact (not_lt.mpr hx.2) hy

end Description

end JainFirst.Floer.Splice
