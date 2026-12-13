module
public import JainFirst.Unconditional.MovingTotalHomotopy.Continuous
public import JainFirst.Unconditional.MovingTotalHomotopy.Follows
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! Limits along a converging sequence of neck lengths inherit both compact readings. -/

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


open JainFirst.Unconditional.ContinuationLimitUniqueness

variable {Z : Type} [TopologicalSpace Z] {A : Set Z} {τ : Z → ℝ}
  {p : Z → C(ChordInterval × ChordInterval,M)} {g : ℝ → Z}

def Approaches (g : ℝ → Z) (R : ℝ) (z : Z) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 R) ∧ Tendsto (g ∘ t) atTop (𝓝 z)

def UniqueCluster (A : Set Z) (g : ℝ → Z) : Prop :=
  ∀ᶠ R in atTop, ∀ z ∈ A, Approaches g R z → z = g R

theorem unique_cluster_of_sequences
    (h : ∀ (R : ℕ → ℝ), Tendsto R atTop atTop → ∀ z : ℕ → Z, (∀ n, z n ∈ A) →
      (∀ n, Approaches g (R n) (z n)) → ∀ᶠ n in atTop, z n = g (R n)) :
    UniqueCluster A g := by
  rw [UniqueCluster,eventually_atTop]
  by_contra hn
  push Not at hn
  choose R hR z hz ha hne using fun n : ℕ ↦ hn n
  have ht := tendsto_atTop_mono hR tendsto_natCast_atTop_atTop
  obtain ⟨n,he⟩ := (h R ht z hz ha).exists
  exact hne n he

theorem approach_time {a : ℝ} (hτ : Continuous τ) (ht : Tendsto (τ ∘ g) atTop (𝓝 a))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {z : ℕ → Z}
    (ha : ∀ n, Approaches g (R n) (z n)) :
    Tendsto (τ ∘ z) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have h := (Metric.tendsto_nhds.1 ht (ε/2) (half_pos hε)).mono fun _ hv ↦ hv.le
  filter_upwards [hR.eventually (eventually_around h)] with n hn
  obtain ⟨t,htt,hz⟩ := ha n
  exact (le_of_tendsto (((hτ.tendsto _).comp hz).dist tendsto_const_nhds)
    (htt.eventually hn)).trans_lt (half_lt_self hε)

theorem approach_distance {b : Bool} (hp : Continuous p) (h : Follows (p ∘ g) b u v)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {z : ℕ → Z}
    (ha : ∀ n, Approaches g (R n) (z n)) :
    Tendsto (fun n ↦ dist (p (z n)) (p (g (R n)))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hosc : ∀ᶠ R in atTop, ∀ᶠ S in 𝓝 R, dist (p (g S)) (p (g R)) ≤ ε/2 := by
    cases b
    · change Tracks v u (p ∘ g) (fun x ↦ -x) (fun _ ↦ 0) at h
      exact h.oscillation continuous_id.neg continuous_const (half_pos hε)
    change Tracks u v (p ∘ g) (fun _ ↦ 0) id at h
    exact h.oscillation continuous_const continuous_id (half_pos hε)
  filter_upwards [hR.eventually hosc] with n hn
  obtain ⟨t,htt,hz⟩ := ha n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact (le_of_tendsto (((hp.tendsto _).comp hz).dist tendsto_const_nhds)
    (htt.eventually hn)).trans_lt (half_lt_self hε)

theorem close_reading {f k : ℕ → C(Square,M)} {a : ℕ → ℝ}
    (h : CompactReading f a u) (hd : Tendsto (fun n ↦ dist (k n) (f n)) atTop (𝓝 0)) :
    CompactReading k a u := by
  intro K hK hs
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [hd.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendstoUniformlyOn_iff.1 (h K hK hs) _ (half_pos hε)] with n hn hv z hz
  have hh : dist (stripMap (f n) (z+(a n,0))) (stripMap (k n) (z+(a n,0))) < ε/2 := by
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt hn
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hv z hz) hh).trans_eq (add_halves ε))

end JainFirst.Unconditional.MovingTotalHomotopy
