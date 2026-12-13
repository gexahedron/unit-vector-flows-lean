module
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence
public import JainFirst.Unconditional.MovingTotalHomotopy.Tracks
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! A tracked pair gives both actual readings on every compact substrip. -/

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

theorem Tracks.readings (h : Tracks u v c l r)
    (hg : Tendsto (fun R ↦ r R - l R) atTop atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    CompactReading (c ∘ t) (l ∘ t) u ∧ CompactReading (c ∘ t) (r ∘ t) v := by
  constructor
  · intro K hK _
    obtain ⟨B,hB⟩ := (hK.image continuous_fst).bddAbove
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [ht.eventually (h _ hε),
      ht.eventually ((middle_left hg).eventually (eventually_ge_atTop B))] with n hn hb z hz
    have hz' : z.1 ≤ B := hB ⟨z,hz,rfl⟩
    have he := hn.1 (z.1+l (t n)) (by linarith) (chordParameter z.2)
    rw [add_sub_cancel_right,dist_comm] at he
    simpa only [stripMap,comp_apply,Prod.fst_add,Prod.snd_add,add_zero] using he
  intro K hK _
  obtain ⟨B,hB⟩ := (hK.image continuous_fst).bddBelow
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [ht.eventually (h _ hε),
    ht.eventually ((middle_right hg).eventually (eventually_le_atBot B))] with n hn hb z hz
  have hz' : B ≤ z.1 := hB ⟨z,hz,rfl⟩
  have he := hn.2 (z.1+r (t n)) (by linarith) (chordParameter z.2)
  rw [add_sub_cancel_right,dist_comm] at he
  simpa only [stripMap,comp_apply,Prod.fst_add,Prod.snd_add,add_zero] using he

theorem unique_reading {w : ℕ → C(Square,M)} {a : ℕ → ℝ}
    (hu : CompactReading w a u) (hv : CompactReading w a v) : u = v := by
  apply compactStripMap_ext
  intro x t
  have he := tendsto_nhds_unique
    (hu.tendsto_at (q := (x,t.val)) t.property) (hv.tendsto_at (q := (x,t.val)) t.property)
  simpa only [stripMap,projIcc_of_mem zero_le_one t.property] using he

end JainFirst.Unconditional.MovingTotalHomotopy
