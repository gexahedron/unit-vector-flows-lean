module
public import JainFirst.Unconditional.MovingTotalHomotopy.Inspect
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! Translate only the escaping level to use the chosen representative of its orbit. -/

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

theorem recenter_reading {w : ℕ → C(Square,M)} {a : ℕ → ℝ}
    (hu : CompactReading w a u) {b : ℝ}
    (hb : ∀ s t, v (stripParameter s,t) = u (stripParameter (s+b),t)) :
    CompactReading w (fun n ↦ a n + b) v := by
  intro K hK hs
  let f : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1+b,z.2)
  have hc : Continuous f := (continuous_fst.add continuous_const).prodMk continuous_snd
  have hsub : f '' K ⊆ closedStrip := by
    rintro _ ⟨z,hz,rfl⟩
    exact hs (a := z) hz
  have hh := Metric.tendstoUniformlyOn_iff.mp (hu (f '' K) (hK.image hc) hsub)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [hh ε hε] with n hn z hz
  have he := hn (f z) (mem_image_of_mem f hz)
  simpa only [f,stripMap,Prod.fst_add,Prod.snd_add,add_zero,hb,
    show z.1 + (a n+b) = z.1+b+a n by ring] using he

def BetweenPaths (F : Set C(CI,M)) (w : ℕ → ℝ → C(CI,M)) (a : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
    B ≤ |s| → B ≤ |s-a n| → ∃ p ∈ F, dist (w n s) p < ε

theorem BetweenPaths.shift {F : Set C(CI,M)} {w : ℕ → ℝ → C(CI,M)} {a : ℕ → ℝ}
    (h : BetweenPaths F w a) (b : ℝ) : BetweenPaths F w (fun n ↦ a n + b) := by
  intro ε hε
  obtain ⟨B,hB⟩ := h ε hε
  refine ⟨B+|b|,?_⟩
  filter_upwards [hB] with n hn s hs hd
  refine hn s ((le_add_of_nonneg_right (abs_nonneg b)).trans hs) ?_
  have h₀ := abs_sub (s-a n) b
  rw [sub_sub] at h₀
  exact le_of_add_le_add_right (hd.trans h₀)

end JainFirst.Unconditional.MovingTotalHomotopy
