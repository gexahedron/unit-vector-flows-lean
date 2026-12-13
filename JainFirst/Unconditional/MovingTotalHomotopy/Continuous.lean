module
public import JainFirst.Unconditional.MovingTotalHomotopy.Oscillation
public import JainFirst.Unconditional.MovingTotalHomotopy.Local
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! Continuity from local extraction and uniqueness in the capture neighbourhood of a long composition. -/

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


variable {Z : Type} [TopologicalSpace Z] {A : Set Z} {τ : Z → ℝ}
  {p : Z → C(ChordInterval × ChordInterval,M)} {g : ℝ → Z}

theorem eventually_around {P : ℝ → Prop} (h : ∀ᶠ R in atTop, P R) :
    ∀ᶠ R in atTop, ∀ᶠ S in 𝓝 R, P S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop N] with R hR
  exact (lt_mem_nhds hR).mono fun _ (h : N < _) ↦ hN _ h.le

theorem pair_continuous {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hex : LocalExtraction A τ p ε) (ht : Continuous τ) (hp : Continuous p)
    (h : Tracks u v (p ∘ g) (fun R ↦ -R) id)
    (hg : ∀ᶠ R in atTop, g R ∈ A ∧ τ (g R) = R)
    {Y : ℝ → C(Square,M)} (hd : Tendsto (fun R ↦ dist (p (g R)) (Y R)) atTop (𝓝 0))
    (hu : ∀ᶠ R in atTop, ∀ z ∈ A, τ z = R → dist (p z) (Y R) < ρ → z = g R) :
    ∀ᶠ R in atTop, ContinuousAt g R := by
  filter_upwards [eventually_around hg,hu,hd.eventually (gt_mem_nhds (half_pos hρ)),
    h.oscillation continuous_id.neg continuous_id (lt_min hε (half_pos hρ)),
    eventually_gt_atTop (0 : ℝ)] with R hR hUnique hD hOsc hpos
  refine extraction_continuous hex (hR.mono fun _ hr ↦ hr.1)
    (b := R+1) (w := p (g R)) (half_pos hpos) ?_ ?_
  · filter_upwards [hR,hOsc,lt_mem_nhds (half_lt_self hpos),
      gt_mem_nhds (lt_add_one R)] with S hS hs h₁ h₂
    exact ⟨hS.2.symm ▸ (show S ∈ Icc (R/2) (R+1) from ⟨h₁.le,h₂.le⟩),
      (le_min_iff.mp hs).1⟩
  intro t ht' z hz hl
  have he : τ z = R := tendsto_nhds_unique ((ht.tendsto z).comp hl)
    (ht'.congr' ((ht'.eventually hR).mono fun _ hh ↦ hh.2.symm))
  have hh : dist (p z) (p (g R)) ≤ ρ/2 :=
    le_of_tendsto (((hp.tendsto z).comp hl).dist tendsto_const_nhds)
      ((ht'.eventually hOsc).mono fun _ hs ↦ (le_min_iff.mp hs).2)
  exact hUnique z hz he ((dist_triangle _ (p (g R)) _).trans_lt
    ((add_lt_add_of_le_of_lt hh hD).trans_eq (add_halves ρ)))

theorem finite_time_continuous {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hex : LocalExtraction A τ p ε) (hl : Continuous l) (hr : Continuous r)
    (h : Tracks u v (p ∘ g) l r) (hg : ∀ᶠ R in atTop, g R ∈ A)
    (ht : Tendsto (τ ∘ g) atTop (𝓝 a))
    (hu : ∀ᶠ R in atTop, ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 R) → ∀ z ∈ A,
      Tendsto (g ∘ t) atTop (𝓝 z) → z = g R) :
    ∀ᶠ R in atTop, ContinuousAt g R := by
  have ht' : ∀ᶠ R in atTop, τ (g R) ∈ Icc (a/2) (a+1) :=
    ht.eventually (Icc_mem_nhds (half_lt_self ha) (lt_add_one a))
  filter_upwards [eventually_around hg,eventually_around ht',hu,
    h.oscillation hl hr hε] with R hR htR hUnique hOsc
  exact extraction_continuous hex hR (w := p (g R)) (half_pos ha) (htR.and hOsc) hUnique

end JainFirst.Unconditional.MovingTotalHomotopy
