module
public import JainFirst.Unconditional.ContinuationPhaseNormalization.Domain
public import JainFirst.Unconditional.MovingEndInverse.Response
public import JainFirst.Unconditional.MovingTotalHomotopy.Cluster
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice

/-! The translated phase remains zero at limits of nearby lengths, for every sufficiently late length. -/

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


open JainFirst.Unconditional.ContinuationPhaseNormalization
  JainFirst.Unconditional.ContinuationLimitUniqueness JainFirst.Native.StripAnalysis

local notation "Point" => ℝ × ℝ
variable {Z : Type} [TopologicalSpace Z] {g : ℝ → Z} {p : Z → C(ChordInterval × ChordInterval,M)}

theorem continuous_physical_readback :
    Continuous (physicalReadback (M := M)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk
    ((continuous_stripParameter.comp continuous_snd.fst).prodMk
      (continuous_projIcc.comp continuous_snd.snd)))

theorem approach_phase (hp : Continuous p) {b : Bool} (h : Follows (p ∘ g) b u v)
    {Φ : C(Point,M) → ℝ} (hc : ∀ᶠ m in 𝓝 (physicalReadback v), ContinuousAt Φ m)
    (hz : ∀ᶠ L in atTop, Φ (physicalTranslate (breakingShift b L) (physicalReadback (p (g L)))) = 0)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {z : ℕ → Z}
    (ha : ∀ n, Approaches g (R n) (z n)) :
    ∀ᶠ n in atTop, Φ (physicalTranslate (breakingShift b (R n)) (physicalReadback (p (z n)))) = 0 := by
  have hh : CompactReading (p ∘ z) (signCentre b ∘ R) v :=
    close_reading (h.readings hR).2 (approach_distance hp h hR ha)
  have he : ∀ L, -(signCentre b L) = breakingShift b L := by
    intro L
    cases b <;> simp [signCentre,breakingShift]
  have hv : Tendsto (fun n ↦ physicalTranslate (breakingShift b (R n)) (physicalReadback (p (z n))))
      atTop (𝓝 (physicalReadback v)) := by
    simpa only [comp_apply,he] using
      physicalProfile_tendsto_of_compact_windows (p ∘ z) v (signCentre b ∘ R) hh
  have hb : Continuous (breakingShift b) := by
    cases b
    · exact continuous_id
    exact continuous_id.neg
  filter_upwards [hv.eventually hc,hR.eventually (eventually_around hz)] with n hc' hn
  obtain ⟨t,ht,ht'⟩ := ha n
  have h₁ := (hb.tendsto _).comp ht
  have h₂ := ((continuous_physical_readback.comp hp).tendsto _).comp ht'
  have hl := continuous_physicalTranslate.continuousAt.tendsto.comp (h₁.prodMk_nhds h₂)
  exact tendsto_nhds_unique_of_eventuallyEq (hc'.tendsto.comp hl) tendsto_const_nhds (ht.eventually hn)

end JainFirst.Unconditional.MovingTotalHomotopy
