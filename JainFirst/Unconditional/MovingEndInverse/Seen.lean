module

public import JainFirst.Unconditional.MovingEndInverse.Profile

/-! Read full slices and energy on the common retained sequence. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels ContinuationRemovable ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

variable {u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n)}
  {σ : ℕ → ℕ} {a : ℕ → ℝ} {Z : Finset R2}
  {A : ContinuationData form} {l h : ChordInterval → Set M}
  {i o : C(ChordInterval,M)} {w : ContinuationStrip A l h i o}

theorem Seen.values (h : Seen u σ a Z w) :
    TendstoLocallyUniformlyOn (fun n q ↦ stripMap (u (σ n)).map (q + (a n,0)))
      (stripMap w.map) atTop (closedStrip \ (Z : Set R2)) := by
  refine h.1.congr fun n z _ ↦ ?_
  simp only [maps,stripMap_compactStripShift]
  congr
  simp only [add_zero]

theorem Seen.segment (h : Seen u σ a Z w) {s : ℝ}
    (hs : {s} ×ˢ Icc (0:ℝ) 1 ⊆ closedStrip \ (Z : Set R2)) :
    Tendsto (fun n ↦ slice (u (σ n)) (a n + s)) atTop (𝓝 (slice w s)) := by
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_singleton.prod isCompact_Icc)).1 (h.values.mono hs)
  refine tendsto_of_tendstoUniformlyOn_segment ht (fun n t ↦ ?_) (fun t ↦ ?_)
  · rw [slice_apply_eq_stripMap, add_comm (a n) s]
    simp only [Prod.mk_add_mk,add_zero]
  · exact slice_apply_eq_stripMap w s t

theorem Seen.slices (h : Seen u σ a Z w) :
    ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| →
      Tendsto (fun n ↦ slice (u (σ n)) (a n + s)) atTop (𝓝 (slice w s)) := by
  obtain ⟨R,hR⟩ := exists_abs_fst_lt Z
  exact ⟨R, fun _ hs ↦ h.segment (segment_subset_of_abs hR hs)⟩

theorem seen_energy_le {ι : Type} [Fintype ι]
    (a : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    {A : ι → ContinuationData form} {l h : ι → ChordInterval → Set M}
    {i o : ι → C(ChordInterval,M)}
    (v : ∀ t, ContinuationStrip (A t) (l t) (h t) (i t) (o t))
    (hv : ∀ t, ∃ Z, Seen u σ (a t) Z (v t))
    {L : ℝ} (hL : Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 L)) :
    ∑ t, (v t).energy ≤ L := by
  by_contra! h
  obtain ⟨B,hB,hl⟩ := exists_between h
  choose Z hz using hv
  have H := (moving_energy_off_finsets
    (D := D ∘ σ) (lower := low ∘ σ) (upper := fun _ _ ↦ U) (input := x ∘ σ) (output := y ∘ σ)
    (fun n ↦ u (σ n)) a hsep Z
    (e := fun t ↦ continuationDensity (A t) (v t).map)
    (fun t ↦ (hz t).2) (hL.eventually (ge_mem_nhds hB))).2.2
  simp_rw [← continuation_integral_closed_eq_energy] at hl
  exact hl.not_ge H

end JainFirst.Unconditional.MovingEndInverse
