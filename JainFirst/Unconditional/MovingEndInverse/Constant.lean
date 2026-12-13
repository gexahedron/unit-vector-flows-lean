module

public import JainFirst.Unconditional.MovingEndInverse.Quiet

/-! Every completed quiet limit has zero total energy and reads a single complete chord. -/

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
  {σ : ℕ → ℕ} {a : ℕ → ℝ}

variable {A : ContinuationData form} {l h : ChordInterval → Set M}
  {i o : C(ChordInterval,M)} {w : ContinuationStrip A l h i o}

theorem Quiet.zero (h : Quiet u σ a) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    (hw : Seen u σ a ∅ w) : w.energy = 0 := by
  let V (m : ℤ) := Icc (m : ℝ) (m+1) ×ˢ Icc (0:ℝ) 1
  have hc : openStrip ⊆ ⋃ m, V m := by
    intro q hq
    exact mem_iUnion.2 ⟨⌊q.1⌋,⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩,Ioo_subset_Icc_self hq⟩
  have he : continuationDensity A w.map =ᵐ[volume.restrict openStrip] 0 := by
    refine ae_restrict_of_ae_restrict_of_subset hc ?_
    rw [ae_restrict_iUnion_iff]
    intro m
    have hm : MeasurableSet (V m) := measurableSet_Icc.prod measurableSet_Icc
    have hs : V m ⊆ closedStrip := fun _ hq ↦ hq.2
    have hr (q : R2) (hq : q ∈ V m) : |q.1 - (m:ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hq.1.1)]
      linarith [hq.1.2]
    have hlim : ∀ᵐ q ∂volume.restrict (V m), Tendsto (fun n ↦
        continuationDensity (D (σ n)) (u (σ n)).map (q + (a n,0))) atTop
        (𝓝 (continuationDensity A w.map q)) := by
      refine (ae_restrict_iff' hm).2 ?_
      filter_upwards [closedStrip_ae_le_openStrip hs] with q hq hqV
      exact hw.2 q ⟨hq hqV,by simp⟩
    obtain ⟨hint,hpos,hf⟩ := moving_window_fatou (D := D ∘ σ)
      (lower := low ∘ σ) (upper := fun _ _ ↦ U) (input := x ∘ σ) (output := y ∘ σ)
      (fun n ↦ u (σ n)) a hm hs hlim (Eventually.of_forall fun n ↦ hB (σ n))
    have ht : Tendsto (fun n ↦ ∫ q in shiftedContinuationWindow (a n) (V m),
        continuationDensity (D (σ n)) (u (σ n)).map q) atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun d hd ↦ Eventually.of_forall fun n ↦ hd.trans_le ?_,
        fun d hd ↦ h.small hs hr hd⟩
      exact setIntegral_nonneg_of_ae_restrict (density_positive (u (σ n))
        (shiftedContinuationWindow_measurable _ hm)
        (shiftedContinuationWindow_subset_closedStrip _ hs))
    simp only [Function.comp_apply] at hf
    rw [(ENNReal.tendsto_ofReal ht).liminf_eq,ENNReal.ofReal_zero,
      nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at hf
    exact (integral_eq_zero_iff_of_nonneg_ae (density_positive w hm hs) hint).1 (le_antisymm hf hpos)
  rw [ContinuationStrip.energy,integral_congr_ae he]
  exact integral_zero _ _

theorem Quiet.constant (h : Quiet u σ a) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    (hw : Seen u σ a ∅ w) :
    Tendsto (fun n ↦ slice (u (σ n)) (a n)) atTop (𝓝 o) := by
  have hc : slice w 0 = o := by
    ext t
    exact w.map_eq_output_of_energy_eq_zero (h.zero hB hw) (stripParameter 0,t)
  have ht := hw.segment (s := 0) (fun _ hz ↦ ⟨hz.2,by simp⟩)
  simpa only [add_zero,hc] using ht

end JainFirst.Unconditional.MovingEndInverse
