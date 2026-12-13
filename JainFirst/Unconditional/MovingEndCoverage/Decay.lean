module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Main

/-! The two matched jets suffice for decay even when the exact collar
begins beyond the original unit interval. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingEndCoverage
open ContinuationPreglueResidual ContinuationEndJets

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1

section Generic

variable {E H M V A F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {δ : ℝ} {i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}

theorem negative_jet_residual
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames i F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hwj : ContinuationStripFullEndJets w δ)
    (huj : ContinuationStripFullEndJets u.toContinuation δ) :
    ResidualDecay T.toBreakingFrameFamily := by
  obtain ⟨_,rw₀,_,hp,_,hg,_,hw,_⟩ := hwj
  obtain ⟨ru,_,hq,_,hf,_,hu,_,_⟩ := huj
  let rate := min rw₀ ru
  have hrate : 0 < rate := lt_min hp hq
  have hgap : δ < rate := lt_min hg hf
  have hw := endJetsAt_mono_rate hw (min_le_left rw₀ ru)
  have hu := endJetsAt_mono_rate hu (min_le_right rw₀ ru)
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C i x.property.2.2.1 u.toContinuation hrate hu
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets C i x.property.2.2.1 w hrate hw
  have hu' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hw' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hw, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨hκ, C₀, hC₀, hbound⟩ :=
    negative_retained_residual_exp T hδ hgap (add_pos hBu hBw) hu' hw'
  exact ⟨(rate - δ) / 2, hκ, C₀, hC₀, hbound⟩

theorem positive_jet_residual
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames i F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hwj : ContinuationStripFullEndJets w δ)
    (huj : ContinuationStripFullEndJets u.toContinuation δ) :
    ResidualDecay T.toBreakingFrameFamily := by
  obtain ⟨rw₀,_,hp,_,hg,_,hw,_,_⟩ := hwj
  obtain ⟨_,ru,_,hq,_,hf,_,hu,_⟩ := huj
  let rate := min rw₀ ru
  have hrate : 0 < rate := lt_min hp hq
  have hgap : δ < rate := lt_min hg hf
  have hw := endJetsAt_mono_rate hw (min_le_left rw₀ ru)
  have hu := endJetsAt_mono_rate hu (min_le_right rw₀ ru)
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets C i x.property.2.2.1 w hrate hw
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C i x.property.2.2.1 u.toContinuation hrate hu
  have hw' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hw, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hu' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hu, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨hκ, C₀, hC₀, hbound⟩ :=
    positive_retained_residual_exp T hδ hgap (add_pos hBu hBw) hw' hu'
  exact ⟨(rate - δ) / 2, hκ, C₀, hC₀, hbound⟩

end Generic

end JainFirst.Unconditional.MovingEndCoverage
