module

public import JainFirst.Unconditional.CompactEndResidual.Window

public import JainFirst.Unconditional.ContinuationPreglueResidual.Main

/-! The weighted physical residual tends to zero on each literal splice with any finite exact collar. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndResidual
open JainFirst.Native.StripAnalysis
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

local notation "μ" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {δ : ℝ} {i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}

theorem negative_decay
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    {R₀ : ℝ} (T : NegativeBreakingPreglueAt C w u R₀)
    (i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A)
    (hω : form.IsNondegenerate) (hδ : 0 ≤ δ) (hwj : ContinuationStripFullEndJets w δ)
    (huj : ContinuationStripFullEndJets u.toContinuation δ) :
    Tendsto (fun R ↦ physicalNorm i δ K (negativeBreakingPreglue C w u R)) atTop (𝓝 0) := by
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
  obtain ⟨b,hb,h⟩ := exists_negative_ambient_residual_exp C w u i T hrate
    (add_pos hBu hBw) hu' hw'
  let c := b * Real.exp δ * (2:ℝ) ^ (1 / (4:ℝ))
  have hd : Tendsto (fun R : ℝ ↦ c * Real.exp (-(((rate-δ)/2)*R))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (residual_rate_pos hgap))).const_mul c
  have he := ENNReal.tendsto_ofReal hd
  rw [ENNReal.ofReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [h,eventually_ge_atTop R₀,eventually_ge_atTop (0:ℝ)] with R hR hr hr'
  refine window_bound (rate := rate) (B := b) (R := R) (c := -(R/2)) hδ hb.le
    (by rw [abs_neg]; exact (abs_of_nonneg (by positivity : 0 ≤ R/2)).le) hω (T.at_length R hr).smooth ?_ ?_
  · intro z hz
    obtain ⟨hs,ho⟩ := mem_residualWindow_iff.mp hz
    exact hR z ho (by rwa [sub_neg_eq_add] at hs)
  · intro z hz hs
    exact (T.at_length R hr).off_splice z hz (by rwa [sub_neg_eq_add] at hs)

theorem positive_decay
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    {R₀ : ℝ} (T : PositiveBreakingPreglueAt C w u R₀)
    (i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A)
    (hω : form.IsNondegenerate) (hδ : 0 ≤ δ) (hwj : ContinuationStripFullEndJets w δ)
    (huj : ContinuationStripFullEndJets u.toContinuation δ) :
    Tendsto (fun R ↦ physicalNorm i δ K (positiveBreakingPreglue C w u R)) atTop (𝓝 0) := by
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
  obtain ⟨b,hb,h⟩ := exists_positive_ambient_residual_exp C w u i T hrate
    (add_pos hBu hBw) hw' hu'
  let c := b * Real.exp δ * (2:ℝ) ^ (1 / (4:ℝ))
  have hd : Tendsto (fun R : ℝ ↦ c * Real.exp (-(((rate-δ)/2)*R))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (residual_rate_pos hgap))).const_mul c
  have he := ENNReal.tendsto_ofReal hd
  rw [ENNReal.ofReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [h,eventually_ge_atTop R₀,eventually_ge_atTop (0:ℝ)] with R hR hr hr'
  refine window_bound (rate := rate) (B := b) (R := R) (c := R/2) hδ hb.le
    (by exact (abs_of_nonneg (by positivity : 0 ≤ R/2)).le) hω (T.at_length R hr).smooth ?_ ?_
  · intro z hz
    obtain ⟨hs,ho⟩ := mem_residualWindow_iff.mp hz
    exact hR z ho hs
  · intro z hz hs
    exact (T.at_length R hr).off_splice z hz hs


end JainFirst.Unconditional.CompactEndResidual
