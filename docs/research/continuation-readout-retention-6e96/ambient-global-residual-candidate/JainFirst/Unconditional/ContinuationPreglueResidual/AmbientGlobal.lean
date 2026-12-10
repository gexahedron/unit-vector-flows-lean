module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Compact
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets

/-!
# Global ambient residual decay for the original continuation preglue

UNCOMPILED SOURCE CANDIDATE.

Matched end jets give the existing residual estimate on the actual splice
window. The original preglue solves the continuation equation outside
that window, so the same bound holds on the entire open strip. The
original rate remains strictly above the original weight; no division of
the rate or change of chart, map, datum or frame is used. This estimate
is available on every ordinary cutoff support, without extrapolating a
width-two coefficient or boundary identity.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {K : ContinuationData form} {lower upper : ChordInterval → Set M}

/-- The unchanged negative preglue has one uniform global ambient
residual bound, with the original half-neck exponent and a rate above δ. -/
theorem exists_negative_ambient_residual_global_exp
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {coordinates : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : NegativeBreakingPreglueAt coordinates w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ z ∈ openStrip,
        ‖(show A from mfderiv I 𝓘(ℝ, A) i
          (stripMap (negativeBreakingPreglue coordinates w u R) z)
          (continuationNativeResidual K (negativeBreakingPreglue coordinates w u R) z))‖ ≤
          B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨rate, hrate, hgap, hw, hu⟩ := negative_matchedEndJets hRate hcol w u
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets coordinates i x.property.2.2.1 u.toContinuation hrate hu
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets coordinates i x.property.2.2.1 w hrate hw
  have hu' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      coordinates.straight u.map (s, t) ∈ coordinates.chart.source ∧
        ‖coordinates.chart (coordinates.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (coordinates.chart ∘ coordinates.straight u.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hw' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      coordinates.straight w.map (s, t) ∈ coordinates.chart.source ∧
        ‖coordinates.chart (coordinates.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (coordinates.chart ∘ coordinates.straight w.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hw, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨B, hB, hphysical⟩ := exists_negative_ambient_residual_exp coordinates w u i
    hgood hrate (add_pos hBu hBw) hu' hw'
  refine ⟨rate, hrate, hgap, B, hB, ?_⟩
  filter_upwards [hphysical, eventually_ge_atTop R₀] with R hBound hR
  intro z hz
  by_cases hWindow : |z.1 + R / 2| ≤ 1
  · exact hBound z hz hWindow
  · rw [(hgood.at_length R hR).off_splice z hz (lt_of_not_ge hWindow),
      map_zero, norm_zero]
    exact mul_nonneg hB.le (Real.exp_pos _).le

/-- The unchanged positive preglue has the corresponding global bound
with the same original half-neck convention. -/
theorem exists_positive_ambient_residual_global_exp
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    {coordinates : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : PositiveBreakingPreglueAt coordinates w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ z ∈ openStrip,
        ‖(show A from mfderiv I 𝓘(ℝ, A) i
          (stripMap (positiveBreakingPreglue coordinates w u R) z)
          (continuationNativeResidual K (positiveBreakingPreglue coordinates w u R) z))‖ ≤
          B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨rate, hrate, hgap, hw, hu⟩ := positive_matchedEndJets hRate hcol w u
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets coordinates i x.property.2.2.1 w hrate hw
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets coordinates i x.property.2.2.1 u.toContinuation hrate hu
  have hw' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      coordinates.straight w.map (s, t) ∈ coordinates.chart.source ∧
        ‖coordinates.chart (coordinates.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (coordinates.chart ∘ coordinates.straight w.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hw, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hu' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      coordinates.straight u.map (s, t) ∈ coordinates.chart.source ∧
        ‖coordinates.chart (coordinates.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (coordinates.chart ∘ coordinates.straight u.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hu, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨B, hB, hphysical⟩ := exists_positive_ambient_residual_exp coordinates w u i
    hgood hrate (add_pos hBu hBw) hw' hu'
  refine ⟨rate, hrate, hgap, B, hB, ?_⟩
  filter_upwards [hphysical, eventually_ge_atTop R₀] with R hBound hR
  intro z hz
  by_cases hWindow : |z.1 - R / 2| ≤ 1
  · exact hBound z hz hWindow
  · rw [(hgood.at_length R hR).off_splice z hz (lt_of_not_ge hWindow),
      map_zero, norm_zero]
    exact mul_nonneg hB.le (Real.exp_pos _).le

end JainFirst.Unconditional.ContinuationPreglueResidual
