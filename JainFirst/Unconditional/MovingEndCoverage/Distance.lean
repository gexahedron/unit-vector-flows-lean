module
public import JainFirst.Unconditional.MovingEndCoverage.Compare
public import JainFirst.Unconditional.MovingEndCoverage.Normalized
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationPhaseNormalization.Domain
public import JainFirst.Unconditional.MovingEndInverse.Response
public import JainFirst.Unconditional.CompactCompositionError.Splice

public import JainFirst.Unconditional.MovingEndCoverage.Windows
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
import all JainFirst.Floer.ContinuationCore

/-! Whole-square control at either signed normalized neck using the original preglue formula. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingEndCoverage

open Floer ContinuationBreakingPreglue ContinuationLimitUniqueness ContinuationChordMatching
  ContinuationPreglueCloseness CompactCompositionError

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "CI" => ChordInterval
local notation "Square" => (CI × CI)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {l h : ℕ → CI → Set M} {P : StripData form} {L₀ L₁ : Set M}
  {K₁ K₂ : ContinuationData form} {l₁ h₁ l₂ h₂ : CI → Set M}
  {input output : C(CI, M)}


open ContinuationPhaseNormalization Native.StripAnalysis


variable {g y : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ g.val V)


theorem negative_distance
    (w : ContinuationStrip K₁ l₁ h₁ input g.val) (u : Strip P g y)
    {N : ℝ} (hN : NegativeBreakingPreglueAt C w u N)
    (v : ∀ n, ContinuationStrip (D n) (l n) (h n) input y.val)
    (hw : CompactReading (fun n ↦ (v n).map) (fun _ ↦ 0) w.map)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atBot)
    {F : Set C(CI,M)} (hF : F.Finite)
    (hout : y.val ∈ F) (hm : g.val ∈ F) (hin : input ∈ F)
    (hnear : ∀ ε > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      B ≤ |s| → B ≤ |s-a n| → ∃ x ∈ F, dist (slice (v n) s) x < ε)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (he : Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0))
    (ht : Tendsto (fun n ↦ physicalTranslate (breakingShift false (R n))
      (physicalReadback (v n).map)) atTop (𝓝 (physicalReadback u.map))) :
    Tendsto (fun n ↦ dist (v n).map (negativeBreakingPreglue C w u (R n))) atTop (𝓝 0) := by
  obtain ⟨hu,hn⟩ := normalized_windows v u.map false a ha hnear R he ht
  have hu' : CompactReading (fun n ↦ (v n).map) (fun n ↦ -R n) u.map := hu
  refine end_distance v g C u.toContinuation w
    (fun n ↦ negativeBreakingPreglue C w u (R n)) (fun n ↦ -R n) (fun _ ↦ 0)
    (by simpa only [zero_sub,neg_neg] using hR) ?_ hu' hw hF hout hm hin ?_
  · filter_upwards [hR.eventually (eventually_ge_atTop N)] with n hn'
    have hG := hN.at_length (R n) hn'
    refine ⟨?_,fun t ↦ ⟨hG.atOutput t,hG.atInput t⟩⟩
    rintro ⟨s,t⟩ hz
    rw [hG.formula _ hz]
    simp only [ChordFlowCoordinates.negativeFormula,ChordFlowCoordinates.negativeSplice,
      formula,Prod.mk_add_mk,zero_add,add_zero,neg_div,sub_neg_eq_add]
    rfl
  · intro ε hε
    obtain ⟨B,hB⟩ := hn ε hε
    refine ⟨B,?_⟩
    filter_upwards [hB] with n hn' s hl hr
    rw [sub_zero] at hr
    exact hn' s hr hl


theorem positive_distance
    (w : ContinuationStrip K₁ l₁ h₁ g.val output) (u : Strip P y g)
    {N : ℝ} (hN : PositiveBreakingPreglueAt C w u N)
    (v : ∀ n, ContinuationStrip (D n) (l n) (h n) y.val output)
    (hw : CompactReading (fun n ↦ (v n).map) (fun _ ↦ 0) w.map)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    {F : Set C(CI,M)} (hF : F.Finite)
    (hout : output ∈ F) (hm : g.val ∈ F) (hin : y.val ∈ F)
    (hnear : ∀ ε > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      B ≤ |s| → B ≤ |s-a n| → ∃ x ∈ F, dist (slice (v n) s) x < ε)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (he : Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0))
    (ht : Tendsto (fun n ↦ physicalTranslate (breakingShift true (R n))
      (physicalReadback (v n).map)) atTop (𝓝 (physicalReadback u.map))) :
    Tendsto (fun n ↦ dist (v n).map (positiveBreakingPreglue C w u (R n))) atTop (𝓝 0) := by
  obtain ⟨hu,hn⟩ := normalized_windows v u.map true a ha hnear R he ht
  simp only [breakingShift,ite_true,neg_neg] at hu hn
  refine end_distance v g C w u.toContinuation
    (fun n ↦ positiveBreakingPreglue C w u (R n)) (fun _ ↦ 0) R
    (by simpa only [sub_zero] using hR) ?_ hw hu hF hout hm hin ?_
  · filter_upwards [hR.eventually (eventually_ge_atTop N)] with n hn'
    have hG := hN.at_length (R n) hn'
    refine ⟨?_,fun t ↦ ⟨hG.atOutput t,hG.atInput t⟩⟩
    rintro ⟨s,t⟩ hz
    rw [hG.formula _ hz]
    simp only [ChordFlowCoordinates.positiveFormula,ChordFlowCoordinates.positiveSplice,
      formula,Prod.mk_sub_mk,sub_zero,zero_add]
    rfl
  · intro ε hε
    obtain ⟨B,hB⟩ := hn ε hε
    refine ⟨B,?_⟩
    filter_upwards [hB] with n hn' s hl hr
    rw [sub_zero] at hl
    exact hn' s hl hr

end JainFirst.Unconditional.MovingEndCoverage
