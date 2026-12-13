module
public import JainFirst.Unconditional.ContinuationPhaseNormalization.Domain
public import JainFirst.Unconditional.MovingEndInverse.Response
public import JainFirst.Unconditional.CompactCompositionError.Splice

public import JainFirst.Unconditional.MovingEndCoverage.Windows
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
import all JainFirst.Floer.ContinuationCore

/-! Moving the observation centre by a vanishing amount keeps all three complementary regions under control. -/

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

theorem normalized_windows
    (v : ∀ n, ContinuationStrip (D n) (l n) (h n) input output)
    (u : C(Square,M)) (side : Bool)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (if side then atTop else atBot))
    {F : Set C(CI,M)}
    (hnear : ∀ ε > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      B ≤ |s| → B ≤ |s-a n| → ∃ x ∈ F, dist (slice (v n) s) x < ε)
    (R : ℕ → ℝ) (he : Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0))
    (ht : Tendsto (fun n ↦ physicalTranslate (breakingShift side (R n))
      (physicalReadback (v n).map)) atTop (𝓝 (physicalReadback u))) :
    CompactReading (fun n ↦ (v n).map) (fun n ↦ -breakingShift side (R n)) u ∧
    ∀ ε > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      B ≤ |s| → B ≤ |s - -breakingShift side (R n)| → ∃ x ∈ F, dist (slice (v n) s) x < ε := by
  constructor
  · intro K hK _
    have ht' := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht K hK
    rw [Metric.tendstoUniformlyOn_iff] at ht' ⊢
    intro ε hε
    filter_upwards [ht' ε hε] with n hn z hz
    simpa only [physicalTranslate_apply,physicalReadback,ContinuousMap.coe_mk,stripMap,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,sub_eq_add_neg,Prod.neg_mk,add_zero,neg_zero]
      using hn z hz
  have he' : ∀ᶠ n in atTop, |a n - -breakingShift side (R n)| < 1 := by
    have hh := he.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))
    cases side
    · filter_upwards [hh,ha.eventually (eventually_le_atBot 0)] with n hn ha'
      change abs (R n - |a n|) < 1 at hn
      rw [abs_of_nonpos ha',sub_neg_eq_add,add_comm] at hn
      rw [show breakingShift false (R n) = R n from rfl,sub_neg_eq_add]
      exact hn
    · filter_upwards [hh,ha.eventually (eventually_ge_atTop 0)] with n hn ha'
      change abs (R n - |a n|) < 1 at hn
      rw [abs_of_nonneg ha',abs_sub_comm] at hn
      rw [show breakingShift true (R n) = -R n from rfl,neg_neg]
      exact hn
  intro ε hε
  obtain ⟨B,hB⟩ := hnear ε hε
  refine ⟨B+1,?_⟩
  filter_upwards [hB,he'] with n hn hh s hs hs'
  apply hn s (by linarith)
  have := abs_sub_le s (a n) (-breakingShift side (R n))
  linarith

end JainFirst.Unconditional.MovingEndCoverage
