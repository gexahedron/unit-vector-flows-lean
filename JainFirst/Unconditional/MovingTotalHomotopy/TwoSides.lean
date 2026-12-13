module
public import JainFirst.Unconditional.MovingTotalHomotopy.Splice
public import JainFirst.Unconditional.MovingTotalHomotopy.Follows
public import JainFirst.Unconditional.MovingTotalHomotopy.Tracks
public import JainFirst.Unconditional.CompactCompositionError.Splice

public import JainFirst.Unconditional.MovingEndCoverage.Windows
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
import all JainFirst.Floer.ContinuationCore

/-! A signed preglue follows its central and translated strips on their two respective sides. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingTotalHomotopy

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


variable {g y : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ g.val V)

theorem negative_follows (w : ContinuationStrip K₁ l₁ h₁ input g.val) (u : Strip P g y)
    {N : ℝ} (hN : NegativeBreakingPreglueAt C w u N) :
    Follows (negativeBreakingPreglue C w u) false w.map u.map := by
  change Tracks u.map w.map _ (fun x ↦ -x) (fun _ ↦ 0)
  refine splice_tracks (g := g) C u.toContinuation.atInput w.atOutput
    (by simp only [zero_sub,neg_neg]; exact tendsto_id) ?_
  filter_upwards [eventually_ge_atTop N] with R hR
  rintro ⟨s,t⟩ hz
  rw [(hN.at_length R hR).formula _ hz]
  simp only [ChordFlowCoordinates.negativeFormula,ChordFlowCoordinates.negativeSplice,
    formula,Prod.mk_add_mk,zero_add,add_zero,neg_div,sub_neg_eq_add]
  rfl

theorem positive_follows (w : ContinuationStrip K₁ l₁ h₁ g.val output) (u : Strip P y g)
    {N : ℝ} (hN : PositiveBreakingPreglueAt C w u N) :
    Follows (positiveBreakingPreglue C w u) true w.map u.map := by
  change Tracks w.map u.map _ (fun _ ↦ 0) id
  refine splice_tracks (g := g) C w.atInput u.toContinuation.atOutput
    (by simp only [id_eq,sub_zero]; exact tendsto_id) ?_
  filter_upwards [eventually_ge_atTop N] with R hR
  rintro ⟨s,t⟩ hz
  rw [(hN.at_length R hR).formula _ hz]
  simp only [ChordFlowCoordinates.positiveFormula,ChordFlowCoordinates.positiveSplice,
    formula,Prod.mk_sub_mk,sub_zero,zero_add,id_eq]
  rfl

theorem Follows.close {w u : C(Square,M)} {b : Bool} {Y Z : ℝ → C(Square,M)}
    (h : Follows Y b w u) (hd : Tendsto (fun R ↦ dist (Z R) (Y R)) atTop (𝓝 0)) :
    Follows Z b w u := by
  cases b <;> simp only [Follows,Bool.false_eq_true,↓reduceIte] at h ⊢ <;> exact h.close hd

end JainFirst.Unconditional.MovingTotalHomotopy
