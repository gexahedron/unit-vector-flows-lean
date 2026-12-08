module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingTrimmed
import Mathlib.Tactic.Positivity

/-! A genuine retained native terminal has a fixed compact part that
already pays at least half the same positive root gap, on its original
ordered physical selector. No missing area is assumed to be placed at a
synthetic new support. -/

@[expose] public section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {D' : ι → ContinuationData form} {p : ι → ℝ × ℝ} {lo hi K : ι → Set M}

theorem NativeTrimmedPayloadChart.exists_half_root_gap_paid_native_test
    (g : FrozenPayloadRootGap D' p lo hi K) (i : ι)
    (C : NativeTrimmedPayloadChart u σ (D' i) (p i) (lo i) (hi i) (K i)) :
    ∃ B : Set ℂ, IsCompact B ∧ B ⊆ C.domain \ (C.exceptional : Set ℂ) ∧
      (∀ᶠ n in atTop, physicalBubbleFootprint (C.center n) (C.scale n) B ⊆ closedStrip) ∧
      (∀ᶠ n in atTop, g.η/2 ≤ ∫ z in physicalBubbleFootprint (C.center n) (C.scale n) B,
        continuationDensity D (u (σ n)).map z) := by
  have hClosed : IsClosed C.domain := by
    rcases C.domain_native with h | h
    · rw [h]; exact isClosed_univ
    · rw [h]; exact isClosed_le continuous_const continuous_im
  have hPositive : g.η/2 < ∫ z in C.domain, JainFirst.boundaryAreaDensity form C.map C.domain z :=
    (half_lt_self g.positive).trans_le
      ((g.universal i C.terminal.payload C.terminal.confined).trans_eq C.terminal.area)
  obtain ⟨m,hm⟩ := ((tendsto_integral_trimmedBubbleDomain hClosed C.exceptional C.integrable).eventually
    (lt_mem_nhds hPositive)).exists
  let B := trimmedBubbleDomain C.domain C.exceptional m
  have hB : IsCompact B := trimmedBubbleDomain_isCompact hClosed C.exceptional m
  have hBS : B ⊆ C.domain \ (C.exceptional : Set ℂ) := fun _ hz ↦
    ⟨hz.1.1,fun hzZ ↦ hz.2 (self_subset_thickening (by positivity) _ hzZ)⟩
  obtain ⟨hStrip,hMass⟩ := C.tests B hB hBS
  exact ⟨B,hB,hBS,hStrip,(hMass.eventually (lt_mem_nhds hm)).mono (fun _ hn ↦ hn.le)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedPayloadChart.exists_half_root_gap_paid_native_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeTrimmedPayloadChart.exists_half_root_gap_paid_native_test
