module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LocalGradient

/-! Compact-local first-derivative bounds including the finite initial
segment of any sequence in a fixed continuation problem. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Extraction.SmallEnergy ContinuationEndWindowPassage

set_option autoImplicit false

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

theorem continuation_gradient_bound_on_compact
    {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, continuationDensity D (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, continuationDensity D (u n).map q))
    {Q : Set R2} (hQ : IsCompact Q) (hQS : Q ⊆ closedStrip)
    (hEn : ∀ z ∈ Q, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in W z r, continuationDensity D (u n).map q) < δ / 2) :
    ∃ B, ∀ n, ∀ z ∈ Q, ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ≤ B := by
  classical
  have hlocal (z : Q) : ∃ r > 0, ∃ B ≥ 0, ∀ᶠ n in atTop, ∀ y ∈ W z.1 r,
      ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip y‖ ≤ B := by
    obtain ⟨r, hr, hR⟩ := hEn z z.2
    exact ⟨r / 2, half_pos hr, continuation_gradient_bound_on_subwindow hδ hC u hEstimate hr hR⟩
  choose r hr B hB hL using hlocal
  obtain ⟨s, hs⟩ := hQ.elim_finite_subcover (fun q : Q ↦ ball q.1 (r q))
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.2 ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  obtain ⟨b, hb, hbB⟩ := exists_nonneg_ge_of_finset s B
  have hAll : ∀ᶠ n in atTop, ∀ z ∈ Q,
      ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ≤ b := by
    filter_upwards [(Finset.eventually_all s).2 (fun q _ ↦ hL q)] with n hn z hz
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.1 (hs hz)
    exact (hn q hq z ⟨hzq,hQS hz⟩).trans (hbB _ hq)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hAll
  have hEarly (n : Fin N) : ∃ A, ∀ z ∈ Q,
      ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ≤ A := by
    have hc : ContDiffOn ℝ 1 (i ∘ stripMap (u n).map) closedStrip :=
      contMDiffOn_iff_contDiffOn.1 (hi.comp_contMDiffOn ((u n).smooth.of_le (by simp)))
    exact hQ.exists_bound_of_continuousOn
      ((hc.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).mono hQS)
  choose A hA using hEarly
  obtain ⟨a, ha, haA⟩ := exists_nonneg_ge_of_finset (Finset.univ : Finset (Fin N)) A
  refine ⟨max a b, fun n z hz ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn z hz).trans (le_max_right _ _)
  · let i : Fin N := ⟨n,lt_of_not_ge hn⟩
    exact (hA i z hz).trans ((haA i (Finset.mem_univ _)).trans (le_max_left _ _))

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_gradient_bound_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_gradient_bound_on_compact
