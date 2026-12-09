module

public import JainFirst.Unconditional.ContinuationBubbles.MaximalPhysicalPacking

/-! A positive test on the original physical selected maps is still
positive in the growing native residual after one strict choice of the
original indices. Each fixed old trim is handled before diagonalizing. -/

@[expose] public section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

theorem actual_native_paid_test_survives_strict_old_trim_diagonal
    (P : PhysicalAffinePacking u δ N) (c : ℕ → ℂ) (r : ℕ → ℝ) (B : Set ℂ) (η : ℝ)
    (hInside : ∀ᶠ n in atTop, physicalBubbleFootprint (c n) (r n) B ⊆ closedStrip)
    (hPaid : ∀ᶠ n in atTop, η ≤ ∫ z in physicalBubbleFootprint (c n) (r n) B,
      continuationDensity D (u (P.subsequence n)).map z)
    (hSep : ∀ k : ℕ, ∀ᶠ n in atTop,
      Disjoint (physicalBubbleFootprint (c n) (r n) B)
        (⋃ j, physicalBubbleFootprint (P.center j n) (P.scale j n)
          (trimmedBubbleDomain (P.domain j) (P.attachment j) k))) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᶠ n in atTop, η ≤ ∫ z in physicalBubbleFootprint (c (τ n)) (r (τ n)) B ∩
        (closedStrip \ ⋃ j, physicalBubbleFootprint (P.center j (τ n)) (P.scale j (τ n))
          (trimmedBubbleDomain (P.domain j) (P.attachment j) n)),
        continuationDensity D (u (P.subsequence (τ n))).map z := by
  obtain ⟨τ,hτ,hT⟩ := extraction_forall_of_eventually hSep
  have hτT := hτ.tendsto_atTop
  refine ⟨τ,hτ,?_⟩
  filter_upwards [hτT.eventually hInside,hτT.eventually hPaid] with n hIn hP
  have hCover : physicalBubbleFootprint (c (τ n)) (r (τ n)) B ⊆
      closedStrip \ ⋃ j, physicalBubbleFootprint (P.center j (τ n)) (P.scale j (τ n))
        (trimmedBubbleDomain (P.domain j) (P.attachment j) n) := by
    intro z hz
    exact ⟨hIn hz,Set.disjoint_left.1 (hT n) hz⟩
  rw [inter_eq_left.mpr hCover]
  exact hP

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.actual_native_paid_test_survives_strict_old_trim_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.actual_native_paid_test_survives_strict_old_trim_diagonal
