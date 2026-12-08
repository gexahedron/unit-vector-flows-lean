module

public import JainFirst.Unconditional.ContinuationBubbles.FootprintBudget
public import JainFirst.Unconditional.ContinuationBubbles.TrimmedChartExhaustion

/-! Relative affine geometry of genuine rescaled bubble charts gives
compatible simultaneous exhausting source pieces. Parent neighborhoods are
removed at the actual finitely many subsequent attaching coordinates.
One energy bound then applies to the whole finite configuration. -/

@[expose] public noncomputable section

open BigOperators Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*}

/-- The native affine parameters in one common refining subsequence either
separate at the larger scale or give a genuine attaching coordinate. -/
inductive BubbleChartPair (c : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (Z : ι → Finset ℂ)
    (i j : ι) : Prop
  | distant (h : Tendsto (fun n ↦ dist (c i n) (c j n) / max |r i n| |r j n|) atTop atTop)
  | childRight (z : ℂ) (hz : z ∈ Z i)
      (hpoint : Tendsto (fun n ↦ (c j n - c i n) / (r i n : ℂ)) atTop (𝓝 z))
      (hscale : Tendsto (fun n ↦ r j n / r i n) atTop (𝓝 0))
  | childLeft (z : ℂ) (hz : z ∈ Z j)
      (hpoint : Tendsto (fun n ↦ (c i n - c j n) / (r j n : ℂ)) atTop (𝓝 z))
      (hscale : Tendsto (fun n ↦ r i n / r j n) atTop (𝓝 0))

theorem trimmedBubbleDomain_disjoint_attachment_ball
    (S : Set ℂ) (Z : Finset ℂ) (m : ℕ) {z : ℂ} (hz : z ∈ Z) :
    Disjoint (trimmedBubbleDomain S Z m) (ball z (1 / ((m : ℝ) + 1))) := by
  apply Set.disjoint_left.2
  intro x hx hb
  exact hx.2 (mem_thickening_iff.2 ⟨z,hz,mem_ball.1 hb⟩)

theorem BubbleChartPair.eventually_disjoint_trimmed
    {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ}
    {i j : ι} (hpair : BubbleChartPair c r Z i j)
    (hscale : ∀ k, ∀ᶠ n in atTop, r k n ≠ 0)
    (S : ι → Set ℂ) (hS : ∀ k, IsClosed (S k)) (m : ℕ) :
    ∀ᶠ n in atTop,
      Disjoint (affineFootprint (c i n) (r i n) (trimmedBubbleDomain (S i) (Z i) m))
        (affineFootprint (c j n) (r j n) (trimmedBubbleDomain (S j) (Z j) m)) := by
  have hb (k : ι) : Bornology.IsBounded (trimmedBubbleDomain (S k) (Z k) m) :=
    (trimmedBubbleDomain_isCompact (hS k) (Z k) m).isBounded
  rcases hpair with hd | ⟨z,hz,hpoint,hr⟩ | ⟨z,hz,hpoint,hr⟩
  · exact affineFootprint_disjoint_distant_eventually (hb i) (hb j) hd
  · exact affineFootprint_disjoint_child_eventually (by positivity)
      (trimmedBubbleDomain_disjoint_attachment_ball _ _ _ hz) (hb j) (hscale i) hpoint hr
  · have h := affineFootprint_disjoint_child_eventually (by positivity)
      (trimmedBubbleDomain_disjoint_attachment_ball (S j) (Z j) m hz) (hb i)
      (hscale j) hpoint hr
    exact h.mono fun _ h' ↦ h'.symm

open Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Physical area of all components in a finite compatible family is
counted on the same original subsequence, not a different one per bubble.
The compact exhaustion is derived from their genuine attachment coordinates. -/
theorem native_compatible_bubble_tree_area_budget
    [Fintype ι] (u : ℕ → ContinuationStrip D lower upper input output)
    (c : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (S : ι → Set ℂ) (Z : ι → Finset ℂ)
    (hS : ∀ i, IsClosed (S i)) (hscale : ∀ i, ∀ᶠ n in atTop, r i n ≠ 0)
    (hPair : ∀ i j, i ≠ j → BubbleChartPair c r Z i j)
    (hStrip : ∀ m i, ∀ᶠ n in atTop,
      physicalBubbleFootprint (c i n) (r i n) (trimmedBubbleDomain (S i) (Z i) m) ⊆ closedStrip)
    (g : ι → ℂ → ℝ) (hg : ∀ i, IntegrableOn (g i) (S i))
    (hLocal : ∀ m i, Tendsto
      (fun n ↦ ∫ q in physicalBubbleFootprint (c i n) (r i n) (trimmedBubbleDomain (S i) (Z i) m),
        continuationDensity D (u n).map q)
      atTop (𝓝 (∫ z in trimmedBubbleDomain (S i) (Z i) m, g i z)))
    (B : ℝ) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    {δ : ℝ} (hGap : ∀ i, δ ≤ ∫ z in S i, g i z) :
    (Fintype.card ι : ℝ) * δ ≤ (∑ i, ∫ z in S i, g i z) ∧ (∑ i, ∫ z in S i, g i z) ≤ B := by
  refine bound_native_bubble_count_of_footprint_exhaustion u c r
    (fun m i ↦ trimmedBubbleDomain (S i) (Z i) m)
    (fun m i ↦ trimmedBubbleDomain_isCompact (hS i) (Z i) m)
    hStrip (fun m i j hij ↦ (hPair i j hij).eventually_disjoint_trimmed hscale S hS m)
    B hB _ _ hLocal (fun i ↦ tendsto_integral_trimmedBubbleDomain (hS i) (Z i) (hg i)) hGap

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.trimmedBubbleDomain_disjoint_attachment_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.trimmedBubbleDomain_disjoint_attachment_ball

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.BubbleChartPair.eventually_disjoint_trimmed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.BubbleChartPair.eventually_disjoint_trimmed

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_compatible_bubble_tree_area_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_compatible_bubble_tree_area_budget
