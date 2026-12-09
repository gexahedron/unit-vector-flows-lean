module

public import JainFirst.Unconditional.ContinuationBubbles.TreeFootprintBudget
import JainFirst.Unconditional.ContinuationLevelClass.UncoveredActualSiblingGeometry
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! At an actual finite attachment coordinate not represented by any old
smaller chart, every bounded native candidate test is in the original
complement of each fixed old trim. Old ancestors, distant charts and
smaller charts at other coordinates are kept, not discarded. -/

@[expose] public section

open Complex Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- A genuinely uncovered original parent puncture cannot hide a candidate
under a different old test. The conclusion is for all bounded candidate
tests and each *fixed* original trim; a later strict diagonal is still
needed for tests with a growing trim index. -/
theorem uncovered_parent_puncture_candidate_avoids_fixed_old_tests
    {ι : Type*} [Finite ι] (a : ι → ℕ → ℂ) (r : ι → ℕ → ℝ)
    (S : ι → Set ℂ) (Z : ι → Finset ℂ) (p : ι)
    (hS : ∀ j, IsClosed (S j))
    (hR : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0)
    (hPair : ∀ i j, i ≠ j → BubbleChartPair a r Z i j)
    {q : ℂ} (hq : q ∈ Z p)
    (hNoOld : ∀ j : ι, Tendsto (fun n ↦ (a j n-a p n)/(r p n:ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ r j n/r p n) atTop (𝓝 0) → False)
    {c : ℕ → ℂ} {s : ℕ → ℝ}
    (hAt : Tendsto (fun n ↦ (c n-a p n)/(r p n:ℂ)) atTop (𝓝 q))
    (hSmall : Tendsto (fun n ↦ s n/r p n) atTop (𝓝 0))
    {B : Set ℂ} (hB : Bornology.IsBounded B) (m : ℕ) :
    ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (c n) (s n) B)
      (⋃ j, physicalBubbleFootprint (a j n) (r j n) (trimmedBubbleDomain (S j) (Z j) m)) := by
  classical
  let A (j : ι) := trimmedBubbleDomain (S j) (Z j) m
  have hA (j : ι) : Bornology.IsBounded (A j) :=
    (trimmedBubbleDomain_isCompact (hS j) (Z j) m).isBounded
  have hε : 0 < 1/((m:ℝ)+1) := by positivity
  have hEach (j : ι) : ∀ᶠ n in atTop, Disjoint
      (affineFootprint (c n) (s n) B) (affineFootprint (a j n) (r j n) (A j)) := by
    by_cases hj : j = p
    · subst j
      have h := affineFootprint_disjoint_child_eventually hε
        (trimmedBubbleDomain_disjoint_attachment_ball (S p) (Z p) m hq) hB
        (hR p) hAt hSmall
      exact h.mono fun _ hn ↦ hn.symm
    · rcases hPair p j (fun hpj : p = j ↦ hj hpj.symm) with hFar | ⟨q',_,hAt',hSmall'⟩ | ⟨q',hq',hAt',hSmall'⟩
      · have hBound : Bornology.IsBounded (ball q 1) :=
          (isCompact_closedBall q 1).isBounded.subset ball_subset_closedBall
        have hFar' := affineFootprint_disjoint_distant_eventually hBound (hA j) hFar
        filter_upwards [actual_child_test_in_parent_ball hB (hR p) hAt hSmall one_pos,hFar'] with n hn hd
        exact hd.mono_left hn
      · have hNe : q ≠ q' := by
          intro he
          exact hNoOld j (he.symm ▸ hAt') hSmall'
        exact actual_smaller_sibling_tests_eventually_disjoint hB (hA j) (hR p) hNe hAt hSmall hAt' hSmall'
      · have hBound : Bornology.IsBounded (ball q 1) :=
          (isCompact_closedBall q 1).isBounded.subset ball_subset_closedBall
        have hParent := affineFootprint_disjoint_child_eventually hε
          (trimmedBubbleDomain_disjoint_attachment_ball (S j) (Z j) m hq') hBound
          (hR j) hAt' hSmall'
        filter_upwards [actual_child_test_in_parent_ball hB (hR p) hAt hSmall one_pos,hParent] with n hn hd
        exact hd.symm.mono_left hn
  filter_upwards [eventually_all.2 hEach] with n hn
  apply Set.disjoint_left.2
  intro z hz hOld
  obtain ⟨j,hj⟩ := mem_iUnion.1 hOld
  exact Set.disjoint_left.1 (physicalBubbleFootprint_disjoint (hn j)) hz hj

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.uncovered_parent_puncture_candidate_avoids_fixed_old_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.uncovered_parent_puncture_candidate_avoids_fixed_old_tests
