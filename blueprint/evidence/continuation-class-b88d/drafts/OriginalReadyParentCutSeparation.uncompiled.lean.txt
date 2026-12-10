module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestPostorderFrontier
import Mathlib.Tactic.Linarith

/-!
# Separating the next original parent cut from the retained frontier

The next fixed-radius cut in an original parent chart is disjoint from
all growing cuts on the other branches of the current frontier. The
separation follows from the original nearest-forest geometry and the
already required slow widths; no disjointness assumption or modified
analytic equation is introduced.

Both native boundary rectangles and interior cuts can use this statement
through their physical support bounds. Their full supports, including
seams, are retained.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Distant original affine centers separate a fixed native radius from
a growing radius whose weighted width tends to zero. Signed scales are
handled by their absolute values. -/
theorem distant_fixed_growing_closed_balls_disjoint
    {c a : ℕ → ℂ} {r s S : ℕ → ℝ} (R : ℝ)
    (hr : ∀ᶠ n in atTop,r n ≠ 0)
    (hApart : Tendsto (fun n ↦ dist (c n) (a n)/max |r n| |s n|)
      atTop atTop)
    (hWidth : Tendsto (fun n ↦
      S n*max |r n| |s n|/dist (c n) (a n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      Disjoint (closedBall (c n) (R*|r n|))
        (closedBall (a n) (S n*|s n|)) := by
  let m (n : ℕ) := max |r n| |s n|
  let d (n : ℕ) := dist (c n) (a n)
  have hRecip : Tendsto (fun n ↦ m n/d n) atTop (𝓝 0) := by
    simpa only [m,d,Function.comp_def,inv_div] using
      tendsto_inv_atTop_zero.comp hApart
  have hAbsEq : (fun n ↦ |S n*max |r n| |s n|/dist (c n) (a n)|) =
      (fun n ↦ |S n| *m n/d n) := by
    funext n
    rw [abs_div,abs_mul,
      abs_of_nonneg ((abs_nonneg (r n)).trans (le_max_left _ _)),
      abs_of_nonneg dist_nonneg]
  have hAbs := hWidth.abs
  rw [abs_zero,hAbsEq] at hAbs
  have hTotal := (hRecip.const_mul |R|).add hAbs
  simp only [mul_zero,add_zero] at hTotal
  filter_upwards [hr,hApart.eventually_gt_atTop 0,
    hTotal.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
    with n hn hFar hSmall
  have hm : 0 < m n := (abs_pos.2 hn).trans_le (le_max_left _ _)
  have hd : 0 < d n := by
    have h := (lt_div_iff₀ hm).1 hFar
    simpa only [zero_mul] using h
  have hNumer : |R| *m n+|S n| *m n < d n :=
    (div_lt_one hd).1 (by simpa only [add_div,mul_div_assoc] using hSmall)
  have hFirst : R*|r n| ≤ |R| *m n :=
    (mul_le_mul_of_nonneg_right (le_abs_self R) (abs_nonneg (r n))).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg R))
  have hSecond : S n*|s n| ≤ |S n| *m n :=
    (mul_le_mul_of_nonneg_right (le_abs_self (S n)) (abs_nonneg (s n))).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg (S n)))
  apply Set.disjoint_left.2
  intro z hzFirst hzSecond
  have hLeft : dist (c n) z ≤ R*|r n| := by
    simpa only [dist_comm] using Metric.mem_closedBall.1 hzFirst
  have hRight : dist z (a n) ≤ S n*|s n| := Metric.mem_closedBall.1 hzSecond
  have hTriangle : d n ≤ dist (c n) z+dist z (a n) :=
    dist_triangle (c n) z (a n)
  linarith only [hNumer,hFirst,hSecond,hLeft,hRight,hTriangle]

local notation "CI" => ChordInterval

variable {E H M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {η : ℝ} {N : ℕ} {P : PhysicalAffinePacking u η N}
  {roots : ι → NativeBubbleRootDatum form}

/-- At a ready original node, one fixed parent cut is simultaneously
disjoint from every current frontier cut outside its direct children.
The original forest itself supplies the path-incomparability cases. -/
theorem original_ready_parent_cut_disjoint_from_other_frontier_cuts
    (T : OriginalRescaledMatchedBubbleTrees P roots)
    (hNearest : NativeForestNearestRows T.forest)
    (done : Finset (Fin N)) (parent : Fin N) (hParent : parent ∉ done)
    (hClosed : ∀ i ∈ done,∀ child,T.forest.IsParent i child → child ∈ done)
    (hReady : ∀ child,T.forest.IsParent parent child → child ∈ done)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (R : Fin N → ℕ → ℝ)
    (hWidth : ∀ j,
      (j ∈ done ∧ ∀ p,T.forest.IsParent p j → p ∉ done) →
      ¬ T.forest.IsParent parent j →
      Tendsto (fun n ↦ R j n*
        max |P.scale j (σ n)| |P.scale parent (σ n)|/
          dist (P.center j (σ n)) (P.center parent (σ n))) atTop (𝓝 0))
    (B : ℝ) (parentCut : ℕ → Set ℂ) (oldCut : Fin N → ℕ → Set ℂ)
    (hParentSupport : ∀ᶠ n in atTop,∀ z ∈ parentCut n,
      dist z (P.center parent (σ n)) ≤ B*|P.scale parent (σ n)|)
    (hOldSupport : ∀ᶠ n in atTop,∀ j,
      (j ∈ done ∧ ∀ p,T.forest.IsParent p j → p ∉ done) →
      ∀ z ∈ oldCut j n,dist z (P.center j (σ n)) ≤ R j n*|P.scale j (σ n)|) :
    ∀ᶠ n in atTop,∀ j,
      (j ∈ done ∧ ∀ p,T.forest.IsParent p j → p ∉ done) →
      ¬ T.forest.IsParent parent j →
      Disjoint (parentCut n) (oldCut j n) := by
  classical
  have hr : ∀ᶠ n in atTop,P.scale parent (σ n) ≠ 0 :=
    hσ.tendsto_atTop.eventually (P.scale_nonzero parent)
  have hAll : ∀ᶠ n in atTop,∀ j,
      (j ∈ done ∧ ∀ p,T.forest.IsParent p j → p ∉ done) →
      ¬ T.forest.IsParent parent j →
      Disjoint (closedBall (P.center parent (σ n)) (B*|P.scale parent (σ n)|))
        (closedBall (P.center j (σ n)) (R j n*|P.scale j (σ n)|)) := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    by_cases hj : j ∈ done ∧ ∀ p,T.forest.IsParent p j → p ∉ done
    · by_cases hChild : T.forest.IsParent parent j
      · exact Eventually.of_forall fun _ _ hNot ↦ (hNot hChild).elim
      · rcases T.forest.processed_frontier_at_ready_node_cases
          done parent hParent hClosed hReady hj with hDirect | ⟨hNe,hNoJP,hNoPJ⟩
        · exact (hChild hDirect).elim
        · have hApart := (hNearest.path_incomparable_pair_distant hNe hNoJP hNoPJ).comp
            hσ.tendsto_atTop
          have hApart' : Tendsto
              (fun n ↦ dist (P.center parent (σ n)) (P.center j (σ n))/
                max |P.scale parent (σ n)| |P.scale j (σ n)|) atTop atTop := by
            simpa only [Function.comp_def,dist_comm,max_comm] using hApart
          have hWidth' : Tendsto
              (fun n ↦ R j n*max |P.scale parent (σ n)| |P.scale j (σ n)|/
                dist (P.center parent (σ n)) (P.center j (σ n))) atTop (𝓝 0) := by
            simpa only [dist_comm,max_comm] using hWidth j hj hChild
          exact (distant_fixed_growing_closed_balls_disjoint B hr hApart' hWidth').mono
            fun _ hSep _ _ ↦ hSep
    · exact Eventually.of_forall fun _ hFalse _ ↦ (hj hFalse).elim
  filter_upwards [hAll,hParentSupport,hOldSupport] with n hSep hNew hOld j hj hNot
  apply Set.disjoint_left.2
  intro z hzNew hzOld
  exact Set.disjoint_left.1 (hSep j hj hNot)
    (Metric.mem_closedBall.2 (hNew z hzNew))
    (Metric.mem_closedBall.2 (hOld j hj z hzOld))

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.distant_fixed_growing_closed_balls_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.distant_fixed_growing_closed_balls_disjoint

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_ready_parent_cut_disjoint_from_other_frontier_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_ready_parent_cut_disjoint_from_other_frontier_cuts
