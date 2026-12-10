module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalChildCutAbsorption
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalReadyParentCutSeparation
public import JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryCutSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The actual slow growing parent cut absorbs its original children and
remains disjoint from every retained frontier component. All supports
refer to the same original physical charts and parent function. The
hypotheses are the geometric support bounds and slow widths of the cut
construction, not a supplied absorption or disjointness conclusion. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "CI" => ChordInterval

/-- Two growing native radii are separated when both of their original
chart-weighted widths vanish. No positivity of either radius is needed. -/
theorem distant_growing_closed_balls_disjoint
    {c a : ℕ → ℂ} {r s U V : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop,r n ≠ 0)
    (hApart : Tendsto (fun n ↦ dist (c n) (a n)/max |r n| |s n|)
      atTop atTop)
    (hU : Tendsto (fun n ↦ U n*max |r n| |s n|/dist (c n) (a n))
      atTop (𝓝 0))
    (hV : Tendsto (fun n ↦ V n*max |r n| |s n|/dist (c n) (a n))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      Disjoint (closedBall (c n) (U n*|r n|))
        (closedBall (a n) (V n*|s n|)) := by
  let m (n : ℕ) := max |r n| |s n|
  let d (n : ℕ) := dist (c n) (a n)
  have hAbs (S : ℕ → ℝ)
      (hS : Tendsto (fun n ↦ S n*max |r n| |s n|/dist (c n) (a n))
        atTop (𝓝 0)) :
      Tendsto (fun n ↦ |S n| *m n/d n) atTop (𝓝 0) := by
    have hEq : (fun n ↦ |S n*max |r n| |s n|/dist (c n) (a n)|) =
        (fun n ↦ |S n| *m n/d n) := by
      funext n
      rw [abs_div,abs_mul,
        abs_of_nonneg ((abs_nonneg (r n)).trans (le_max_left _ _)),
        abs_of_nonneg dist_nonneg]
    have h := hS.abs
    rw [abs_zero,hEq] at h
    exact h
  have hTotal := (hAbs U hU).add (hAbs V hV)
  simp only [add_zero] at hTotal
  filter_upwards [hr,hApart.eventually_gt_atTop 0,
    hTotal.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
    with n hn hFar hSmall
  have hm : 0 < m n := (abs_pos.2 hn).trans_le (le_max_left _ _)
  have hd : 0 < d n := by
    have h := (lt_div_iff₀ hm).1 hFar
    simpa only [zero_mul] using h
  have hNumer : |U n| *m n+|V n| *m n < d n :=
    (div_lt_one hd).1 (by simpa only [add_div] using hSmall)
  have hFirst : U n*|r n| ≤ |U n| *m n :=
    (mul_le_mul_of_nonneg_right (le_abs_self (U n)) (abs_nonneg (r n))).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg (U n)))
  have hSecond : V n*|s n| ≤ |V n| *m n :=
    (mul_le_mul_of_nonneg_right (le_abs_self (V n)) (abs_nonneg (s n))).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg (V n)))
  apply Set.disjoint_left.2
  intro z hzFirst hzSecond
  have hLeft : dist (c n) z ≤ U n*|r n| := by
    simpa only [dist_comm] using Metric.mem_closedBall.1 hzFirst
  have hRight : dist z (a n) ≤ V n*|s n| := Metric.mem_closedBall.1 hzSecond
  have hTriangle : d n ≤ dist (c n) z+dist z (a n) :=
    dist_triangle (c n) z (a n)
  linarith only [hNumer,hFirst,hSecond,hLeft,hRight,hTriangle]

variable {E H M ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {η : ℝ} {N : ℕ} {P : PhysicalAffinePacking u η N}
  {roots : ι → NativeBubbleRootDatum form}

/-- A ready original parent's growing cut is disjoint from every
retained frontier cut. The new schedule comes from the all-chart
diagonal and each old schedule retains its earlier weighted limit. -/
theorem original_ready_growing_parent_cut_disjoint_from_other_frontier_cuts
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
    (B : ℕ → ℝ)
    (hNewWidth : ∀ j,parent ≠ j →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent →
      Tendsto (fun n ↦ B n*
        max |P.scale parent (σ n)| |P.scale j (σ n)|/
          dist (P.center parent (σ n)) (P.center j (σ n))) atTop (𝓝 0))
    (parentCut : ℕ → Set ℂ) (oldCut : Fin N → ℕ → Set ℂ)
    (hParentSupport : ∀ᶠ n in atTop,∀ z ∈ parentCut n,
      dist z (P.center parent (σ n)) ≤ B n*|P.scale parent (σ n)|)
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
      Disjoint (closedBall (P.center parent (σ n)) (B n*|P.scale parent (σ n)|))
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
          exact (distant_growing_closed_balls_disjoint hr hApart'
            (hNewWidth j (Ne.symm hNe) hNoPJ hNoJP) hWidth').mono
              fun _ hSep _ _ ↦ hSep
    · exact Eventually.of_forall fun _ hFalse _ ↦ (hj hFalse).elim
  filter_upwards [hAll,hParentSupport,hOldSupport] with n hSep hNew hOld j hj hNot
  apply Set.disjoint_left.2
  intro z hzNew hzOld
  exact Set.disjoint_left.1 (hSep j hj hNot)
    (Metric.mem_closedBall.2 (hNew z hzNew))
    (Metric.mem_closedBall.2 (hOld j hj z hzOld))

/-- Every direct-child cut lies in the full physical ball of a parent
radius tending to infinity. This is derived from the actual parent rows
and the children's relative support widths on the same strict clock. -/
theorem original_child_cuts_eventually_in_growing_parent_ball
    (T : OriginalRescaledMatchedBubbleTrees P roots) (parent : Fin N)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (radius : ℕ → ℝ) (hRadius : Tendsto radius atTop atTop)
    (oldRadius : Fin N → ℕ → ℝ)
    (hWidth : ∀ child,T.forest.IsParent parent child →
      Tendsto (fun n ↦ oldRadius child n*|P.scale child (σ n)|/
        |P.scale parent (σ n)|) atTop (𝓝 0))
    (oldCut : Fin N → ℕ → Set ℂ)
    (hSupport : ∀ child,T.forest.IsParent parent child →
      ∀ᶠ n in atTop,∀ z ∈ oldCut child n,
        dist z (P.center child (σ n)) ≤ oldRadius child n*|P.scale child (σ n)|) :
    ∀ᶠ n in atTop,∀ child,T.forest.IsParent parent child →
      ∀ z ∈ oldCut child n,
        dist z (P.center parent (σ n)) < radius n*|P.scale parent (σ n)| := by
  classical
  let J := {j : Fin N // T.forest.IsParent parent j}
  let q (j : J) := Classical.choose j.property
  have hParent (j : J) : T.forest.parent j.val = some (parent,q j) :=
    Classical.choose_spec j.property
  let cut (j : J) (n : ℕ) : Set ℂ :=
    planeRescale (P.center parent (σ n)) (P.scale parent (σ n)) ⁻¹' oldCut j.val n
  have hNativeSupport : ∀ j : J,∀ᶠ n in atTop,∀ z ∈ cut j n,
      dist (planeRescale (P.center parent (σ n)) (P.scale parent (σ n)) z)
        (P.center j.val (σ n)) ≤ oldRadius j.val n*|P.scale j.val (σ n)| := by
    intro j
    filter_upwards [hSupport j.val j.property] with n hn z hz
    exact hn _ hz
  obtain ⟨B,_hB,hBound⟩ :=
    original_parent_child_cuts_eventually_in_fixed_ball T parent
      (fun j : J ↦ j.val) q hParent σ hσ (fun j : J ↦ oldRadius j.val)
      (fun j ↦ hWidth j.val j.property) cut hNativeSupport
  filter_upwards [hBound B le_rfl,hRadius.eventually_ge_atTop B,
    hσ.tendsto_atTop.eventually (P.scale_nonzero parent)]
    with n hn hBn hScale child hChild z hz
  let v : ℂ := (z-P.center parent (σ n))/(P.scale parent (σ n):ℂ)
  have hScale' : (P.scale parent (σ n):ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hScale
  have hCancel : (P.scale parent (σ n):ℂ)*v = z-P.center parent (σ n) := by
    dsimp only [v]
    field_simp [hScale']
  have hV : planeRescale (P.center parent (σ n)) (P.scale parent (σ n)) v = z := by
    rw [planeRescale,Complex.real_smul,hCancel]
    abel
  have hMem : v ∈ cut ⟨child,hChild⟩ n := by
    change planeRescale (P.center parent (σ n)) (P.scale parent (σ n)) v ∈ oldCut child n
    rwa [hV]
  have hv := hn (⟨child,hChild⟩ : J) v hMem
  have hDist : dist z (P.center parent (σ n)) =
      |P.scale parent (σ n)| * ‖v‖ := by
    rw [← hV,dist_eq_norm,planeRescale,Complex.real_smul,add_sub_cancel_left,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [hDist,mul_comm (radius n)]
  exact mul_lt_mul_of_pos_left (hv.trans_le hBn) (abs_pos.2 hScale)

/-- The actual child supports are absorbed by the entire lower
native rectangle, including its seam. The literal edge, sign and small
physical width are direct outputs of the original node shape and schedule. -/
theorem original_child_cuts_eventually_in_growing_lower_rectangle
    (T : OriginalRescaledMatchedBubbleTrees P roots) (parent : Fin N)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (radius : ℕ → ℝ) (hRadius : Tendsto radius atTop atTop)
    (oldRadius : Fin N → ℕ → ℝ)
    (hWidth : ∀ child,T.forest.IsParent parent child →
      Tendsto (fun n ↦ oldRadius child n*|P.scale child (σ n)|/
        |P.scale parent (σ n)|) atTop (𝓝 0))
    (oldCut : Fin N → ℕ → Set ℂ)
    (hSupport : ∀ child,T.forest.IsParent parent child →
      ∀ᶠ n in atTop,∀ z ∈ oldCut child n,
        dist z (P.center child (σ n)) ≤ oldRadius child n*|P.scale child (σ n)|)
    (hLiteral : ∀ᶠ n in atTop,(P.center parent (σ n)).im = 0)
    (hSign : ∀ᶠ n in atTop,0 ≤ P.scale parent (σ n))
    (hSmall : Tendsto (fun n ↦ radius n*|P.scale parent (σ n)|) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∀ child,T.forest.IsParent parent child →
      ∀ z ∈ oldCut child n,z.im ∈ Icc (0:ℝ) 1 →
        (stripParameter z.re,chordParameter z.im) ∈
          Icc (stripParameter ((P.center parent (σ n)).re-P.scale parent (σ n)*radius n))
            (stripParameter ((P.center parent (σ n)).re+P.scale parent (σ n)*radius n)) ×ˢ
          Iic (chordParameter (P.scale parent (σ n)*radius n)) := by
  have hBall := original_child_cuts_eventually_in_growing_parent_ball
    T parent σ hσ radius hRadius oldRadius hWidth oldCut hSupport
  filter_upwards [hBall,hLiteral,hSign,hRadius.eventually_ge_atTop 0,
    hSmall.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
    with n hn he hs hR hSize child hChild z hz hStrip
  have hCut : P.scale parent (σ n)*radius n ∈ Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg hs hR,?_⟩
    have h := hSize.le
    simpa only [abs_of_nonneg hs,mul_comm] using h
  have hCenter : P.center parent (σ n) = ((P.center parent (σ n)).re:ℂ) := by
    apply Complex.ext <;> simp [he]
  apply native_lower_ball_mem_cut hCut hStrip
  rw [← hCenter]
  simpa only [abs_of_nonneg hs,mul_comm] using
    (hn child hChild z hz).le

/-- The actual child supports are absorbed by the entire upper
native rectangle, including its seam. The literal edge, sign and small
physical width are direct outputs of the original node shape and schedule. -/
theorem original_child_cuts_eventually_in_growing_upper_rectangle
    (T : OriginalRescaledMatchedBubbleTrees P roots) (parent : Fin N)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (radius : ℕ → ℝ) (hRadius : Tendsto radius atTop atTop)
    (oldRadius : Fin N → ℕ → ℝ)
    (hWidth : ∀ child,T.forest.IsParent parent child →
      Tendsto (fun n ↦ oldRadius child n*|P.scale child (σ n)|/
        |P.scale parent (σ n)|) atTop (𝓝 0))
    (oldCut : Fin N → ℕ → Set ℂ)
    (hSupport : ∀ child,T.forest.IsParent parent child →
      ∀ᶠ n in atTop,∀ z ∈ oldCut child n,
        dist z (P.center child (σ n)) ≤ oldRadius child n*|P.scale child (σ n)|)
    (hLiteral : ∀ᶠ n in atTop,(P.center parent (σ n)).im = 1)
    (hSign : ∀ᶠ n in atTop,P.scale parent (σ n) ≤ 0)
    (hSmall : Tendsto (fun n ↦ radius n*|P.scale parent (σ n)|) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∀ child,T.forest.IsParent parent child →
      ∀ z ∈ oldCut child n,z.im ∈ Icc (0:ℝ) 1 →
        (stripParameter z.re,chordParameter z.im) ∈
          Icc (stripParameter ((P.center parent (σ n)).re-(-P.scale parent (σ n))*radius n))
            (stripParameter ((P.center parent (σ n)).re+(-P.scale parent (σ n))*radius n)) ×ˢ
          Ici (chordParameter (1-(-P.scale parent (σ n))*radius n)) := by
  have hBall := original_child_cuts_eventually_in_growing_parent_ball
    T parent σ hσ radius hRadius oldRadius hWidth oldCut hSupport
  filter_upwards [hBall,hLiteral,hSign,hRadius.eventually_ge_atTop 0,
    hSmall.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
    with n hn he hs hR hSize child hChild z hz hStrip
  have hCut : (-P.scale parent (σ n))*radius n ∈ Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg (neg_nonneg.2 hs) hR,?_⟩
    have h := hSize.le
    simpa only [abs_of_nonpos hs,mul_comm] using h
  have hCenter : P.center parent (σ n) = ((P.center parent (σ n)).re:ℂ)+Complex.I := by
    apply Complex.ext <;> simp [he]
  apply native_upper_ball_mem_cut hCut hStrip
  rw [← hCenter]
  simpa only [abs_of_nonpos hs,mul_comm] using
    (hn child hChild z hz).le

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.distant_growing_closed_balls_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.distant_growing_closed_balls_disjoint

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_ready_growing_parent_cut_disjoint_from_other_frontier_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_ready_growing_parent_cut_disjoint_from_other_frontier_cuts

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_child_cuts_eventually_in_growing_parent_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_child_cuts_eventually_in_growing_parent_ball

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_child_cuts_eventually_in_growing_lower_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_child_cuts_eventually_in_growing_lower_rectangle

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_child_cuts_eventually_in_growing_upper_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_child_cuts_eventually_in_growing_upper_rectangle
