module

public import JainFirst.Unconditional.ContinuationLevelClass.ActualParentReadbackAfterApproximatePatches
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestAntichainFootprintSeparation
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-!
# Original parent readback outside every current frontier cut

A complement in a finite postorder construction differs from the original
map on incomparable frontier cuts as well as direct-child cuts. Compact
tests in the original parent chart avoid both kinds of supports: actual
child attachment and relative-width limits handle the direct children,
while original path incomparability and the all-chart slow-cut schedule
handle the remaining frontier nodes. The exterior comparison is required
only outside the union of ALL current frontier supports.

The original moving boundary tracks, forest, map, and supplied strict
clock are retained. The modified square is merely continuous; no
differential equation or maximality assertion is imposed on it.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

private theorem distant_growing_support_avoids_fixed_affine_test
    {c a : ℕ → ℂ} {r s R : ℕ → ℝ} {A : Set ℂ}
    (hA : Bornology.IsBounded A)
    (hr : ∀ᶠ n in atTop,r n ≠ 0)
    (hApart : Tendsto (fun n ↦ dist (c n) (a n)/max |r n| |s n|)
      atTop atTop)
    (hWidth : Tendsto (fun n ↦
      R n*max |r n| |s n|/dist (c n) (a n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∀ z ∈ A,
      R n*|s n| < dist (StableExtraction.planeRescale (c n) (r n) z) (a n) := by
  obtain ⟨B,hB,hBound⟩ := hA.exists_pos_norm_le
  let m (n : ℕ) := max |r n| |s n|
  let d (n : ℕ) := dist (c n) (a n)
  have hRecip : Tendsto (fun n ↦ m n/d n) atTop (𝓝 0) := by
    simpa only [m,d,Function.comp_def,inv_div] using
      tendsto_inv_atTop_zero.comp hApart
  have hAbsEq : (fun n ↦ |R n*max |r n| |s n|/dist (c n) (a n)|) =
      (fun n ↦ |R n| *m n/d n) := by
    funext n
    rw [abs_div,abs_mul,
      abs_of_nonneg ((abs_nonneg (r n)).trans (le_max_left _ _)),
      abs_of_nonneg dist_nonneg]
  have hAbs := hWidth.abs
  rw [abs_zero,hAbsEq] at hAbs
  have hTotal := (hRecip.const_mul B).add hAbs
  simp only [mul_zero,add_zero] at hTotal
  filter_upwards [hr,hApart.eventually_gt_atTop 0,
    hTotal.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
    with n hn hFar hSmall z hz
  have hm : 0 < m n := (abs_pos.2 hn).trans_le (le_max_left _ _)
  have hd : 0 < d n := by
    have h := (lt_div_iff₀ hm).1 hFar
    simpa only [zero_mul] using h
  have hNumer : B*m n+|R n| *m n < d n :=
    (div_lt_one hd).1 (by simpa only [add_div,mul_div_assoc] using hSmall)
  have hDisp : dist (c n) (StableExtraction.planeRescale (c n) (r n) z) ≤ B*m n := by
    have hEq : dist (c n) (StableExtraction.planeRescale (c n) (r n) z) =
        |r n| *‖z‖ := by
      rw [dist_comm,dist_eq_norm,StableExtraction.planeRescale,Complex.real_smul,
        add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ = |r n| *‖z‖ := hEq
      _ ≤ |r n| *B := mul_le_mul_of_nonneg_left (hBound z hz) (abs_nonneg _)
      _ ≤ m n*B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB.le
      _ = B*m n := mul_comm _ _
  have hCut : R n*|s n| ≤ |R n| *m n :=
    (mul_le_mul_of_nonneg_right (le_abs_self (R n)) (abs_nonneg (s n))).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg (R n)))
  have hTri : d n ≤
      dist (c n) (StableExtraction.planeRescale (c n) (r n) z)+
        dist (StableExtraction.planeRescale (c n) (r n) z) (a n) :=
    dist_triangle (c n) (StableExtraction.planeRescale (c n) (r n) z) (a n)
  linarith only [hNumer,hDisp,hCut,hTri]

local notation "CI" => ChordInterval
local notation "L" => Complex.equivRealProdCLM
local notation "aff" => StableExtraction.planeRescale

variable {E H M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {η : ℝ} {N : ℕ} {P : PhysicalAffinePacking u η N}
  {roots : ι → NativeBubbleRootDatum form}

/-- The actual original parent has the same uniform readback on every
good compact test after changes supported at its direct children and
at original path-incomparable frontier nodes. The global exterior
estimate is only outside all frontier supports. -/
theorem original_parent_compact_reads_after_frontier_changes
    (T : OriginalRescaledMatchedBubbleTrees P roots)
    (hNearest : NativeForestNearestRows T.forest) (parent : Fin N)
    (frontier : Set (Fin N))
    (hFrontier : ∀ j ∈ frontier,
      (∃ q,T.forest.parent j = some (parent,q)) ∨
      (j ≠ parent ∧
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent ∧
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (R : Fin N → ℕ → ℝ)
    (hChildWidth : ∀ j ∈ frontier,∀ q,T.forest.parent j = some (parent,q) →
      Tendsto (fun n ↦ R j n*|P.scale j (σ n)|/|P.scale parent (σ n)|)
        atTop (𝓝 0))
    (hDistantWidth : ∀ j ∈ frontier,j ≠ parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j →
      Tendsto (fun n ↦ R j n*
        max |P.scale j (σ n)| |P.scale parent (σ n)|/
          dist (P.center j (σ n)) (P.center parent (σ n))) atTop (𝓝 0))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (w : ℕ → C(CI × CI,M))
    (hOutside : ∀ᶠ n in atTop,∀ z : ℂ,L z ∈ Floer.closedStrip →
      (∀ j ∈ frontier,R j n*|P.scale j (σ n)| < dist z (P.center j (σ n))) →
        dist (signedStripPhysicalMap (w n) (L z))
          (stripMap (u (P.subsequence (σ n))).map (L z)) ≤ ε n)
    {A : Set ℂ} (hA : IsCompact A)
    (hAS : A ⊆ P.domain parent \ (P.attachment parent : Set ℂ)) :
    TendstoUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (w n)
        (L (aff (P.center parent (σ n)) (P.scale parent (σ n)) z)))
      (P.map parent) atTop A := by
  classical
  have hNative := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).1
    (((T.maps parent).refine hσ).values.mono hAS)
  obtain ⟨m,hm⟩ :=
    (compact_subset_eventually_trimmedBubbleDomain hA (P.attachment parent) hAS).exists
  have hInside : ∀ᶠ n in atTop,∀ z ∈ A,
      L (aff (P.center parent (σ n)) (P.scale parent (σ n)) z) ∈ Floer.closedStrip := by
    filter_upwards [hσ.tendsto_atTop.eventually (P.native_test m parent)]
      with n hn z hz
    apply hn
    exact ⟨_,⟨z,hm hz,by simp only [StableExtraction.planeRescale,Complex.real_smul]⟩,rfl⟩
  have hr : ∀ᶠ n in atTop,P.scale parent (σ n) ≠ 0 :=
    hσ.tendsto_atTop.eventually (P.scale_nonzero parent)
  have hSep : ∀ᶠ n in atTop,∀ j ∈ frontier,∀ z ∈ A,
      R j n*|P.scale j (σ n)| <
        dist (aff (P.center parent (σ n)) (P.scale parent (σ n)) z)
          (P.center j (σ n)) := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    by_cases hj : j ∈ frontier
    · rcases hFrontier j hj with ⟨q,hParent⟩ | ⟨hNe,hNoJP,hNoPJ⟩
      · have hAt := (T.forest.parent_site hParent).2.2.2.1.comp hσ.tendsto_atTop
        have hAvoid := actual_affine_child_patch_separated_from_fixed_parent_test
          hA (fun hq ↦ (hAS hq).2 (T.forest.parent_site hParent).1)
          hr hAt (hChildWidth j hj q hParent)
        exact hAvoid.mono fun _ hn _ ↦ hn
      · have hApart := (hNearest.path_incomparable_pair_distant hNe hNoJP hNoPJ).comp
          hσ.tendsto_atTop
        have hApart' : Tendsto
            (fun n ↦ dist (P.center parent (σ n)) (P.center j (σ n))/
              max |P.scale parent (σ n)| |P.scale j (σ n)|) atTop atTop := by
          simpa only [Function.comp_def,dist_comm,max_comm] using hApart
        have hWidth' : Tendsto
            (fun n ↦ R j n*max |P.scale parent (σ n)| |P.scale j (σ n)|/
              dist (P.center parent (σ n)) (P.center j (σ n))) atTop (𝓝 0) := by
          simpa only [dist_comm,max_comm] using
            hDistantWidth j hj hNe hNoJP hNoPJ
        exact (distant_growing_support_avoids_fixed_affine_test
          hA.isBounded hr hApart' hWidth').mono fun _ hn _ ↦ hn
    · exact Eventually.of_forall fun _ hFalse ↦ (hj hFalse).elim
  rw [Metric.tendstoUniformlyOn_iff] at hNative ⊢
  intro δ hδ
  filter_upwards [hOutside,hInside,hSep,hNative (δ/2) (half_pos hδ),
    hε.eventually (Iio_mem_nhds (half_pos hδ))]
    with n hOut hIn hAvoid hClose hError z hz
  have hPatch := hOut _ (hIn z hz) (fun j hj ↦ hAvoid j hj z hz)
  have hLimit := hClose z hz
  dsimp only [nativeOriginalPhysicalAffineMap,Function.comp_apply] at hLimit
  have hTri := dist_triangle (P.map parent z)
    (stripMap (u (P.subsequence (σ n))).map
      (L (aff (P.center parent (σ n)) (P.scale parent (σ n)) z)))
    (signedStripPhysicalMap (w n)
      (L (aff (P.center parent (σ n)) (P.scale parent (σ n)) z)))
  rw [dist_comm (stripMap (u (P.subsequence (σ n))).map
    (L (aff (P.center parent (σ n)) (P.scale parent (σ n)) z)))] at hTri
  exact hTri.trans_lt (by linarith only [hLimit,hPatch,hError])

/-- Same-clock locally uniform convergence away from the unchanged
original parent attachments. This is the finite-frontier version of
the child-only exterior comparison theorem. It does not assert
convergence at an attachment or impose a PDE on the complement. -/
theorem original_parent_values_away_after_frontier_changes
    (T : OriginalRescaledMatchedBubbleTrees P roots)
    (hNearest : NativeForestNearestRows T.forest) (parent : Fin N)
    (frontier : Set (Fin N))
    (hFrontier : ∀ j ∈ frontier,
      (∃ q,T.forest.parent j = some (parent,q)) ∨
      (j ≠ parent ∧
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent ∧
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (R : Fin N → ℕ → ℝ)
    (hChildWidth : ∀ j ∈ frontier,∀ q,T.forest.parent j = some (parent,q) →
      Tendsto (fun n ↦ R j n*|P.scale j (σ n)|/|P.scale parent (σ n)|)
        atTop (𝓝 0))
    (hDistantWidth : ∀ j ∈ frontier,j ≠ parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j →
      Tendsto (fun n ↦ R j n*
        max |P.scale j (σ n)| |P.scale parent (σ n)|/
          dist (P.center j (σ n)) (P.center parent (σ n))) atTop (𝓝 0))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (w : ℕ → C(CI × CI,M))
    (hOutside : ∀ᶠ n in atTop,∀ z : ℂ,L z ∈ Floer.closedStrip →
      (∀ j ∈ frontier,R j n*|P.scale j (σ n)| < dist z (P.center j (σ n))) →
        dist (signedStripPhysicalMap (w n) (L z))
          (stripMap (u (P.subsequence (σ n))).map (L z)) ≤ ε n) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (w n)
        (L (aff (P.center parent (σ n)) (P.scale parent (σ n)) z)))
      (P.map parent) atTop (P.domain parent \ (P.attachment parent : Set ℂ)) := by
  have hS : IsClosed (P.domain parent) := by
    rcases P.domain_native parent with h | h
    · rw [h]; exact isClosed_univ
    · rw [h]; exact isClosed_le continuous_const Complex.continuous_im
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro δ hδ x hx
  have hF : IsOpen ((P.attachment parent : Set ℂ)ᶜ) :=
    (P.attachment parent).finite_toSet.isClosed.isOpen_compl
  obtain ⟨b,hb,hbF⟩ := Metric.mem_nhds_iff.1 (hF.mem_nhds hx.2)
  let A := P.domain parent ∩ closedBall x (b/2)
  have hA : IsCompact A := (isCompact_closedBall x (b/2)).inter_left hS
  have hAS : A ⊆ P.domain parent \ (P.attachment parent : Set ℂ) :=
    fun z hz ↦ ⟨hz.1,hbF (mem_ball.2 ((mem_closedBall.1 hz.2).trans_lt (half_lt_self hb)))⟩
  have hAnear : A ∈ 𝓝[P.domain parent \ (P.attachment parent : Set ℂ)] x :=
    inter_mem (mem_of_superset self_mem_nhdsWithin sdiff_subset)
      (nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hb)))
  have h := original_parent_compact_reads_after_frontier_changes
    T hNearest parent frontier hFrontier σ hσ R hChildWidth hDistantWidth
    ε hε w hOutside hA hAS
  exact ⟨A,hAnear,Metric.tendstoUniformlyOn_iff.1 h δ hδ⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_parent_compact_reads_after_frontier_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_parent_compact_reads_after_frontier_changes

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_parent_values_away_after_frontier_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_parent_values_away_after_frontier_changes
