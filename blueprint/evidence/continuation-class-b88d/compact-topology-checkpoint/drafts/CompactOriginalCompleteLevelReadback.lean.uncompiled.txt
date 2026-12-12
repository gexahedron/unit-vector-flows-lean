module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootCutLevelWindows
public import JainFirst.Unconditional.ContinuationLevelClass.ActualParentCutShrinking
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteExtraction

import all JainFirst.StripCompactnessRescaling

/-!
# Original compact levels of a completed continuous forest complement

The original compact window packet supplies the filled maps and every
finite puncture set. Full root cuts at the same level shrink to their
literal sites; cuts at every other level leave bounded tests by the
original ordered-center divergence. The final-state exterior estimate
then transfers the original off-site readback to the same complement.
No equation is imposed on the complement and no puncture is discarded.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness StripPrism EquationPassage
  ContinuationCentralEquationPassage ContinuationRemovable
  ContinuationCentralSmallEnergy StableExtraction JainFirst.Analysis
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E : Type} [Fintype E]
  {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}

namespace CompactActualForestPacking

variable (A : CompactActualForestPacking W)

open ContinuationLevelClass

private theorem level_physical_translate (shift : ℝ) (x : R2) :
    L ((shift:ℂ)+LInv x) = x+(shift,0) := by
  rw [map_add,ContinuousLinearEquiv.apply_symm_apply]
  change (shift,0)+x = x+(shift,0)
  exact add_comm _ _

private theorem realProd_dist_le_complex_dist (z w : ℂ) :
    dist (L z) (L w) ≤ dist z w := by
  change dist (Complex.equivRealProd z) (Complex.equivRealProd w) ≤ dist z w
  simpa only [NNReal.coe_one,one_mul] using
    Complex.lipschitz_equivRealProd.dist_le_mul z w

/-- Every prescribed compact filled level is continuous on the entire
closed strip. Its original values converge on the same strict packing
clock away from precisely its stored finite puncture set. -/
theorem filled_level_values_off_after_refinement
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (j : Fin (W.length+1)) :
    ContinuousOn (W.filled j) Floer.closedStrip ∧
    TendstoLocallyUniformlyOn
      (fun n x ↦ stripMap (u (A.packing.subsequence (σ n))).map
        (x+(W.ordered.centre j (A.τ (A.retains.select (σ n))),0)))
      (W.filled j) atTop
      (Floer.closedStrip \ (W.punctures j : Set R2)) := by
  have hWindow (seq : ℕ → ℕ) (center : ℕ → ℝ) :
      selectedBubbleWindowMap u seq center =
        fun n x ↦ stripMap (u (seq n)).map (x+(center n,0)) := by
    funext n x
    exact selectedBubbleWindowMap_eq u seq center n x
  have hCont : ContinuousOn (W.filled j) Floer.closedStrip := by
    by_cases hj : j = W.ordered.zeroIndex
    · simpa only [CompactForestLevelReadback.filled,hj,dite_true]
        using W.centralRemoval.smooth.continuousOn
    · simpa only [CompactForestLevelReadback.filled,hj,dite_false]
        using (W.endPackets ⟨j,hj⟩).2.1.smooth.continuousOn
  have hEq : EqOn (W.filled j) (W.limit j)
      (Floer.closedStrip \ (W.punctures j : Set R2)) := by
    by_cases hj : j = W.ordered.zeroIndex
    · simpa only [CompactForestLevelReadback.filled,CompactForestLevelReadback.limit,
        CompactForestLevelReadback.punctures,hj,dite_true]
        using W.centralRemoval.eq_off
    · simpa only [CompactForestLevelReadback.filled,CompactForestLevelReadback.limit,
        CompactForestLevelReadback.punctures,hj,dite_false]
        using (W.endPackets ⟨j,hj⟩).2.1.eq_off
  have hValues := ((A.native_windows j).refine hσ).values_off.congr_right hEq.symm
  refine ⟨hCont,?_⟩
  simpa only [hWindow,Function.comp_apply] using hValues

variable
  {T : OriginalRescaledMatchedBubbleTrees A.packing W.roots}
  {lo hi : Set (Dart E → UnitSphere)}
  {hLo : ∀ r,(W.roots r).lower ⊆ lo} {hHi : ∀ r,(W.roots r).upper ⊆ hi}
  {hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo}
  {hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi}
  {σ : ℕ → ℕ}
  (S : CoefficientForestCutState A.actual T hLo hHi hOriginalLo hOriginalHi
    Finset.univ σ)

local notation "shift" j:max n:max =>
  W.ordered.centre j (A.τ (A.retains.select (σ n)))
local notation "cut" k:max n:max =>
  originalForestPhysicalCut A.actual σ S.radius k n

private theorem complete_root_frontier (k : Fin A.size)
    (hk : T.forest.parent k = none) :
    k ∈ (Finset.univ : Finset (Fin A.size)) ∧
      ∀ parent,T.forest.IsParent parent k →
        parent ∉ (Finset.univ : Finset (Fin A.size)) := by
  refine ⟨Finset.mem_univ _,?_⟩
  intro parent ⟨q,hq⟩
  rw [hk] at hq
  cases hq

/-- Full cuts at every different original level eventually avoid each
bounded test in the present level. None of those roots is discarded. -/
theorem complete_state_other_level_cuts_avoid_bounded_test
    (j : Fin (W.length+1)) {C : Set R2} (hC : Bornology.IsBounded C) :
    ∀ᶠ n in atTop,∀ k,T.forest.parent k = none →
      (A.payload.root k).1 ≠ j →
      ∀ x ∈ C,(shift j n:ℂ)+LInv x ∉ cut k n := by
  classical
  obtain ⟨R₀,_hR₀,hWindows⟩ := S.root_cuts_inside_original_level_windows
  obtain ⟨B₀,_hB₀,hBound⟩ := hC.exists_pos_norm_le
  have hOrder (i k : Fin (W.length+1)) (hik : i < k) :
      Tendsto (fun n ↦ W.ordered.centre k (A.τ n)-
        W.ordered.centre i (A.τ n)) atTop atTop :=
    (W.ordered.divergence i k hik).comp A.strict.tendsto_atTop
  refine Filter.eventually_all.2 fun k ↦ ?_
  by_cases hRoot : T.forest.parent k = none
  · by_cases hLevel : (A.payload.root k).1 = j
    · exact Eventually.of_forall fun _ _ hNe ↦ (hNe hLevel).elim
    · have hGap : Tendsto (fun n ↦
          |shift (A.payload.root k).1 n-shift j n|) atTop atTop := by
        have hSelect := A.retains.select_strict.comp S.clock_strict
        obtain hlt | hlt := lt_or_gt_of_ne hLevel
        · have h := tendsto_abs_atTop_atTop.comp
            ((hOrder _ _ hlt).comp hSelect.tendsto_atTop)
          simpa only [Function.comp_def,abs_sub_comm] using h
        · have h := tendsto_abs_atTop_atTop.comp
            ((hOrder _ _ hlt).comp hSelect.tendsto_atTop)
          simpa only [Function.comp_def] using h
      filter_upwards [hGap.eventually_gt_atTop (R₀+B₀),hWindows R₀ le_rfl]
        with n hFar hWin _ _ x hx hCut
      have hw := hWin k hRoot _ hCut
      have hw' : |x.1+shift j n-shift (A.payload.root k).1 n| < R₀ := by
        simpa only [Complex.add_re,Complex.ofReal_re,
          Complex.equivRealProdCLM_symm_apply_re,Function.comp_apply,add_comm] using hw
      have hxnorm : |x.1| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using norm_fst_le x
      have hxre : |x.1| ≤ B₀ := hxnorm.trans (hBound x hx)
      have hTri := norm_sub_le x.1
        (x.1+shift j n-shift (A.payload.root k).1 n)
      rw [show x.1-(x.1+shift j n-shift (A.payload.root k).1 n) =
        shift (A.payload.root k).1 n-shift j n by ring] at hTri
      simp only [Real.norm_eq_abs] at hTri
      linarith
  · exact Eventually.of_forall fun _ hFalse ↦ (hRoot hFalse).elim

/-- W full final root cut, including a signed rectangle seam, shrinks
to its exact root site in that original level's physical coordinates. -/
theorem complete_state_root_cut_shrinks_in_level
    (j : Fin (W.length+1)) (k : Fin A.size)
    (hRoot : T.forest.parent k = none) (hLevel : (A.payload.root k).1 = j) :
    ∀ δ > 0,∀ᶠ n in atTop,∀ x : R2,
      (shift j n:ℂ)+LInv x ∈ cut k n →
        dist x (A.payload.root k).2.val < δ := by
  have hFront := complete_root_frontier A k hRoot
  have hAt : Tendsto (fun n ↦
      (A.packing.center k (σ n)-(shift j n:ℂ))/(1:ℂ))
      atTop (𝓝 (LInv (A.payload.root k).2.val)) := by
    simpa only [Function.comp_def,hLevel,div_one] using
      (A.actual.shapes.anchors.anchor k).1.comp S.clock_strict.tendsto_atTop
  have hWidth : Tendsto (fun n ↦
      ((2*S.radius k n)*|A.packing.scale k (σ n)|)/|(1:ℝ)|)
      atTop (𝓝 0) := by
    simpa only [abs_one,div_one,mul_zero,mul_assoc] using
      (S.physical_small k hFront).const_mul 2
  intro δ hδ
  have hShrink := actual_affine_child_support_shrinks_to_attachment
    (Eventually.of_forall fun _ ↦ one_ne_zero) hAt hWidth δ hδ
  filter_upwards [hShrink,S.support] with n hn hSupp x hx
  have hSmall : dist (LInv x) (LInv (A.payload.root k).2.val) < δ :=
    hn (LInv x) (by
      simpa only [planeRescale,one_smul] using hSupp k hFront _ hx)
  have hMetric := realProd_dist_le_complex_dist (LInv x) (LInv (A.payload.root k).2.val)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hMetric
  exact hMetric.trans_lt hSmall

/-- Every compact test avoiding the exact original level sites eventually
avoids every full final root cut, including all roots at other levels. -/
theorem complete_state_root_cuts_avoid_compact_test
    (j : Fin (W.length+1)) {C : Set R2} (hC : IsCompact C)
    (hCF : C ⊆ Floer.closedStrip \ (W.punctures j : Set R2)) :
    ∀ᶠ n in atTop,∀ k,T.forest.parent k = none →
      ∀ x ∈ C,(shift j n:ℂ)+LInv x ∉ cut k n := by
  classical
  have hOther := A.complete_state_other_level_cuts_avoid_bounded_test S j hC.isBounded
  refine Filter.eventually_all.2 fun k ↦ ?_
  by_cases hRoot : T.forest.parent k = none
  · by_cases hLevel : (A.payload.root k).1 = j
    · have hNot : (A.payload.root k).2.val ∉ C := by
        intro hx
        apply (hCF hx).2
        simpa only [Finset.mem_coe,hLevel] using (A.payload.root k).2.property
      obtain ⟨δ,hδ,hδC⟩ :=
        Metric.mem_nhds_iff.1 (hC.isClosed.isOpen_compl.mem_nhds hNot)
      have hShrink := A.complete_state_root_cut_shrinks_in_level S j k hRoot hLevel δ hδ
      filter_upwards [hShrink] with n hn _ x hx hCut
      exact hδC (mem_ball.2 (hn x hCut)) hx
    · exact hOther.mono fun n hn _ ↦ hn k hRoot hLevel
  · exact Eventually.of_forall fun _ hFalse ↦ (hRoot hFalse).elim

private theorem complete_frontier_root (k : Fin A.size)
    (hk : k ∈ (Finset.univ : Finset (Fin A.size)) ∧
      ∀ parent,T.forest.IsParent parent k →
        parent ∉ (Finset.univ : Finset (Fin A.size))) :
    T.forest.parent k = none := by
  cases hParent : T.forest.parent k with
  | none => rfl
  | some row => exact (hk.2 row.1 ⟨row.2,hParent⟩ (Finset.mem_univ _)).elim

/-- The actual final-state exterior error transfers every compact
off-site original level readback to the same continuous complement. -/
theorem complete_state_compact_level_readback
    (j : Fin (W.length+1)) {C : Set R2} (hC : IsCompact C)
    (hCF : C ⊆ Floer.closedStrip \ (W.punctures j : Set R2)) :
    TendstoUniformlyOn
      (fun n x ↦ signedStripPhysicalMap (S.square n) (x+(shift j n,0)))
      (W.filled j) atTop C := by
  have hNative := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1
    ((A.filled_level_values_off_after_refinement σ S.clock_strict j).2.mono hCF)
  have hAvoid := A.complete_state_root_cuts_avoid_compact_test S j hC hCF
  rw [Metric.tendstoUniformlyOn_iff] at hNative ⊢
  intro ε hε
  filter_upwards [S.exterior,hAvoid,hNative (ε/2) (half_pos hε),
    S.error_zero.eventually (Iio_mem_nhds (half_pos hε))]
    with n hExt hEx hClose hError x hx
  have hStrip : L ((shift j n:ℂ)+LInv x) ∈ Floer.closedStrip := by
    rw [level_physical_translate]
    change x.2+0 ∈ Icc (0:ℝ) 1
    simpa only [add_zero] using (show x.2 ∈ Icc (0:ℝ) 1 from (hCF hx).1)
  have hOut := hExt ((shift j n:ℂ)+LInv x) hStrip
    (fun k hk ↦ hEx k (complete_frontier_root A k hk) x hx)
  rw [level_physical_translate] at hOut
  have hOriginal := hClose x hx
  have hTri := dist_triangle (W.filled j x)
    (stripMap (u (A.packing.subsequence (σ n))).map (x+(shift j n,0)))
    (signedStripPhysicalMap (S.square n) (x+(shift j n,0)))
  rw [dist_comm (stripMap (u (A.packing.subsequence (σ n))).map (x+(shift j n,0)))] at hTri
  linarith

/-- Away from the original finite level sites, the completed continuous
complement has the original filled-level limit on the unchanged clock. -/
theorem complete_state_level_values_away
    (j : Fin (W.length+1)) :
    TendstoLocallyUniformlyOn
      (fun n x ↦ signedStripPhysicalMap (S.square n) (x+(shift j n,0)))
      (W.filled j) atTop
      (Floer.closedStrip \ (W.punctures j : Set R2)) := by
  have hStripClosed : IsClosed Floer.closedStrip := by
    change IsClosed {x : R2 | x.2 ∈ Icc (0:ℝ) 1}
    exact isClosed_Icc.preimage continuous_snd
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε x hx
  have hF : IsOpen ((W.punctures j : Set R2)ᶜ) :=
    (W.punctures j).finite_toSet.isClosed.isOpen_compl
  obtain ⟨b,hb,hbF⟩ := Metric.mem_nhds_iff.1 (hF.mem_nhds hx.2)
  let C := Floer.closedStrip ∩ closedBall x (b/2)
  have hC : IsCompact C := (isCompact_closedBall x (b/2)).inter_left hStripClosed
  have hCF : C ⊆ Floer.closedStrip \ (W.punctures j : Set R2) :=
    fun _ hz ↦ ⟨hz.1,hbF (mem_ball.2
      ((mem_closedBall.1 hz.2).trans_lt (half_lt_self hb)))⟩
  have hNear : C ∈ 𝓝[Floer.closedStrip \ (W.punctures j : Set R2)] x :=
    inter_mem (mem_of_superset self_mem_nhdsWithin sdiff_subset)
      (nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hb)))
  exact ⟨C,hNear,Metric.tendstoUniformlyOn_iff.1
    (A.complete_state_compact_level_readback S j hC hCF) ε hε⟩

end CompactActualForestPacking
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.filled_level_values_off_after_refinement
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_other_level_cuts_avoid_bounded_test
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_root_cut_shrinks_in_level
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_root_cuts_avoid_compact_test
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_compact_level_readback
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_level_values_away
