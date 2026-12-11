module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootCutLevelWindows
public import JainFirst.Unconditional.ContinuationLevelClass.ActualParentCutShrinking
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteReadout

import all JainFirst.StripCompactnessRescaling

/-! Read the completed continuous complement on each original level.
Every final root cut at this level shrinks to its literal stored site.
Cuts belonging to all other original levels escape bounded tests by the
original ordered-center divergence. Exterior readback is used only where
all final root cuts have genuinely been excluded.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StripPrism EquationPassage ContinuationCentralEquationPassage
  ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction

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

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "Ends" => (fun _ : Bool ↦ Aret)
local notation "SignedLower" => (fun plus : Bool ↦ Lret (if plus then chordFinish else chordStart))
local notation "Upper" => (fun _ : Bool ↦ Uret)
local notation "Carrier" => (fun _ : Bool ↦ Bret)

variable {K : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward}
  {c : HilbertParameters}
  {i : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {o : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {u : ℕ → ContinuationStrip (K.family.data c)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward) (fun _ ↦ (NativeInterface.V2.BraneData.support (upperBrane edge hR s))) i.val o.val}
  {δc δe B χ : ℝ}

namespace CylindricalBubbleAllSitePacking

variable {hQ W s p b}
  {A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ}
  (P : CylindricalBubbleAllSitePacking hQ W s p b A)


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

/-- Every original filled level is continuous on the full closed strip,
and the same original sequence retains its locally uniform readback away
from the level's exact finite concentration set. -/
theorem filled_level_values_off_after_refinement
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (j : Fin (A.length+1)) :
    ContinuousOn (A.filledLevel j) Floer.closedStrip ∧
    TendstoLocallyUniformlyOn
      (fun n x ↦ stripMap (u (P.packing.subsequence (σ n))).map
        (x+(A.ordered.centre j (P.τ (P.retains.select (σ n))),0)))
      (A.filledLevel j) atTop
      (Floer.closedStrip \ (A.punctures j : Set R2)) := by
  have hWindow (seq : ℕ → ℕ) (center : ℕ → ℝ) :
      selectedBubbleWindowMap u seq center =
        fun n x ↦ stripMap (u (seq n)).map (x+(center n,0)) := by
    funext n x
    exact selectedBubbleWindowMap_eq u seq center n x
  by_cases hj : j = A.ordered.zeroIndex
  · have hCont := A.centralRemoval.smooth.continuousOn
    have hValues := (P.central_window_exact.refine hσ).values_off.congr_right
      A.centralRemoval.eq_off.symm
    constructor
    · simpa only [CylindricalBubbleAllSiteLevelReadback.filledLevel,hj,dite_true]
        using hCont
    · simpa only [CylindricalBubbleAllSiteLevelReadback.filledLevel,
        CylindricalBubbleAllSiteLevelReadback.punctures,orderedRootPunctures,
        hj,dite_true,hWindow,Function.comp_apply,
        A.ordered.literal_zero,Prod.mk_zero_zero,add_zero] using hValues
  · let j' : {j : Fin (A.length+1) // j ≠ A.ordered.zeroIndex} := ⟨j,hj⟩
    have hCont := (A.endPackets j').2.1.smooth.continuousOn
    have hValues := ((P.signed_window_exact j').refine hσ).values_off.congr_right
      (A.endPackets j').2.1.eq_off.symm
    constructor
    · simpa only [CylindricalBubbleAllSiteLevelReadback.filledLevel,hj,dite_false,j']
        using hCont
    · simpa only [CylindricalBubbleAllSiteLevelReadback.filledLevel,
        CylindricalBubbleAllSiteLevelReadback.punctures,orderedRootPunctures,
        hj,dite_false,j',hWindow,Function.comp_apply] using hValues

variable
  {T : OriginalRescaledMatchedBubbleTrees P.packing A.roots}
  {lo hi : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {hLo : ∀ r,(A.roots r).lower ⊆ lo} {hHi : ∀ r,(A.roots r).upper ⊆ hi}
  {hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo}
  {hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi}
  {σ : ℕ → ℕ}
  (S : CoefficientForestCutState P.actual T hLo hHi hOriginalLo hOriginalHi
    Finset.univ σ)

local notation "shift" j:max n:max =>
  A.ordered.centre j (P.τ (P.retains.select (σ n)))
local notation "cut" k:max n:max =>
  originalForestPhysicalCut P.actual σ S.radius k n

private theorem complete_root_frontier (k : Fin P.size)
    (hk : T.forest.parent k = none) :
    k ∈ (Finset.univ : Finset (Fin P.size)) ∧
      ∀ parent,T.forest.IsParent parent k →
        parent ∉ (Finset.univ : Finset (Fin P.size)) := by
  refine ⟨Finset.mem_univ _,?_⟩
  intro parent ⟨q,hq⟩
  rw [hk] at hq
  cases hq

/-- Full cuts at every different original level eventually avoid each
bounded test in the present level. None of those roots is discarded. -/
theorem complete_state_other_level_cuts_avoid_bounded_test
    (j : Fin (A.length+1)) {C : Set R2} (hC : Bornology.IsBounded C) :
    ∀ᶠ n in atTop,∀ k,T.forest.parent k = none →
      (P.payload.root k).1 ≠ j →
      ∀ x ∈ C,(shift j n:ℂ)+LInv x ∉ cut k n := by
  classical
  obtain ⟨R₀,_hR₀,hWindows⟩ := S.root_cuts_inside_original_level_windows
  obtain ⟨B₀,_hB₀,hBound⟩ := hC.exists_pos_norm_le
  obtain ⟨_hSeed,hOrder,_hUnique⟩ := P.site_premises
  refine Filter.eventually_all.2 fun k ↦ ?_
  by_cases hRoot : T.forest.parent k = none
  · by_cases hLevel : (P.payload.root k).1 = j
    · exact Eventually.of_forall fun _ _ hNe ↦ (hNe hLevel).elim
    · have hGap : Tendsto (fun n ↦
          |shift (P.payload.root k).1 n-shift j n|) atTop atTop := by
        have hSelect := P.retains.select_strict.comp S.clock_strict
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
      have hw' : |x.1+shift j n-shift (P.payload.root k).1 n| < R₀ := by
        simpa only [Complex.add_re,Complex.ofReal_re,
          Complex.equivRealProdCLM_symm_apply_re,Function.comp_apply,add_comm] using hw
      have hxnorm : |x.1| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using norm_fst_le x
      have hxre : |x.1| ≤ B₀ := hxnorm.trans (hBound x hx)
      have hTri := norm_sub_le x.1
        (x.1+shift j n-shift (P.payload.root k).1 n)
      rw [show x.1-(x.1+shift j n-shift (P.payload.root k).1 n) =
        shift (P.payload.root k).1 n-shift j n by ring] at hTri
      simp only [Real.norm_eq_abs] at hTri
      linarith
  · exact Eventually.of_forall fun _ hFalse ↦ (hRoot hFalse).elim

/-- A full final root cut, including a signed rectangle seam, shrinks
to its exact root site in that original level's physical coordinates. -/
theorem complete_state_root_cut_shrinks_in_level
    (j : Fin (A.length+1)) (k : Fin P.size)
    (hRoot : T.forest.parent k = none) (hLevel : (P.payload.root k).1 = j) :
    ∀ δ > 0,∀ᶠ n in atTop,∀ x : R2,
      (shift j n:ℂ)+LInv x ∈ cut k n →
        dist x (P.payload.root k).2.val < δ := by
  have hFront := complete_root_frontier P k hRoot
  have hAt : Tendsto (fun n ↦
      (P.packing.center k (σ n)-(shift j n:ℂ))/(1:ℂ))
      atTop (𝓝 (LInv (P.payload.root k).2.val)) := by
    simpa only [Function.comp_def,hLevel,div_one] using
      (P.actual.shapes.anchors.anchor k).1.comp S.clock_strict.tendsto_atTop
  have hWidth : Tendsto (fun n ↦
      ((2*S.radius k n)*|P.packing.scale k (σ n)|)/|(1:ℝ)|)
      atTop (𝓝 0) := by
    simpa only [abs_one,div_one,mul_zero,mul_assoc] using
      (S.physical_small k hFront).const_mul 2
  intro δ hδ
  have hShrink := actual_affine_child_support_shrinks_to_attachment
    (Eventually.of_forall fun _ ↦ one_ne_zero) hAt hWidth δ hδ
  filter_upwards [hShrink,S.support] with n hn hSupp x hx
  have hSmall : dist (LInv x) (LInv (P.payload.root k).2.val) < δ :=
    hn (LInv x) (by
      simpa only [planeRescale,one_smul] using hSupp k hFront _ hx)
  have hMetric := realProd_dist_le_complex_dist (LInv x) (LInv (P.payload.root k).2.val)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hMetric
  exact hMetric.trans_lt hSmall

/-- Every compact test avoiding the exact original level sites eventually
avoids every full final root cut, including all roots at other levels. -/
theorem complete_state_root_cuts_avoid_compact_test
    (j : Fin (A.length+1)) {C : Set R2} (hC : IsCompact C)
    (hCF : C ⊆ Floer.closedStrip \ (A.punctures j : Set R2)) :
    ∀ᶠ n in atTop,∀ k,T.forest.parent k = none →
      ∀ x ∈ C,(shift j n:ℂ)+LInv x ∉ cut k n := by
  classical
  have hOther := P.complete_state_other_level_cuts_avoid_bounded_test S j hC.isBounded
  refine Filter.eventually_all.2 fun k ↦ ?_
  by_cases hRoot : T.forest.parent k = none
  · by_cases hLevel : (P.payload.root k).1 = j
    · have hNot : (P.payload.root k).2.val ∉ C := by
        intro hx
        apply (hCF hx).2
        simpa only [Finset.mem_coe,CylindricalBubbleAllSiteLevelReadback.punctures,hLevel] using
          (P.payload.root k).2.property
      obtain ⟨δ,hδ,hδC⟩ :=
        Metric.mem_nhds_iff.1 (hC.isClosed.isOpen_compl.mem_nhds hNot)
      have hShrink := P.complete_state_root_cut_shrinks_in_level S j k hRoot hLevel δ hδ
      filter_upwards [hShrink] with n hn _ x hx hCut
      exact hδC (mem_ball.2 (hn x hCut)) hx
    · exact hOther.mono fun n hn _ ↦ hn k hRoot hLevel
  · exact Eventually.of_forall fun _ hFalse ↦ (hRoot hFalse).elim

private theorem complete_frontier_root (k : Fin P.size)
    (hk : k ∈ (Finset.univ : Finset (Fin P.size)) ∧
      ∀ parent,T.forest.IsParent parent k →
        parent ∉ (Finset.univ : Finset (Fin P.size))) :
    T.forest.parent k = none := by
  cases hParent : T.forest.parent k with
  | none => rfl
  | some row => exact (hk.2 row.1 ⟨row.2,hParent⟩ (Finset.mem_univ _)).elim

/-- The actual final-state exterior error transfers every compact
off-site original level readback to the same continuous complement. -/
theorem complete_state_compact_level_readback
    (j : Fin (A.length+1)) {C : Set R2} (hC : IsCompact C)
    (hCF : C ⊆ Floer.closedStrip \ (A.punctures j : Set R2)) :
    TendstoUniformlyOn
      (fun n x ↦ signedStripPhysicalMap (S.square n) (x+(shift j n,0)))
      (A.filledLevel j) atTop C := by
  have hNative := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1
    ((P.filled_level_values_off_after_refinement σ S.clock_strict j).2.mono hCF)
  have hAvoid := P.complete_state_root_cuts_avoid_compact_test S j hC hCF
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
    (fun k hk ↦ hEx k (complete_frontier_root P k hk) x hx)
  rw [level_physical_translate] at hOut
  have hOriginal := hClose x hx
  have hTri := dist_triangle (A.filledLevel j x)
    (stripMap (u (P.packing.subsequence (σ n))).map (x+(shift j n,0)))
    (signedStripPhysicalMap (S.square n) (x+(shift j n,0)))
  rw [dist_comm (stripMap (u (P.packing.subsequence (σ n))).map (x+(shift j n,0)))] at hTri
  linarith

/-- Away from the original finite level sites, the completed continuous
complement has the original filled-level limit on the unchanged clock. -/
theorem complete_state_level_values_away
    (j : Fin (A.length+1)) :
    TendstoLocallyUniformlyOn
      (fun n x ↦ signedStripPhysicalMap (S.square n) (x+(shift j n,0)))
      (A.filledLevel j) atTop
      (Floer.closedStrip \ (A.punctures j : Set R2)) := by
  have hStripClosed : IsClosed Floer.closedStrip := by
    change IsClosed {x : R2 | x.2 ∈ Icc (0:ℝ) 1}
    exact isClosed_Icc.preimage continuous_snd
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε x hx
  have hF : IsOpen ((A.punctures j : Set R2)ᶜ) :=
    (A.punctures j).finite_toSet.isClosed.isOpen_compl
  obtain ⟨b,hb,hbF⟩ := Metric.mem_nhds_iff.1 (hF.mem_nhds hx.2)
  let C := Floer.closedStrip ∩ closedBall x (b/2)
  have hC : IsCompact C := (isCompact_closedBall x (b/2)).inter_left hStripClosed
  have hCF : C ⊆ Floer.closedStrip \ (A.punctures j : Set R2) :=
    fun z hz ↦ ⟨hz.1,hbF (mem_ball.2
      ((mem_closedBall.1 hz.2).trans_lt (half_lt_self hb)))⟩
  have hNear : C ∈ 𝓝[Floer.closedStrip \ (A.punctures j : Set R2)] x :=
    inter_mem (mem_of_superset self_mem_nhdsWithin sdiff_subset)
      (nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hb)))
  exact ⟨C,hNear,Metric.tendstoUniformlyOn_iff.1
    (P.complete_state_compact_level_readback S j hC hCF) ε hε⟩

end CylindricalBubbleAllSitePacking
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.filled_level_values_off_after_refinement
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.complete_state_other_level_cuts_avoid_bounded_test
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.complete_state_root_cut_shrinks_in_level
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.complete_state_root_cuts_avoid_compact_test
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.complete_state_compact_level_readback
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.complete_state_level_values_away
