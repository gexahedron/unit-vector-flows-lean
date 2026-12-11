module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback
public import JainFirst.Unconditional.ContinuationLevelClass.PatchedParentJunctionRestoration

import all JainFirst.StripCompactnessRescaling

/-!
# Whole compact filled levels of the same completed forest complement

The named original-root certificate below concerns only original values
at strict physical probes outside every full root cut at the exact site.
The root geometry producers construct that certificate on their common
clock. Here the completed state supplies shrinking matched caps and its
exterior error; the original windows supply off-site convergence. These
data restore the whole original filled level, including its boundary and
every stored puncture. Existence of a completed state is not assumed to
follow from this restoration lemma.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness StripPrism EquationPassage
  ContinuationCentralEquationPassage ContinuationRemovable
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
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

namespace CompactOriginalAllSiteExtraction

variable (X : CompactOriginalAllSiteExtraction W)

local notation "A" => X.chosen
local notation "Forest" => X.trees.forest

/-- Original all-site root-junction control on one clock. All original
roots at the literal level/site participate, each with its full growing
circle or signed rectangle. Later strict probes and slow cut schedules
are arbitrary; no complement, whole-image or class statement occurs. -/
abbrev RootExteriorJunctions (σ : ℕ → ℕ) : Prop :=
  ∀ (root : W.Site) (τ : ℕ → ℕ),StrictMono τ →
    ∀ (probe : ℕ → ℂ) (rad : Fin (A).size → ℕ → ℝ),
      (∀ k,(Forest).parent k = none → (A).payload.root k = root →
        Tendsto (rad k) atTop atTop) →
      (∀ k,(Forest).parent k = none → (A).payload.root k = root →
        Tendsto (fun n ↦ rad k n*|(A).packing.scale k (σ (τ n))|) atTop (𝓝 0)) →
      Tendsto (fun n ↦ probe n-
        (W.ordered.centre root.1 ((A).τ ((A).retains.select (σ (τ n)))):ℂ))
        atTop (𝓝 (LInv root.2.val)) →
      (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
      (∀ k,(Forest).parent k = none → (A).payload.root k = root →
        ∀ᶠ n in atTop,
        match ((A).actual.shapes.shape k).edge with
        | none => rad k n*|(A).packing.scale k (σ (τ n))| ≤
            interiorPhysicalRadius ((A).packing.center k (σ (τ n))).re
              ((A).packing.center k (σ (τ n))).im (L (probe n))
        | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
            if top then nativeUpperDiscExterior
              ((A).packing.center k (σ (τ n))).re
              |(A).packing.scale k (σ (τ n))| (rad k n)
            else nativeLowerDiscExterior
              ((A).packing.center k (σ (τ n))).re
              |(A).packing.scale k (σ (τ n))| (rad k n)) →
      Tendsto (fun n ↦ stripMap (u ((A).packing.subsequence (σ (τ n)))).map (L (probe n)))
        atTop (𝓝 (W.filled root.1 root.2.val))

/-- Further strict selection retains the original-root certificate and
its complete all-root family without changing the forest or its sites. -/
theorem RootExteriorJunctions.refine {σ : ℕ → ℕ}
    (h : X.RootExteriorJunctions σ) (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    X.RootExteriorJunctions (σ ∘ τ) := by
  intro root ν hν probe rad hGrow hSlow hAt hStrip hExterior
  exact h root (τ ∘ ν) (hτ.comp hν) probe rad
    hGrow hSlow hAt hStrip hExterior

/-- The completed state's matched caps and actual exterior error,
together with original all-root probe control, restore every prescribed
compact filled level on the same physical clock. -/
theorem complete_state_whole_filled_levels
    {σ : ℕ → ℕ} (hJunction : X.RootExteriorJunctions σ)
    {lo hi : Set (Dart E → UnitSphere)}
    {hLo : ∀ r,(W.roots r).lower ⊆ lo}
    {hHi : ∀ r,(W.roots r).upper ⊆ hi}
    {hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo}
    {hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi}
    (S : CoefficientForestCutState (A).actual X.trees hLo hHi
      hOriginalLo hOriginalHi Finset.univ σ)
    (j : Fin (W.length+1)) :
    TendstoLocallyUniformlyOn
      (fun n x ↦ signedStripPhysicalMap (S.square n)
        (x+(W.ordered.centre j ((A).τ ((A).retains.select (σ n))),0)))
      (W.filled j) atTop Floer.closedStrip := by
  classical
  let shift (n : ℕ) := W.ordered.centre j ((A).τ ((A).retains.select (σ n)))
  let original (n : ℕ) (x : R2) :=
    stripMap (u ((A).packing.subsequence (σ n))).map (x+(shift n,0))
  let patched (n : ℕ) (x : R2) :=
    signedStripPhysicalMap (S.square n) (x+(shift n,0))
  have hCoordinate (n : ℕ) (x : R2) :
      L ((shift n:ℂ)+LInv x) = x+(shift n,0) := by
    rw [map_add,ContinuousLinearEquiv.apply_symm_apply]
    change (shift n,0)+x = x+(shift n,0)
    exact add_comm _ _
  have hStrip (n : ℕ) (x : R2) (hx : x ∈ Floer.closedStrip) :
      L ((shift n:ℂ)+LInv x) ∈ Floer.closedStrip := by
    rw [hCoordinate]
    change x.2+0 ∈ Icc (0:ℝ) 1
    simpa only [add_zero] using (show x.2 ∈ Icc (0:ℝ) 1 from hx)
  have hFront (k : Fin (A).size) (hk : (Forest).parent k = none) :
      k ∈ (Finset.univ : Finset (Fin (A).size)) ∧
        ∀ parent,(Forest).IsParent parent k →
          parent ∉ (Finset.univ : Finset (Fin (A).size)) := by
    refine ⟨Finset.mem_univ _,?_⟩
    intro parent ⟨q,hq⟩
    rw [hk] at hq
    cases hq
  have hRoot (k : Fin (A).size)
      (hk : k ∈ (Finset.univ : Finset (Fin (A).size)) ∧
        ∀ parent,(Forest).IsParent parent k →
          parent ∉ (Finset.univ : Finset (Fin (A).size))) :
      (Forest).parent k = none := by
    cases hParent : (Forest).parent k with
    | none => rfl
    | some row => exact (hk.2 row.1 ⟨row.2,hParent⟩ (Finset.mem_univ _)).elim
  let Root := {k : Fin (A).size // (Forest).parent k = none ∧ ((A).payload.root k).1 = j}
  let site (k : Root) : R2 := ((A).payload.root k.val).2.val
  let levelCut (k : Root) (n : ℕ) : Set R2 :=
    {x | (shift n:ℂ)+LInv x ∈ originalForestPhysicalCut (A).actual σ S.radius k.val n}
  have hSite (k : Root) : site k ∈ Floer.closedStrip :=
    (W.native_windows ((A).payload.root k.val).1).punctures_in_strip
      ((A).payload.root k.val).2.property
  have hShrink : ∀ k : Root,∀ δ > 0,∀ᶠ n in atTop,
      ∀ x ∈ levelCut k n,dist x (site k) < δ := by
    intro k δ hδ
    exact (A).complete_state_root_cut_shrinks_in_level S j k.val
      k.property.1 k.property.2 δ hδ
  have hCap : ∀ᶠ n in atTop,∀ k : Root,∀ x : R2,
      x ∈ Floer.closedStrip → x ∈ levelCut k n →
      dist (patched n x) (W.filled j (site k)) ≤ S.error n := by
    filter_upwards [S.caps] with n hn k x _hx hCut
    have h := hn k.val (hFront k.val k.property.1) _ hCut
    rw [hCoordinate,(Forest).root_match k.val k.property.1,X.root_exact] at h
    change dist (patched n x)
      (W.filled ((A).payload.root k.val).1 (site k)) ≤ S.error n at h
    simpa only [k.property.2] using h
  have hOutside : ∀ q ∈ Floer.closedStrip ∩ (W.punctures j : Set R2),
      ∃ r > 0,∀ᶠ n in atTop,∀ x ∈ Floer.closedStrip,
        dist x q < r → (∀ k : Root,x ∉ levelCut k n) →
          dist (patched n x) (original n x) ≤ S.error n := by
    intro q _hq
    have hOther := (A).complete_state_other_level_cuts_avoid_bounded_test S j
      (isCompact_closedBall q 1).isBounded
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [S.exterior,hOther] with n hExt hOthern x hx hdist hAvoid
    have h := hExt ((shift n:ℂ)+LInv x) (hStrip n x hx) (by
      intro k hk
      have hkRoot := hRoot k hk
      by_cases hkLevel : ((A).payload.root k).1 = j
      · exact hAvoid ⟨k,hkRoot,hkLevel⟩
      · exact hOthern k hkRoot hkLevel x (mem_closedBall.2 hdist.le))
    simpa only [hCoordinate] using h
  have hCont := ((A).filled_level_values_off_after_refinement σ S.clock_strict j).1
  have hAway := (A).complete_state_level_values_away S j
  change TendstoLocallyUniformlyOn patched (W.filled j) atTop Floer.closedStrip
  refine patched_parent_values_locally_uniform_of_local_original_junction_probes
    (W.punctures j).finite_toSet.isClosed hCont site hSite levelCut hShrink
    original patched S.error S.error_zero hCap hOutside ?_ hAway
  intro q hq ν hν z hzS hz hEx
  let root : W.Site := ⟨j,⟨q,hq.2⟩⟩
  let probe (n : ℕ) : ℂ := (shift (ν n):ℂ)+LInv (z n)
  have hAt : Tendsto (fun n ↦ probe n-
      (W.ordered.centre root.1
        ((A).τ ((A).retains.select (σ (ν n)))):ℂ))
      atTop (𝓝 (LInv root.2.val)) := by
    have h := ((LInv).continuous.tendsto q).comp hz
    simpa only [probe,shift,root,Function.comp_def,add_sub_cancel_left] using h
  have hProbeStrip : ∀ n,L (probe n) ∈ Floer.closedStrip :=
    fun n ↦ hStrip (ν n) (z n) (hzS n)
  have hRadius : ∀ k,(Forest).parent k = none → (A).payload.root k = root →
      Tendsto (fun n ↦ S.radius k (ν n)) atTop atTop := by
    intro k hk _hLabel
    exact (S.radius_grows k (hFront k hk)).comp hν.tendsto_atTop
  have hSlow : ∀ k,(Forest).parent k = none → (A).payload.root k = root →
      Tendsto (fun n ↦ S.radius k (ν n)*
        |(A).packing.scale k (σ (ν n))|) atTop (𝓝 0) := by
    intro k hk _hLabel
    simpa only [Function.comp_def] using
      (S.physical_small k (hFront k hk)).comp hν.tendsto_atTop
  have hExterior : ∀ k,(Forest).parent k = none → (A).payload.root k = root →
      ∀ᶠ n in atTop,
      match ((A).actual.shapes.shape k).edge with
      | none => S.radius k (ν n)*
          |(A).packing.scale k (σ (ν n))| ≤
          interiorPhysicalRadius ((A).packing.center k (σ (ν n))).re
            ((A).packing.center k (σ (ν n))).im (L (probe n))
      | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
          if top then nativeUpperDiscExterior
            ((A).packing.center k (σ (ν n))).re
            |(A).packing.scale k (σ (ν n))| (S.radius k (ν n))
          else nativeLowerDiscExterior
            ((A).packing.center k (σ (ν n))).re
            |(A).packing.scale k (σ (ν n))| (S.radius k (ν n)) := by
    intro k hk hLabel
    have hLevel : ((A).payload.root k).1 = j :=
      congrArg (fun r : W.Site ↦ r.1) hLabel
    exact Eventually.of_forall fun n ↦
      S.exterior_readback (ν n) k (probe n) (hProbeStrip n)
        (hEx n ⟨k,hk,hLevel⟩)
  have hLimit := hJunction root ν hν probe
    (fun k n ↦ S.radius k (ν n)) hRadius hSlow hAt
    (Eventually.of_forall hProbeStrip) hExterior
  have hValue (n : ℕ) :
      stripMap (u ((A).packing.subsequence (σ (ν n)))).map (L (probe n)) =
        original (ν n) (z n) := by
    dsimp only [probe,original]
    rw [hCoordinate]
  exact hLimit.congr hValue


end CompactOriginalAllSiteExtraction
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.RootExteriorJunctions.refine
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.complete_state_whole_filled_levels
