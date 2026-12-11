module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalParentJunctionCertificate
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAttachmentFill
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientCutStateGeometry
public import Mathlib.Topology.UniformSpace.UniformApproximation
import all JainFirst.StripCompactnessRescaling

/-! Whole original compact parent values for an actual ready cut state.
The state contains only completed-cut geometry, cap/exterior errors and
class data. The original parent certificate controls represented sites;
the actual compact no-atom filling theorem controls every other stored
exception. No convergence or differential equation is assumed for the
continuous complement. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness ContinuationRemovable StableExtraction
  ContinuationLevelClass JainFirst.Analysis JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E : Type} [Fintype E]
  {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}

namespace CompactActualForestPacking

variable (A : CompactActualForestPacking W)

/-- Every ready original parent has whole-domain value convergence for
the same continuous state, including all stored unrepresented sites.
The only junction premise is the original-map geometric certificate. -/
theorem ready_state_values_locally_uniform
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n,(u n).energy ≤ B)
    (T : OriginalRescaledMatchedBubbleTrees A.packing W.roots)
    (hNearest : NativeForestNearestRows T.forest)
    {lo hi : Set (Dart E → UnitSphere)}
    {hLo : ∀ r,(W.roots r).lower ⊆ lo}
    {hHi : ∀ r,(W.roots r).upper ⊆ hi}
    {hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo}
    {hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi}
    {done : Finset (Fin A.size)} {σ : ℕ → ℕ}
    (hJunction : A.ParentExteriorJunctions T.forest σ)
    (S : CoefficientForestCutState A.actual T hLo hHi
      hOriginalLo hOriginalHi done σ)
    (parent : Fin A.size) (hNode : parent ∉ done)
    (hReady : ∀ child,T.forest.IsParent parent child → child ∈ done) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (S.square n)
        (L (planeRescale (A.packing.center parent (σ n))
          (A.packing.scale parent (σ n)) z)))
      (A.packing.map parent) atTop (A.packing.domain parent) := by
  classical
  let rad := S.radius
  let cut := originalForestPhysicalCut A.actual σ S.radius
  let ε := S.error
  let w := S.square
  have hσ := S.clock_strict
  have hClosed := S.processed_closed
  have hSupport := S.support
  have hCap := S.caps
  have hOutside := S.exterior
  have hε := S.error_zero
  let frontier : Set (Fin A.size) :=
    {j | j ∈ done ∧ ∀ ancestor,T.forest.IsParent ancestor j → ancestor ∉ done}
  have hFrontier : ∀ j ∈ frontier,
      (∃ q,T.forest.parent j = some (parent,q)) ∨
      (j ≠ parent ∧
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent ∧
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j) :=
    fun _ hj ↦ T.forest.processed_frontier_at_ready_node_cases
      done parent hNode hClosed hReady hj
  have hChildIn (j : Fin A.size) (hj : T.forest.IsParent parent j) : j ∈ frontier :=
    T.forest.ready_child_mem_processed_frontier done parent hNode hReady hj
  have hRad : ∀ child,T.forest.IsParent parent child →
      Tendsto (rad child) atTop atTop :=
    fun child hp ↦ S.radius_grows child (hChildIn child hp)
  have hSlow : ∀ child,T.forest.IsParent parent child →
      Tendsto (fun n ↦ rad child n*|A.packing.scale child (σ n)|/
        |A.packing.scale parent (σ n)|) atTop (𝓝 0) := by
    intro child hp
    obtain ⟨q,hq⟩ := hp
    exact S.parent_small child (hChildIn child ⟨q,hq⟩) parent q hq
  have hDistant : ∀ j ∈ frontier,j ≠ parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j →
      Tendsto (fun n ↦ rad j n*
        max |A.packing.scale j (σ n)| |A.packing.scale parent (σ n)|/
          dist (A.packing.center j (σ n)) (A.packing.center parent (σ n)))
        atTop (𝓝 0) :=
    fun j hj hNe hForward hBack ↦
      S.incomparable_small j hj parent hNe hForward hBack
  have hChildWidth : ∀ j ∈ frontier,∀ q,T.forest.parent j = some (parent,q) →
      Tendsto (fun n ↦ (2*rad j n)*|A.packing.scale j (σ n)|/
        |A.packing.scale parent (σ n)|) atTop (𝓝 0) := by
    intro j _hj q hParent
    simpa only [mul_zero,mul_div_assoc,mul_assoc] using (hSlow j ⟨q,hParent⟩).const_mul 2
  have hDistantWidth : ∀ j ∈ frontier,j ≠ parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j →
      Tendsto (fun n ↦ (2*rad j n)*
        max |A.packing.scale j (σ n)| |A.packing.scale parent (σ n)|/
          dist (A.packing.center j (σ n)) (A.packing.center parent (σ n)))
        atTop (𝓝 0) := by
    intro j hj hNe hNoJP hNoPJ
    simpa only [mul_zero,mul_div_assoc,mul_assoc] using
      (hDistant j hj hNe hNoJP hNoPJ).const_mul 2
  let original (n : ℕ) (z : ℂ) :=
    stripMap (u (A.packing.subsequence (σ n))).map
      (L (planeRescale (A.packing.center parent (σ n)) (A.packing.scale parent (σ n)) z))
  let patched (n : ℕ) (z : ℂ) :=
    ContinuationLevelClass.signedStripPhysicalMap (w n)
      (L (planeRescale (A.packing.center parent (σ n)) (A.packing.scale parent (σ n)) z))
  have hBallOutside : ∀ᶠ n in atTop,∀ z : ℂ,L z ∈ Floer.closedStrip →
      (∀ j ∈ frontier,(2*rad j n)*|A.packing.scale j (σ n)| <
        dist z (A.packing.center j (σ n))) →
      dist (ContinuationLevelClass.signedStripPhysicalMap (w n) (L z))
        (stripMap (u (A.packing.subsequence (σ n))).map (L z)) ≤ ε n := by
    filter_upwards [hSupport,hOutside] with n hSupp hOut z hz hAvoid
    apply hOut z hz
    intro j hj hCut
    exact (not_le.mpr (hAvoid j hj)) (hSupp j hj z hCut)
  have hAway : TendstoLocallyUniformlyOn patched (A.packing.map parent) atTop
      (A.packing.domain parent \ (A.packing.attachment parent : Set ℂ)) :=
    ContinuationLevelClass.original_parent_values_away_after_frontier_changes
      T hNearest parent frontier hFrontier σ hσ (fun j n ↦ 2*rad j n)
      hChildWidth hDistantWidth ε hε w hBallOutside
  let Child := {j : Fin A.size // T.forest.IsParent parent j}
  let site (j : Child) : ℂ := Classical.choose j.property
  have hParent (j : Child) : T.forest.parent j.val = some (parent,site j) :=
    Classical.choose_spec j.property
  have hSite (j : Child) : site j ∈ A.packing.domain parent :=
    (T.forest.parent_site (hParent j)).2.1
  let nativeCut (j : Child) (n : ℕ) : Set ℂ :=
    {z | planeRescale (A.packing.center parent (σ n))
      (A.packing.scale parent (σ n)) z ∈ cut j.val n}
  have hShrink : ∀ j : Child,∀ δ > 0,∀ᶠ n in atTop,
      ∀ z ∈ nativeCut j n,dist z (site j) < δ := by
    intro j δ hδ
    have hAt := (T.forest.parent_site (hParent j)).2.2.2.1.comp hσ.tendsto_atTop
    have h := ContinuationLevelClass.actual_affine_child_support_shrinks_to_attachment
      (hσ.tendsto_atTop.eventually (A.packing.scale_nonzero parent)) hAt
      (hChildWidth j.val (hChildIn j.val j.property) (site j) (hParent j)) δ hδ
    filter_upwards [h,hSupport] with n hn hSupp z hz
    exact hn z (hSupp j.val (hChildIn j.val j.property) _ hz)
  have hNativeCap : ∀ᶠ n in atTop,∀ j : Child,∀ z : ℂ,
      z ∈ A.packing.domain parent → z ∈ nativeCut j n →
      dist (patched n z) (A.packing.map parent (site j)) ≤ ε n := by
    filter_upwards [hCap] with n hn j z _hz hCut
    have h := hn j.val (hChildIn j.val j.property) _ hCut
    simpa only [T.forest.parent_match (hParent j)] using h
  have hLocalOutside : ∀ q ∈ A.packing.domain parent ∩
      (A.packing.attachment parent : Set ℂ),∃ r > 0,∀ᶠ n in atTop,
      ∀ z ∈ A.packing.domain parent,dist z q < r →
        (∀ j : Child,z ∉ nativeCut j n) → dist (patched n z) (original n z) ≤ ε n := by
    intro q _hq
    let Atest := A.packing.domain parent ∩ closedBall q 1
    have hBounded : Bornology.IsBounded Atest :=
      (isCompact_closedBall q 1).isBounded.subset inter_subset_right
    have hTest := ContinuationLevelClass.original_parent_bounded_exterior_after_frontier_changes
      T hNearest parent (A.actual.shapes.shape parent)
      (A.actual.shapes.anchors.anchor parent).2 frontier hFrontier σ hσ
      (fun j n ↦ 2*rad j n) hDistantWidth cut hSupport ε w hOutside
      hBounded inter_subset_left
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hTest] with n hn z hz hdist hEx
    exact hn z ⟨hz,mem_closedBall.2 hdist.le⟩
      (fun j _hj hChild ↦ hEx ⟨j,hChild⟩)
  have hCont : ContinuousOn (A.packing.map parent) (A.packing.domain parent) :=
    (A.payload.terminal parent).continuousOn_affine
  change TendstoLocallyUniformlyOn patched (A.packing.map parent) atTop (A.packing.domain parent)
  refine ContinuationLevelClass.patched_parent_values_locally_uniform_of_local_original_junction_probes
    (A.packing.attachment parent).finite_toSet.isClosed hCont site hSite
    nativeCut hShrink original patched ε hε hNativeCap hLocalOutside ?_ hAway
  intro q hq ν hν z hzS hz hEx
  by_cases hRepresented : ∃ child,T.forest.parent child = some (parent,q)
  · have hClock : StrictMono (σ ∘ ν) := hσ.comp hν
    have hInside :=
      ((A.actual.shapes.shape parent).refine hClock).eventually_affine_moving_probe_mem_strip
        (hClock.tendsto_atTop.eventually (A.packing.scale_nonzero parent))
        ((A.actual.shapes.anchors.anchor parent).2.comp hClock.tendsto_atTop)
        (Eventually.of_forall hzS) hz
    have hExterior : ∀ child,T.forest.parent child = some (parent,q) → ∀ᶠ n in atTop,
        match (A.actual.shapes.shape child).edge with
        | none => rad child (ν n)*|A.packing.scale child (σ (ν n))| ≤
            ContinuationLevelClass.interiorPhysicalRadius
              (A.packing.center child (σ (ν n))).re
              (A.packing.center child (σ (ν n))).im
              (L (planeRescale (A.packing.center parent (σ (ν n)))
                (A.packing.scale parent (σ (ν n))) (z n)))
        | some top =>
            (stripParameter (planeRescale (A.packing.center parent (σ (ν n)))
                (A.packing.scale parent (σ (ν n))) (z n)).re,
              chordParameter (planeRescale (A.packing.center parent (σ (ν n)))
                (A.packing.scale parent (σ (ν n))) (z n)).im) ∈
            if top then nativeUpperDiscExterior (A.packing.center child (σ (ν n))).re
              |A.packing.scale child (σ (ν n))| (rad child (ν n))
            else nativeLowerDiscExterior (A.packing.center child (σ (ν n))).re
              |A.packing.scale child (σ (ν n))| (rad child (ν n)) := by
      intro child hChild
      filter_upwards [hInside] with n hIn
      exact S.exterior_readback (ν n) child _ hIn (hEx n ⟨child,⟨q,hChild⟩⟩)
    exact hJunction parent q hRepresented ν hν
      z (fun child ↦ rad child ∘ ν) hz (Eventually.of_forall hzS)
      (fun child hChild ↦ (hRad child ⟨q,hChild⟩).comp hν.tendsto_atTop)
      (fun child hChild ↦ (hSlow child ⟨q,hChild⟩).comp hν.tendsto_atTop) hExterior
  · have hSites : Set.range site =
        {z | ∃ child,T.forest.parent child = some (parent,z)} := by
      ext z
      constructor
      · rintro ⟨child,rfl⟩
        exact ⟨child.val,hParent child⟩
      · rintro ⟨child,hp⟩
        refine ⟨⟨child,⟨z,hp⟩⟩,?_⟩
        exact congrArg Prod.snd
          (Option.some.inj ((hParent ⟨child,⟨z,hp⟩⟩).symm.trans hp))
    have hClosedSites : IsClosed
        {z | ∃ child,T.forest.parent child = some (parent,z)} := by
      rw [← hSites]
      exact (Set.finite_range site).isClosed
    have hNoSites : ∀ᶠ n in atTop,
        ¬ ∃ child,T.forest.parent child = some (parent,z n) :=
      hz.eventually (hClosedSites.isOpen_compl.mem_nhds hRepresented)
    have hWithin : Tendsto z atTop
        (𝓝[A.packing.domain parent \
          {q | ∃ child,T.forest.parent child = some (parent,q)}] q) :=
      tendsto_nhdsWithin_iff.2 ⟨hz,(Eventually.of_forall hzS).and hNoSites⟩
    have hOriginalAway := A.values_away_from_direct_child_sites F b hL hU parent
      (Eventually.of_forall fun n ↦ hB (A.packing.subsequence n)) T.forest hNearest
    have hOriginalAway' : TendstoLocallyUniformlyOn
        (fun n ↦ nativeOriginalPhysicalAffineMap u A.packing.subsequence
          (A.packing.center parent) (A.packing.scale parent) (σ (ν n)))
        (A.packing.map parent) atTop
        (A.packing.domain parent \
          {q | ∃ child,T.forest.parent child = some (parent,q)}) := by
      intro U hU y hy
      obtain ⟨V,hV,hEvent⟩ := hOriginalAway U hU y hy
      exact ⟨V,hV,(hσ.comp hν).tendsto_atTop.eventually hEvent⟩
    have hLimit := hOriginalAway'.tendsto_comp
      ((hCont q hq.1).mono sdiff_subset) ⟨hq.1,hRepresented⟩ hWithin
    simpa only [original,nativeOriginalPhysicalAffineMap] using hLimit

end CompactActualForestPacking
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.ready_state_values_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.ready_state_values_locally_uniform
