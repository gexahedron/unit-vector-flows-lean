module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalParentDomainExteriorJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPlaneAttachmentFill
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalFrontierLocalExterior
public import JainFirst.Unconditional.ContinuationLevelClass.PatchedParentJunctionRestoration
public import JainFirst.Unconditional.ContinuationLevelClass.ActualParentCutShrinking
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestPostorderFrontier
import all JainFirst.StripCompactnessRescaling

/-! Whole original parent values at a ready finite-forest node.

The stored finite attachment set is retained. An attachment with no
recorded direct child is filled by the actual maximal-packing no-atom
theorems, using the same original graph and clock. Represented sites
are controlled by the actual all-child exterior junction producer.
The resulting restoration applies to continuous complements; no PDE
is asserted for a surgically modified map.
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


local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "hΩ" =>
  (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))

/-- Every stored parent attachment with no recorded direct child has
whole original neighbourhood convergence. Nearest-source rows exclude
a smaller represented chart there; the existing actual no-atom theorem
then supplies the neighbourhood estimate. No attachment-set minimality,
mass-smallness premise, or new selector is required. -/
theorem original_parent_unrepresented_neighbourhood
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P.packing roots)
    (hNearest : NativeForestNearestRows forest)
    (parent : Fin P.size) {q : ℂ}
    (hSite : q ∈ P.packing.attachment parent)
    (hDomain : q ∈ P.packing.domain parent)
    (hNoChild : ¬ ∃ child,forest.parent child = some (parent,q)) :
    ∀ U ∈ 𝓝 (P.packing.map parent q),∃ r > 0,∀ᶠ n in atTop,
      MapsTo (nativeOriginalPhysicalAffineMap u P.packing.subsequence
        (P.packing.center parent) (P.packing.scale parent) n)
        (P.packing.domain parent ∩ ball q r) U := by
  have hNoDescendant : ¬ ∃ child : Fin P.size,child ≠ parent ∧
      Tendsto (fun n ↦
        (P.packing.center child n-P.packing.center parent n)/
          (P.packing.scale parent n:ℂ)) atTop (𝓝 q) ∧
      Tendsto (fun n ↦ P.packing.scale child n/P.packing.scale parent n)
        atTop (𝓝 0) := by
    rintro ⟨child,_hNe,hAt,hSmall⟩
    exact hNoChild
      (hNearest.exists_direct_child_at_represented_puncture parent hSite child hAt hSmall)
  obtain ⟨J⟩ := P.site_geometry (P.payload.root parent)
  have he := CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD
  have heG := source_graph_embedding_isometry he
  have hEG := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isImmersion
  have hClamp := retained_cylindrical_selected_hamiltonian_eq_at_clamp hQ W s p b K c
  have hEnergy : ∀ᶠ n in atTop,(u (P.packing.subsequence n)).energy ≤ B :=
    Eventually.of_forall fun n ↦ hB (P.packing.subsequence n)
  cases hEdge : (P.actual.shapes.shape parent).edge with
  | none =>
    have hPlane : P.packing.domain parent = (univ : Set ℂ) := by
      simpa only [hEdge,compactRootDomain] using (P.actual.shapes.shape parent).domain_eq
    have hInterior : q ∈ interior (P.packing.domain parent) := by
      rw [hPlane,interior_univ]
      exact mem_univ q
    intro U hU
    obtain ⟨r,hr,_hBall,hImage⟩ := frozen_actual_interior_whole_mark_of_no_old_descendant
      hΩ P.gap P.payload P.retains P.maximal P.actual parent hSite hInterior
      J.gauge he.isEmbedding (e).isImmersion heG hEG J.smoothRead
      J.lowerLag J.upperLag J.lowerClosed J.upperClosed
      (A.site_mem_closedStrip (P.payload.root parent)) J.compact J.confined J.graph
      hClamp J.graph_first J.physicalRead J.trace_ball J.finish hEnergy hNoDescendant U hU
    exact ⟨r,hr,hImage.mono fun _ hn z hz ↦ hn hz.2⟩
  | some top =>
    exact frozen_actual_boundary_whole_neighborhood_of_no_old_descendant
      hΩ P.gap P.payload P.retains P.maximal P.actual parent hSite J.gauge
      he.isEmbedding (e).isImmersion heG hEG J.smoothRead
      J.lowerLag J.upperLag J.lowerClosed J.upperClosed
      (A.site_mem_closedStrip (P.payload.root parent)) J.compact J.confined J.graph
      hClamp J.graph_first J.physicalRead J.trace_ball J.finish hEnergy
      top hEdge hDomain hNoDescendant


/-- One original clock works for every ready parent and every continuous
postorder complement satisfying the actual cut invariants. Exterior
readback is required only outside all current frontier cuts. Cap values
are matched to their original node values. Whole parent convergence is
derived at represented and unrepresented stored attachments alike. -/
theorem exists_ready_parent_whole_domain_clock
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (T : OriginalRescaledMatchedBubbleTrees P.packing roots)
    (hNearest : NativeForestNearestRows T.forest) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.packing.subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ →
      ∀ (done : Finset (Fin P.size)) (parent : Fin P.size),
        parent ∉ done →
        (∀ j ∈ done,∀ child,T.forest.IsParent j child → child ∈ done) →
        (∀ child,T.forest.IsParent parent child → child ∈ done) →
      let frontier : Set (Fin P.size) :=
        {j | j ∈ done ∧ ∀ ancestor,T.forest.IsParent ancestor j → ancestor ∉ done}
      ∀ rad : Fin P.size → ℕ → ℝ,
        (∀ child,T.forest.IsParent parent child → Tendsto (rad child) atTop atTop) →
        (∀ child,T.forest.IsParent parent child →
          Tendsto (fun n ↦ rad child n*|P.packing.scale child (sel (τ n))|/
            |P.packing.scale parent (sel (τ n))|) atTop (𝓝 0)) →
        (∀ j ∈ frontier,j ≠ parent →
          ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent →
          ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j →
          Tendsto (fun n ↦ rad j n*
            max |P.packing.scale j (sel (τ n))| |P.packing.scale parent (sel (τ n))|/
              dist (P.packing.center j (sel (τ n))) (P.packing.center parent (sel (τ n))))
            atTop (𝓝 0)) →
      ∀ cut : Fin P.size → ℕ → Set ℂ,
        (∀ᶠ n in atTop,∀ j ∈ frontier,∀ z ∈ cut j n,
          dist z (P.packing.center j (sel (τ n))) ≤
            (2*rad j n)*|P.packing.scale j (sel (τ n))|) →
        (∀ᶠ n in atTop,∀ j ∈ frontier,∀ z : ℂ,L z ∈ Floer.closedStrip →
          z ∉ cut j n →
          match (P.actual.shapes.shape j).edge with
          | none => rad j n*|P.packing.scale j (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (P.packing.center j (sel (τ n))).re
                (P.packing.center j (sel (τ n))).im (L z)
          | some top => (stripParameter z.re,chordParameter z.im) ∈
              if top then nativeUpperDiscExterior (P.packing.center j (sel (τ n))).re
                |P.packing.scale j (sel (τ n))| (rad j n)
              else nativeLowerDiscExterior (P.packing.center j (sel (τ n))).re
                |P.packing.scale j (sel (τ n))| (rad j n)) →
      ∀ ε : ℕ → ℝ,Tendsto ε atTop (𝓝 0) →
      ∀ w : ℕ → C(ChordInterval × ChordInterval,Target),
        (∀ᶠ n in atTop,∀ j ∈ frontier,∀ z ∈ cut j n,
          dist (ContinuationLevelClass.signedStripPhysicalMap (w n) (L z))
            (T.forest.bubble j).attachmentValue ≤ ε n) →
        (∀ᶠ n in atTop,∀ z : ℂ,L z ∈ Floer.closedStrip →
          (∀ j ∈ frontier,z ∉ cut j n) →
          dist (ContinuationLevelClass.signedStripPhysicalMap (w n) (L z))
            (stripMap (u (P.packing.subsequence (sel (τ n)))).map (L z)) ≤ ε n) →
        TendstoLocallyUniformlyOn
          (fun n z ↦ ContinuationLevelClass.signedStripPhysicalMap (w n)
            (L (planeRescale (P.packing.center parent (sel (τ n)))
              (P.packing.scale parent (sel (τ n))) z)))
          (P.packing.map parent) atTop (P.packing.domain parent) := by
  classical
  obtain ⟨sel,hSel,hOriginal,hJunction⟩ :=
    P.exists_common_parent_domain_exterior_junction_clock hB T.forest hNearest
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro τ hτ done parent hNode hClosed hReady
  dsimp only
  intro rad hRad hSlow hDistant cut hSupport hCutExterior ε hε w hCap hOutside
  let σ := sel ∘ τ
  have hσ : StrictMono σ := hSel.comp hτ
  let frontier : Set (Fin P.size) :=
    {j | j ∈ done ∧ ∀ ancestor,T.forest.IsParent ancestor j → ancestor ∉ done}
  have hFrontier : ∀ j ∈ frontier,
      (∃ q,T.forest.parent j = some (parent,q)) ∨
      (j ≠ parent ∧
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent ∧
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j) :=
    fun _ hj ↦ T.forest.processed_frontier_at_ready_node_cases
      done parent hNode hClosed hReady hj
  have hChildIn (j : Fin P.size) (hj : T.forest.IsParent parent j) : j ∈ frontier :=
    T.forest.ready_child_mem_processed_frontier done parent hNode hReady hj
  have hChildWidth : ∀ j ∈ frontier,∀ q,T.forest.parent j = some (parent,q) →
      Tendsto (fun n ↦ (2*rad j n)*|P.packing.scale j (σ n)|/
        |P.packing.scale parent (σ n)|) atTop (𝓝 0) := by
    intro j _hj q hParent
    simpa only [σ,Function.comp_def,mul_zero,mul_div_assoc,mul_assoc] using (hSlow j ⟨q,hParent⟩).const_mul 2
  have hDistantWidth : ∀ j ∈ frontier,j ≠ parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j parent →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) parent j →
      Tendsto (fun n ↦ (2*rad j n)*
        max |P.packing.scale j (σ n)| |P.packing.scale parent (σ n)|/
          dist (P.packing.center j (σ n)) (P.packing.center parent (σ n)))
        atTop (𝓝 0) := by
    intro j hj hNe hNoJP hNoPJ
    simpa only [σ,Function.comp_def,mul_zero,mul_div_assoc,mul_assoc] using
      (hDistant j hj hNe hNoJP hNoPJ).const_mul 2
  let original (n : ℕ) (z : ℂ) :=
    stripMap (u (P.packing.subsequence (σ n))).map
      (L (planeRescale (P.packing.center parent (σ n)) (P.packing.scale parent (σ n)) z))
  let patched (n : ℕ) (z : ℂ) :=
    ContinuationLevelClass.signedStripPhysicalMap (w n)
      (L (planeRescale (P.packing.center parent (σ n)) (P.packing.scale parent (σ n)) z))
  have hBallOutside : ∀ᶠ n in atTop,∀ z : ℂ,L z ∈ Floer.closedStrip →
      (∀ j ∈ frontier,(2*rad j n)*|P.packing.scale j (σ n)| <
        dist z (P.packing.center j (σ n))) →
      dist (ContinuationLevelClass.signedStripPhysicalMap (w n) (L z))
        (stripMap (u (P.packing.subsequence (σ n))).map (L z)) ≤ ε n := by
    filter_upwards [hSupport,hOutside] with n hSupp hOut z hz hAvoid
    apply hOut z hz
    intro j hj hCut
    exact (not_le.mpr (hAvoid j hj)) (hSupp j hj z hCut)
  have hAway : TendstoLocallyUniformlyOn patched (P.packing.map parent) atTop
      (P.packing.domain parent \ (P.packing.attachment parent : Set ℂ)) :=
    ContinuationLevelClass.original_parent_values_away_after_frontier_changes
      T hNearest parent frontier hFrontier σ hσ (fun j n ↦ 2*rad j n)
      hChildWidth hDistantWidth ε hε w hBallOutside
  let Child := {j : Fin P.size // T.forest.IsParent parent j}
  let site (j : Child) : ℂ := Classical.choose j.property
  have hParent (j : Child) : T.forest.parent j.val = some (parent,site j) :=
    Classical.choose_spec j.property
  have hSite (j : Child) : site j ∈ P.packing.domain parent :=
    (T.forest.parent_site (hParent j)).2.1
  let nativeCut (j : Child) (n : ℕ) : Set ℂ :=
    {z | planeRescale (P.packing.center parent (σ n))
      (P.packing.scale parent (σ n)) z ∈ cut j.val n}
  have hShrink : ∀ j : Child,∀ δ > 0,∀ᶠ n in atTop,
      ∀ z ∈ nativeCut j n,dist z (site j) < δ := by
    intro j δ hδ
    have hAt := (T.forest.parent_site (hParent j)).2.2.2.1.comp hσ.tendsto_atTop
    have h := ContinuationLevelClass.actual_affine_child_support_shrinks_to_attachment
      (hσ.tendsto_atTop.eventually (P.packing.scale_nonzero parent)) hAt
      (hChildWidth j.val (hChildIn j.val j.property) (site j) (hParent j)) δ hδ
    filter_upwards [h,hSupport] with n hn hSupp z hz
    exact hn z (hSupp j.val (hChildIn j.val j.property) _ hz)
  have hNativeCap : ∀ᶠ n in atTop,∀ j : Child,∀ z : ℂ,
      z ∈ P.packing.domain parent → z ∈ nativeCut j n →
      dist (patched n z) (P.packing.map parent (site j)) ≤ ε n := by
    filter_upwards [hCap] with n hn j z _hz hCut
    have h := hn j.val (hChildIn j.val j.property) _ hCut
    simpa only [T.forest.parent_match (hParent j)] using h
  have hLocalOutside : ∀ q ∈ P.packing.domain parent ∩
      (P.packing.attachment parent : Set ℂ),∃ r > 0,∀ᶠ n in atTop,
      ∀ z ∈ P.packing.domain parent,dist z q < r →
        (∀ j : Child,z ∉ nativeCut j n) → dist (patched n z) (original n z) ≤ ε n := by
    intro q _hq
    let Atest := P.packing.domain parent ∩ closedBall q 1
    have hBounded : Bornology.IsBounded Atest :=
      (isCompact_closedBall q 1).isBounded.subset inter_subset_right
    have hTest := ContinuationLevelClass.original_parent_bounded_exterior_after_frontier_changes
      T hNearest parent (P.actual.shapes.shape parent)
      (P.actual.shapes.anchors.anchor parent).2 frontier hFrontier σ hσ
      (fun j n ↦ 2*rad j n) hDistantWidth cut hSupport ε w hOutside
      hBounded inter_subset_left
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hTest] with n hn z hz hdist hEx
    exact hn z ⟨hz,mem_closedBall.2 hdist.le⟩
      (fun j _hj hChild ↦ hEx ⟨j,hChild⟩)
  have hCont : ContinuousOn (P.packing.map parent) (P.packing.domain parent) :=
    (P.payload.terminal parent).continuousOn_affine
  change TendstoLocallyUniformlyOn patched (P.packing.map parent) atTop (P.packing.domain parent)
  refine ContinuationLevelClass.patched_parent_values_locally_uniform_of_local_original_junction_probes
    (P.packing.attachment parent).finite_toSet.isClosed hCont site hSite
    nativeCut hShrink original patched ε hε hNativeCap hLocalOutside ?_ hAway
  intro q hq ν hν z hzS hz hEx
  by_cases hRepresented : ∃ child,T.forest.parent child = some (parent,q)
  · have hClock : StrictMono (σ ∘ ν) := hσ.comp hν
    have hInside :=
      ((P.actual.shapes.shape parent).refine hClock).eventually_affine_moving_probe_mem_strip
        (hClock.tendsto_atTop.eventually (P.packing.scale_nonzero parent))
        ((P.actual.shapes.anchors.anchor parent).2.comp hClock.tendsto_atTop)
        (Eventually.of_forall hzS) hz
    have hExterior : ∀ child,T.forest.parent child = some (parent,q) → ∀ᶠ n in atTop,
        match (P.actual.shapes.shape child).edge with
        | none => rad child (ν n)*|P.packing.scale child (σ (ν n))| ≤
            ContinuationLevelClass.interiorPhysicalRadius
              (P.packing.center child (σ (ν n))).re
              (P.packing.center child (σ (ν n))).im
              (L (planeRescale (P.packing.center parent (σ (ν n)))
                (P.packing.scale parent (σ (ν n))) (z n)))
        | some top =>
            (stripParameter (planeRescale (P.packing.center parent (σ (ν n)))
                (P.packing.scale parent (σ (ν n))) (z n)).re,
              chordParameter (planeRescale (P.packing.center parent (σ (ν n)))
                (P.packing.scale parent (σ (ν n))) (z n)).im) ∈
            if top then nativeUpperDiscExterior (P.packing.center child (σ (ν n))).re
              |P.packing.scale child (σ (ν n))| (rad child (ν n))
            else nativeLowerDiscExterior (P.packing.center child (σ (ν n))).re
              |P.packing.scale child (σ (ν n))| (rad child (ν n)) := by
      intro child hChild
      filter_upwards [hν.tendsto_atTop.eventually hCutExterior,hInside] with n hn hIn
      exact hn child (hChildIn child ⟨q,hChild⟩) _ hIn (hEx n ⟨child,⟨q,hChild⟩⟩)
    exact hJunction parent q hRepresented (τ ∘ ν) (hτ.comp hν)
      z (fun child ↦ rad child ∘ ν) hz (Eventually.of_forall hzS)
      (fun child hChild ↦ (hRad child ⟨q,hChild⟩).comp hν.tendsto_atTop)
      (fun child hChild ↦ (hSlow child ⟨q,hChild⟩).comp hν.tendsto_atTop) hExterior
  · apply tendsto_def.2
    intro U hU
    obtain ⟨r,hr,hImage⟩ := P.original_parent_unrepresented_neighbourhood
      hB T.forest hNearest parent hq.2 hq.1 hRepresented U hU
    filter_upwards [(hσ.comp hν).tendsto_atTop.eventually hImage,
      hz.eventually (ball_mem_nhds q hr)] with n hn hBall
    exact hn ⟨hzS n,hBall⟩

end CylindricalBubbleAllSitePacking
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.original_parent_unrepresented_neighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.original_parent_unrepresented_neighbourhood

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_ready_parent_whole_domain_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_ready_parent_whole_domain_clock
