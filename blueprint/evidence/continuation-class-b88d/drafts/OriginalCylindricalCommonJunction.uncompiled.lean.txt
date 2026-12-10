module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePackedPlanarMarks
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometryRefine
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalPlaneJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentInteriorJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentZeroJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentBoundaryJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement
import all JainFirst.StripCompactnessRescaling

/-! All actual parent junctions on one common original clock.

Finite strict refinement invokes the actual packet producer for every
recorded edge. The original four-way physical classification chooses
the plane, same-edge boundary, positive-height disc, or zero-height
mixed branch. Actual gauges, branes, maximality, roots and the nearest
parent function are retained at every step. No per-edge convergence
statement is supplied as a hypothesis. The final probes use the full
circle or rectangle belonging to the original child shape. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StripPrism EquationPassage ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10700000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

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

/-- One strict original selection controls every actual forest edge
after every further strict refinement. The slowly growing full-cut
exterior and the actual parent-coordinate limit are geometric inputs;
all four analytic packet constructions are discharged internally. -/
theorem exists_common_all_edge_junction_clock
    (hB : ∀ n, (u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P.packing roots)
    (hNearest : NativeForestNearestRows forest) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.packing.subsequence ∘ sel) ∧
      ∀ (child parent : Fin P.size) (q : ℂ),
        forest.parent child = some (parent,q) →
      ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦
          (rad n*|P.packing.scale child (sel (τ n))|)/
            |P.packing.scale parent (sel (τ n))|) atTop (𝓝 0) →
        Tendsto (fun n ↦
          (probe n-P.packing.center parent (sel (τ n)))/
            (P.packing.scale parent (sel (τ n)):ℂ)) atTop (𝓝 q) →
        (∀ᶠ n in atTop,probe n ∈ complexStrip) →
        (∀ᶠ n in atTop,
          match (P.actual.shapes.shape child).edge with
          | none => rad n*|P.packing.scale child (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (P.packing.center child (sel (τ n))).re
                (P.packing.center child (sel (τ n))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (P.packing.center child (sel (τ n))).re
                |P.packing.scale child (sel (τ n))| (rad n)
              else nativeLowerDiscExterior (P.packing.center child (sel (τ n))).re
                |P.packing.scale child (sel (τ n))| (rad n)) →
        (∀ j,forest.parent j = some (parent,q) → ∀ᶠ n in atTop,
          dist (probe n) (P.packing.center child (sel (τ n))) ≤
            dist (probe n) (P.packing.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap
          (u (P.packing.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (P.packing.map parent q)) := by
  classical
  let Good (child : Fin P.size) (sel : ℕ → ℕ) : Prop :=
    ∀ (parent : Fin P.size) (q : ℂ),
      forest.parent child = some (parent,q) →
      ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦
          (rad n*|P.packing.scale child (sel (τ n))|)/
            |P.packing.scale parent (sel (τ n))|) atTop (𝓝 0) →
        Tendsto (fun n ↦
          (probe n-P.packing.center parent (sel (τ n)))/
            (P.packing.scale parent (sel (τ n)):ℂ)) atTop (𝓝 q) →
        (∀ᶠ n in atTop,probe n ∈ complexStrip) →
        (∀ᶠ n in atTop,
          match (P.actual.shapes.shape child).edge with
          | none => rad n*|P.packing.scale child (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (P.packing.center child (sel (τ n))).re
                (P.packing.center child (sel (τ n))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (P.packing.center child (sel (τ n))).re
                |P.packing.scale child (sel (τ n))| (rad n)
              else nativeLowerDiscExterior (P.packing.center child (sel (τ n))).re
                |P.packing.scale child (sel (τ n))| (rad n)) →
        (∀ j,forest.parent j = some (parent,q) → ∀ᶠ n in atTop,
          dist (probe n) (P.packing.center child (sel (τ n))) ≤
            dist (probe n) (P.packing.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap
          (u (P.packing.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (P.packing.map parent q))
  change ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.packing.subsequence ∘ sel) ∧
    ∀ child,Good child sel
  obtain ⟨_hOnto,hOrder,hUnique⟩ := P.site_premises
  have he := CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD
  have heG := source_graph_embedding_isometry he
  have hEG := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isImmersion
  have hClamp := retained_cylindrical_selected_hamiltonian_eq_at_clamp hQ W s p b K c
  have hPreserve (child : Fin P.size) (ψ ν : ℕ → ℕ)
      (hν : StrictMono ν) (h : Good child ψ) : Good child (ψ ∘ ν) := by
    intro parent q hParent τ hτ probe rad hRad hSlow hAt hStrip hOutside hClosest
    exact h parent q hParent (ν ∘ τ) (hν.comp hτ) probe rad
      hRad hSlow hAt hStrip hOutside hClosest
  have hStep (child : Fin P.size) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ν : ℕ → ℕ,StrictMono ν ∧ Good child (ψ ∘ ν) := by
    by_cases hRelevant : ∃ (parent : Fin P.size) (q : ℂ),
        forest.parent child = some (parent,q)
    · obtain ⟨parent,q,hParent⟩ := hRelevant
      have hNear := hNearest.nearest child parent q hParent
      have hSite := forest.parent_site hParent
      obtain ⟨J⟩ := P.site_geometry (P.payload.root child)
      let Jψ := J.refineOriginal hψ
      let Qψ := P.payload.refineOriginal ψ hψ
      let Rψ := P.retains.refineOriginal ψ hψ
      let actualψ := P.actual.refineOriginal hψ
      obtain ⟨Fψ,_hRoot,_hBubble,hParents,hRows⟩ :=
        hNearest.exists_original_refinement ψ hψ
      have hParentψ : Fψ.parent child = some (parent,q) := by
        rw [hParents]
        exact hParent
      rcases native_physical_attachment_cases
          (P.actual.shapes.shape child) (P.actual.shapes.shape parent)
          (P.packing.scale_nonzero parent) (P.actual.shapes.anchors.anchor parent).2
          hNear.1 hSite.2.1 hSite.2.2.2.1 with
        ⟨hChild,hOuter⟩ | ⟨top,hChild,hOuter,hZero⟩ |
          ⟨top,hChild,hOuter,hPositive⟩ | ⟨top,hChild,hOuter,hZero⟩
      · obtain ⟨ν,hν,_hOrigin,hLimit⟩ :=
          cylindrical_actual_plane_parent_junction_from_growing_cuts
            P.gap Qψ Rψ P.maximal actualψ hOrder hUnique child parent hOuter
            Jψ.compact Jψ.confined Jψ.graph
            (Eventually.of_forall fun n ↦ hB (P.packing.subsequence (ψ n)))
            he.isEmbedding (e).isImmersion heG hEG Jψ.smoothRead
            Jψ.lowerLag Jψ.upperLag Jψ.lowerClosed Jψ.upperClosed
            hClamp Jψ.graph_first Jψ.physicalRead Jψ.trace_ball Jψ.finish
            Fψ hRows hParentψ
        refine ⟨ν,hν,?_⟩
        intro parent' q' hParent' τ hτ probe rad hRad _hSlow hAt _hStrip hOutside hClosest
        have hPair : (parent,q) = (parent',q') := Option.some.inj (hParent.symm.trans hParent')
        rcases Prod.mk.inj hPair with ⟨rfl,rfl⟩
        exact hLimit τ hτ probe rad hRad hAt
          (by simpa only [hChild,PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
          (fun j hj ↦ hClosest j (by rw [← hParents]; exact hj))
      · obtain ⟨ν,hν,_hOrigin,hLimit⟩ :=
          cylindrical_actual_disc_parent_boundary_junction_from_slow_cuts
            P.gap Qψ Rψ P.maximal actualψ hOrder hUnique child parent top hChild hOuter hZero
            Jψ (Eventually.of_forall fun n ↦ hB (P.packing.subsequence (ψ n)))
            he (e).isImmersion heG hEG hClamp Fψ hRows hParentψ
        refine ⟨ν,hν,?_⟩
        intro parent' q' hParent' τ hτ probe rad hRad hSlow hAt hStrip hOutside hClosest
        have hPair : (parent,q) = (parent',q') := Option.some.inj (hParent.symm.trans hParent')
        rcases Prod.mk.inj hPair with ⟨rfl,rfl⟩
        exact hLimit τ hτ probe rad hRad hSlow hAt hStrip
          (by simpa only [hChild,PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
          (fun j hj ↦ hClosest j (by rw [← hParents]; exact hj))
      · obtain ⟨ν,hν,_hOrigin,hLimit⟩ :=
          cylindrical_actual_disc_parent_interior_junction_from_growing_cuts
            P.gap Qψ Rψ P.maximal actualψ hOrder hUnique child parent hChild hOuter
            Jψ.compact Jψ.confined Jψ.graph
            (Eventually.of_forall fun n ↦ hB (P.packing.subsequence (ψ n)))
            he.isEmbedding (e).isImmersion heG hEG Jψ.smoothRead
            Jψ.lowerLag Jψ.upperLag Jψ.lowerClosed Jψ.upperClosed
            hClamp Jψ.graph_first Jψ.physicalRead Jψ.trace_ball Jψ.finish
            Fψ hRows hParentψ hPositive
        refine ⟨ν,hν,?_⟩
        intro parent' q' hParent' τ hτ probe rad hRad _hSlow hAt _hStrip hOutside hClosest
        have hPair : (parent,q) = (parent',q') := Option.some.inj (hParent.symm.trans hParent')
        rcases Prod.mk.inj hPair with ⟨rfl,rfl⟩
        exact hLimit τ hτ probe rad hRad hAt
          (by simpa only [hChild,PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
          (fun j hj ↦ hClosest j (by rw [← hParents]; exact hj))
      · obtain ⟨ν,hν,_hOrigin,hLimit⟩ :=
          cylindrical_actual_disc_parent_zero_junction_from_growing_cuts
            P.gap Qψ Rψ P.maximal actualψ hOrder hUnique child parent hChild hOuter hZero
            Jψ (Eventually.of_forall fun n ↦ hB (P.packing.subsequence (ψ n)))
            he (e).isImmersion heG hEG hClamp Fψ hRows hParentψ
        refine ⟨ν,hν,?_⟩
        intro parent' q' hParent' τ hτ probe rad hRad _hSlow hAt hStrip hOutside hClosest
        have hPair : (parent,q) = (parent',q') := Option.some.inj (hParent.symm.trans hParent')
        rcases Prod.mk.inj hPair with ⟨rfl,rfl⟩
        exact hLimit τ hτ probe rad hRad hAt
          (by simpa only [hChild,PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside) hStrip
          (fun j hj ↦ hClosest j (by rw [← hParents]; exact hj))
    · refine ⟨id,strictMono_id,?_⟩
      intro parent q hParent
      exact (hRelevant ⟨parent,q,hParent⟩).elim
  obtain ⟨sel,hSel,hAll⟩ := simultaneous_strict_refinement
    (s := (Finset.univ : Finset (Fin P.size))) (P := Good)
    (fun child _ ψ hψ ↦ hStep child ψ hψ)
    (fun child _ ψ ν hν h ↦ hPreserve child ψ ν hν h)
  exact ⟨sel,hSel,P.packing.strict.comp hSel,fun child ↦ hAll child (Finset.mem_univ child)⟩

end CylindricalBubbleAllSitePacking
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_all_edge_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_all_edge_junction_clock
