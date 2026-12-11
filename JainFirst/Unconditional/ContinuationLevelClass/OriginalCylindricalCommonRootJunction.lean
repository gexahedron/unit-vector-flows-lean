module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteRootMarks
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometryRefine
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement
import all JainFirst.StripCompactnessRescaling

/-! Actual original-level root junctions on one common clock.

Every root uses the native window and already filled level at its exact
retained site. Finite refinement invokes the interior sphere, signed
disc, or boundary sphere producer with the same actual geometry,
maximum and parent function. No per-root convergence premise is supplied.
The final probes compare with every original root, including roots at
other retained levels. -/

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

/-- After any supplied strict original clock, choose one further clock
controlling all true roots and all their later full-cut exterior probes.
The initial clock can retain every previously established parent junction. -/
theorem exists_common_original_root_junction_clock_after
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P.packing roots)
    (hNearest : NativeForestNearestRows forest)
    (initial : ℕ → ℕ) (hInitial : StrictMono initial) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.packing.subsequence ∘ (initial ∘ sel)) ∧
      ∀ inner : Fin P.size,forest.parent inner = none →
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ rad n*|P.packing.scale inner (initial (sel (τ n)))|) atTop (𝓝 0) →
        Tendsto (fun n ↦ probe n-
          (A.ordered.centre (P.payload.root inner).1
            (P.τ (P.retains.select (initial (sel (τ n))))):ℂ))
          atTop (𝓝 (LInv (P.payload.root inner).2.val)) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,
          match (P.actual.shapes.shape inner).edge with
          | none => rad n*|P.packing.scale inner (initial (sel (τ n)))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (P.packing.center inner (initial (sel (τ n)))).re
                (P.packing.center inner (initial (sel (τ n)))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (P.packing.center inner (initial (sel (τ n)))).re
                |P.packing.scale inner (initial (sel (τ n)))| (rad n)
              else nativeLowerDiscExterior (P.packing.center inner (initial (sel (τ n)))).re
                |P.packing.scale inner (initial (sel (τ n)))| (rad n)) →
        (∀ j,forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) (P.packing.center inner (initial (sel (τ n)))) ≤
            dist (probe n) (P.packing.center j (initial (sel (τ n))))) →
        Tendsto (fun n ↦ stripMap
          (u (P.packing.subsequence (initial (sel (τ n))))).map (L (probe n)))
          atTop (𝓝 ((A.roots (P.payload.root inner)).filledValue)) := by
  classical
  let Good (inner : Fin P.size) (sel : ℕ → ℕ) : Prop :=
    forest.parent inner = none →
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ rad n*|P.packing.scale inner (sel (τ n))|) atTop (𝓝 0) →
        Tendsto (fun n ↦ probe n-
          (A.ordered.centre (P.payload.root inner).1
            (P.τ (P.retains.select (sel (τ n)))):ℂ))
          atTop (𝓝 (LInv (P.payload.root inner).2.val)) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,
          match (P.actual.shapes.shape inner).edge with
          | none => rad n*|P.packing.scale inner (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (P.packing.center inner (sel (τ n))).re
                (P.packing.center inner (sel (τ n))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (P.packing.center inner (sel (τ n))).re
                |P.packing.scale inner (sel (τ n))| (rad n)
              else nativeLowerDiscExterior (P.packing.center inner (sel (τ n))).re
                |P.packing.scale inner (sel (τ n))| (rad n)) →
        (∀ j,forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) (P.packing.center inner (sel (τ n))) ≤
            dist (probe n) (P.packing.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap
          (u (P.packing.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 ((A.roots (P.payload.root inner)).filledValue))
  change ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.packing.subsequence ∘ (initial ∘ sel)) ∧
    ∀ inner,Good inner (initial ∘ sel)
  have he := CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD
  have heG := source_graph_embedding_isometry he
  have hEG := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isImmersion
  have hClamp := retained_cylindrical_selected_hamiltonian_eq_at_clamp hQ W s p b K c
  have hPreserve (inner : Fin P.size) (ψ ν : ℕ → ℕ)
      (hν : StrictMono ν) (h : Good inner ψ) : Good inner (ψ ∘ ν) := by
    intro hRoot τ hτ probe rad hRad hSlow hAt hStrip hOutside hClosest
    exact h hRoot (ν ∘ τ) (hν.comp hτ) probe rad
      hRad hSlow hAt hStrip hOutside hClosest
  have hStep (inner : Fin P.size) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ν : ℕ → ℕ,StrictMono ν ∧ Good inner (ψ ∘ ν) := by
    by_cases hRoot : forest.parent inner = none
    · let j := P.payload.root inner
      obtain ⟨J⟩ := P.site_geometry j
      obtain ⟨V⟩ := P.site_root_window j
      let Jψ := J.refineOriginal hψ
      let Qψ := P.payload.refineOriginal ψ hψ
      let Rψ := P.retains.refineOriginal ψ hψ
      let actualψ := P.actual.refineOriginal hψ
      obtain ⟨Fψ,_hRoot,_hBubble,hParents,hRows⟩ :=
        hNearest.exists_original_refinement ψ hψ
      have hRootψ : Fψ.parent inner = none := by
        rw [hParents]
        exact hRoot
      cases hShape : (P.actual.shapes.shape inner).edge with
      | some top =>
        have hq := P.packed_edge_root_coordinate hShape
        have hFullTrace : V.full j.2.val ∈ if top then Uret else A.siteLower j.1 j.2.val := by
          rw [V.full_exact]
          exact A.site_filled_trace j top hq
        obtain ⟨ν,hν,_hOriginal,hLimit⟩ :=
          original_moving_boundary_root_junction_of_actual_maximality
            P.gap Qψ Rψ P.maximal actualψ inner Jψ.compact Jψ.confined Jψ.graph hq
            (Eventually.of_forall fun n ↦ hB (P.packing.subsequence (ψ n)))
            (A.site_mem_closedStrip j)
            he.isEmbedding (e).isImmersion heG hEG Jψ.smoothRead Jψ.lowerLag Jψ.upperLag
            Jψ.lowerClosed Jψ.upperClosed hClamp Jψ.first (Jψ.edgeLag top) (Jψ.edgeClosed top)
            (Jψ.edge_range top) (Jψ.trace_closed_edge top hq) Jψ.physicalRead Jψ.trace_ball Jψ.finish
            Jψ.horizontal Jψ.vertical hShape (V.window.refine hψ) V.fill V.member
            (Jψ.frozen_edge top hq _ hFullTrace) Fψ hRows hRootψ
        refine ⟨ν,hν,?_⟩
        intro _hRoot τ hτ probe rad hRad hSlow hAt hStrip hOutside hClosest
        have hh := hLimit τ hτ probe rad hRad hSlow hAt hStrip
          (by simpa only [hShape,PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
          (fun k hk ↦ hClosest k (by rw [← hParents]; exact hk))
        change Tendsto
          (fun n ↦ stripMap
            (u (P.packing.subsequence ((ψ ∘ ν) (τ n)))).map (L (probe n)))
          atTop (𝓝 (V.full j.2.val)) at hh
        simpa only [V.full_exact] using hh
      | none =>
        by_cases hInterior : j.2.val ∈ Floer.openStrip
        · obtain ⟨ν,hν,_hOriginal,hLimit⟩ :=
            original_moving_interior_root_junction_of_actual_maximality
              P.gap Qψ Rψ P.maximal actualψ inner Jψ.compact Jψ.confined Jψ.graph
              (Eventually.of_forall fun n ↦ hB (P.packing.subsequence (ψ n)))
              (A.site_mem_closedStrip j)
              he.isEmbedding (e).isImmersion heG hEG Jψ.smoothRead Jψ.lowerLag Jψ.upperLag
              Jψ.lowerClosed Jψ.upperClosed hClamp Jψ.graph_first Jψ.physicalRead
              Jψ.trace_ball Jψ.finish hShape hInterior (V.window.refine hψ) V.fill V.member
              Fψ hRows hRootψ
          refine ⟨ν,hν,?_⟩
          intro _hRoot τ hτ probe rad hRad _hSlow hAt hStrip hOutside hClosest
          have hh := hLimit τ hτ probe rad hRad hAt hStrip
            (by simpa only [hShape,PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
            (fun k hk ↦ hClosest k (by rw [← hParents]; exact hk))
          change Tendsto
            (fun n ↦ stripMap
              (u (P.packing.subsequence ((ψ ∘ ν) (τ n)))).map (L (probe n)))
            atTop (𝓝 (V.full j.2.val)) at hh
          simpa only [V.full_exact] using hh
        · have hBoundary (top : Bool) (hq : j.2.val.2 = if top then 1 else 0) :
              ∃ ν : ℕ → ℕ,StrictMono ν ∧ Good inner (ψ ∘ ν) := by
            have hFullTrace : V.full j.2.val ∈ if top then Uret else A.siteLower j.1 j.2.val := by
              rw [V.full_exact]
              exact A.site_filled_trace j top hq
            obtain ⟨ν,hν,_hOriginal,hLimit⟩ :=
              original_moving_boundary_sphere_root_junction_of_actual_maximality
                P.gap Qψ Rψ P.maximal actualψ inner hShape Jψ top hq
                (V.window.refine hψ) V.fill V.member (Jψ.frozen_edge top hq _ hFullTrace)
                (Eventually.of_forall fun n ↦ hB (P.packing.subsequence (ψ n)))
                he (e).isImmersion heG hEG hClamp Fψ hRows hRootψ
            refine ⟨ν,hν,?_⟩
            intro _hRoot τ hτ probe rad hRad _hSlow hAt hStrip hOutside hClosest
            have hh := hLimit τ hτ probe rad hRad hAt hStrip
              (by simpa only [hShape,PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
              (fun k hk ↦ hClosest k (by rw [← hParents]; exact hk))
            change Tendsto
              (fun n ↦ stripMap
                (u (P.packing.subsequence ((ψ ∘ ν) (τ n)))).map (L (probe n)))
              atTop (𝓝 (V.full j.2.val)) at hh
            simpa only [V.full_exact] using hh
          have hqS := A.site_mem_closedStrip j
          change j.2.val.2 ∈ Icc (0:ℝ) 1 at hqS
          change j.2.val.2 ∉ Ioo (0:ℝ) 1 at hInterior
          by_cases hZero : j.2.val.2 = 0
          · exact hBoundary false (by simpa using hZero)
          · have hOne : j.2.val.2 = 1 :=
              le_antisymm hqS.2 (le_of_not_gt fun hlt ↦
                hInterior ⟨lt_of_le_of_ne hqS.1 (Ne.symm hZero),hlt⟩)
            exact hBoundary true (by simpa using hOne)
    · refine ⟨id,strictMono_id,?_⟩
      intro h
      exact (hRoot h).elim
  obtain ⟨sel,hSel,hAll⟩ := simultaneous_strict_refinement
    (s := (Finset.univ : Finset (Fin P.size))) (P := fun inner ψ ↦ Good inner (initial ∘ ψ))
    (fun inner _ ψ hψ ↦ hStep inner (initial ∘ ψ) (hInitial.comp hψ))
    (fun inner _ ψ ν hν h ↦ hPreserve inner (initial ∘ ψ) ν hν h)
  exact ⟨sel,hSel,P.packing.strict.comp (hInitial.comp hSel),
    fun inner ↦ hAll inner (Finset.mem_univ inner)⟩

/-- The identity initial clock gives the common original root selection. -/
theorem exists_common_original_root_junction_clock
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P.packing roots)
    (hNearest : NativeForestNearestRows forest) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.packing.subsequence ∘ sel) ∧
      ∀ inner : Fin P.size,forest.parent inner = none →
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ rad n*|P.packing.scale inner (sel (τ n))|) atTop (𝓝 0) →
        Tendsto (fun n ↦ probe n-
          (A.ordered.centre (P.payload.root inner).1
            (P.τ (P.retains.select (sel (τ n)))):ℂ))
          atTop (𝓝 (LInv (P.payload.root inner).2.val)) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,
          match (P.actual.shapes.shape inner).edge with
          | none => rad n*|P.packing.scale inner (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (P.packing.center inner (sel (τ n))).re
                (P.packing.center inner (sel (τ n))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (P.packing.center inner (sel (τ n))).re
                |P.packing.scale inner (sel (τ n))| (rad n)
              else nativeLowerDiscExterior (P.packing.center inner (sel (τ n))).re
                |P.packing.scale inner (sel (τ n))| (rad n)) →
        (∀ j,forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) (P.packing.center inner (sel (τ n))) ≤
            dist (probe n) (P.packing.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap
          (u (P.packing.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 ((A.roots (P.payload.root inner)).filledValue)) := by
  exact P.exists_common_original_root_junction_clock_after hB forest hNearest id strictMono_id

end CylindricalBubbleAllSitePacking
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_original_root_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_original_root_junction_clock

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_original_root_junction_clock_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_original_root_junction_clock_after
