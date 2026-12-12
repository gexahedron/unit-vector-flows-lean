module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPackingRefinement
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneParentJunction
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalDiscParentSignedJunction
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedParentJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEdgeDispatch
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement
import all JainFirst.StripCompactnessRescaling

/-! Every actual compact parent junction on one original clock.
The four physical attachment cases invoke their actual compact packet
producers inside finite strict refinement. Original W, seed data, maps,
root labels, domains, maximality and parent rows stay fixed. No per-edge
junction estimate is supplied as a premise. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {E : Type} [Fintype E]
local notation "Ω" => sphereProductForm (Dart E)
local notation "L" => Complex.equivRealProdCLM

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
  (A : CompactActualForestPacking W)

/-- One strict original selection controls every actual forest edge
after every further strict refinement. The slowly growing full-cut
exterior and the actual parent-coordinate limit are geometric inputs;
all four analytic packet constructions are discharged internally. -/
theorem CompactActualForestPacking.exists_common_all_edge_junction_clock
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n, (u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest A.packing roots)
    (hNearest : NativeForestNearestRows forest) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (A.packing.subsequence ∘ sel) ∧
      ∀ (child parent : Fin A.size) (q : ℂ),
        forest.parent child = some (parent,q) →
      ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦
          (rad n*|A.packing.scale child (sel (τ n))|)/
            |A.packing.scale parent (sel (τ n))|) atTop (𝓝 0) →
        Tendsto (fun n ↦
          (probe n-A.packing.center parent (sel (τ n)))/
            (A.packing.scale parent (sel (τ n)):ℂ)) atTop (𝓝 q) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,
          match (A.actual.shapes.shape child).edge with
          | none => rad n*|A.packing.scale child (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (A.packing.center child (sel (τ n))).re
                (A.packing.center child (sel (τ n))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (A.packing.center child (sel (τ n))).re
                |A.packing.scale child (sel (τ n))| (rad n)
              else nativeLowerDiscExterior (A.packing.center child (sel (τ n))).re
                |A.packing.scale child (sel (τ n))| (rad n)) →
        (∀ j,forest.parent j = some (parent,q) → ∀ᶠ n in atTop,
          dist (probe n) (A.packing.center child (sel (τ n))) ≤
            dist (probe n) (A.packing.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap
          (u (A.packing.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (A.packing.map parent q)) := by
  classical
  let Good (child : Fin A.size) (sel : ℕ → ℕ) : Prop :=
    ∀ (parent : Fin A.size) (q : ℂ),
      forest.parent child = some (parent,q) →
      ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦
          (rad n*|A.packing.scale child (sel (τ n))|)/
            |A.packing.scale parent (sel (τ n))|) atTop (𝓝 0) →
        Tendsto (fun n ↦
          (probe n-A.packing.center parent (sel (τ n)))/
            (A.packing.scale parent (sel (τ n)):ℂ)) atTop (𝓝 q) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,
          match (A.actual.shapes.shape child).edge with
          | none => rad n*|A.packing.scale child (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (A.packing.center child (sel (τ n))).re
                (A.packing.center child (sel (τ n))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (A.packing.center child (sel (τ n))).re
                |A.packing.scale child (sel (τ n))| (rad n)
              else nativeLowerDiscExterior (A.packing.center child (sel (τ n))).re
                |A.packing.scale child (sel (τ n))| (rad n)) →
        (∀ j,forest.parent j = some (parent,q) → ∀ᶠ n in atTop,
          dist (probe n) (A.packing.center child (sel (τ n))) ≤
            dist (probe n) (A.packing.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap
          (u (A.packing.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (A.packing.map parent q))
  change ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (A.packing.subsequence ∘ sel) ∧
    ∀ child,Good child sel
  have hPreserve (child : Fin A.size) (ψ ν : ℕ → ℕ)
      (hν : StrictMono ν) (h : Good child ψ) : Good child (ψ ∘ ν) := by
    intro parent q hParent τ hτ probe rad hRad hSlow hAt hStrip hOutside hClosest
    exact h parent q hParent (ν ∘ τ) (hν.comp hτ) probe rad
      hRad hSlow hAt hStrip hOutside hClosest
  have hStep (child : Fin A.size) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ν : ℕ → ℕ,StrictMono ν ∧ Good child (ψ ∘ ν) := by
    by_cases hRelevant : ∃ (parent : Fin A.size) (q : ℂ),
        forest.parent child = some (parent,q)
    · obtain ⟨parent,q,hParent⟩ := hRelevant
      have hNear := hNearest.nearest child parent q hParent
      have hSite := forest.parent_site hParent
      let Aψ := A.refineOriginal ψ hψ
      obtain ⟨Fψ,_hRoot,_hBubble,hParents,hRows⟩ :=
        hNearest.exists_original_refinement ψ hψ
      have hParentψ : Fψ.parent child = some (parent,q) := by
        rw [hParents]
        exact hParent
      rcases native_physical_attachment_cases
          (A.actual.shapes.shape child) (A.actual.shapes.shape parent)
          (A.packing.scale_nonzero parent) (A.actual.shapes.anchors.anchor parent).2
          hNear.1 hSite.2.1 hSite.2.2.2.1 with
        ⟨hChild,hOuter⟩ | ⟨top,hChild,hOuter,_hZero⟩ |
          ⟨top,hChild,hOuter,hPositive⟩ | ⟨top,hChild,hOuter,hZero⟩
      · obtain ⟨ν,hν,_hOrigin,hLimit⟩ :=
          CompactActualForestPacking.exists_plane_parent_junction_clock
            F b W Aψ hB Fψ hRows child parent hParentψ hChild hOuter
        refine ⟨ν,hν,?_⟩
        intro parent' q' hParent' τ hτ probe rad hRad _hSlow hAt _hStrip hOutside hClosest
        have hPair : (parent,q) = (parent',q') := Option.some.inj (hParent.symm.trans hParent')
        rcases Prod.mk.inj hPair with ⟨rfl,rfl⟩
        have hh := hLimit τ hτ probe rad hRad hAt
          (by simpa only [hChild,Aψ,CompactActualForestPacking.refineOriginal,
            PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
          (fun j hj ↦ hClosest j (by rw [← hParents]; exact hj))
        change Tendsto
          (fun n ↦ stripMap
            (u (A.packing.subsequence ((ψ ∘ ν) (τ n)))).map (L (probe n)))
          atTop (𝓝 (A.packing.map parent q)) at hh
        exact hh
      · have hLocal := Aψ.local_datum F b rfl
          (Aψ.payload.root child).1 (Aψ.payload.root child).2.val
        obtain ⟨ν,hν,_hOrigin,hLimit⟩ :=
          compact_original_disc_parent_signed_junction_of_actual_maximality
            Aψ.gap Aψ.payload Aψ.retains Aψ.maximal Aψ.actual hL hU
            (show (0:ℝ) ≤ 1 by norm_num)
            (F.family.exact_negative b) (F.family.exact_positive b)
            child parent top top hChild hOuter hLocal
            (Eventually.of_forall fun n ↦ hB (A.packing.subsequence (ψ n)))
            Fψ hRows q hParentψ
        refine ⟨ν,hν,?_⟩
        intro parent' q' hParent' τ hτ probe rad hRad hSlow hAt hStrip hOutside hClosest
        have hPair : (parent,q) = (parent',q') := Option.some.inj (hParent.symm.trans hParent')
        rcases Prod.mk.inj hPair with ⟨rfl,rfl⟩
        have hh := hLimit τ hτ probe rad hRad hSlow hAt hStrip
          (by simpa only [hChild,Aψ,CompactActualForestPacking.refineOriginal,
            PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
          (fun j hj ↦ hClosest j (by rw [← hParents]; exact hj))
        change Tendsto
          (fun n ↦ stripMap
            (u (A.packing.subsequence ((ψ ∘ ν) (τ n)))).map (L (probe n)))
          atTop (𝓝 (A.packing.map parent q)) at hh
        exact hh
      · obtain ⟨ν,hν,_hOrigin,hLimit⟩ :=
          CompactActualForestPacking.exists_interior_disc_parent_junction_clock
            F b W Aψ hB Fψ hRows child parent hParentψ hChild hOuter hPositive
        refine ⟨ν,hν,?_⟩
        intro parent' q' hParent' τ hτ probe rad hRad _hSlow hAt _hStrip hOutside hClosest
        have hPair : (parent,q) = (parent',q') := Option.some.inj (hParent.symm.trans hParent')
        rcases Prod.mk.inj hPair with ⟨rfl,rfl⟩
        have hh := hLimit τ hτ probe rad hRad hAt
          (by simpa only [hChild,Aψ,CompactActualForestPacking.refineOriginal,
            PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
          (fun j hj ↦ hClosest j (by rw [← hParents]; exact hj))
        change Tendsto
          (fun n ↦ stripMap
            (u (A.packing.subsequence ((ψ ∘ ν) (τ n)))).map (L (probe n)))
          atTop (𝓝 (A.packing.map parent q)) at hh
        exact hh
      · obtain ⟨ν,hν,_hOrigin,hLimit⟩ :=
          CompactActualForestPacking.exists_mixed_parent_junction_clock
            F b W Aψ hL hU hB Fψ hRows child parent hParentψ hChild hOuter hZero
        refine ⟨ν,hν,?_⟩
        intro parent' q' hParent' τ hτ probe rad hRad _hSlow hAt hStrip hOutside hClosest
        have hPair : (parent,q) = (parent',q') := Option.some.inj (hParent.symm.trans hParent')
        rcases Prod.mk.inj hPair with ⟨rfl,rfl⟩
        have hh := hLimit τ hτ probe rad hRad hAt hStrip
          (by simpa only [hChild,Aψ,CompactActualForestPacking.refineOriginal,
            PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
          (fun j hj ↦ hClosest j (by rw [← hParents]; exact hj))
        change Tendsto
          (fun n ↦ stripMap
            (u (A.packing.subsequence ((ψ ∘ ν) (τ n)))).map (L (probe n)))
          atTop (𝓝 (A.packing.map parent q)) at hh
        exact hh
    · refine ⟨id,strictMono_id,?_⟩
      intro parent q hParent
      exact (hRelevant ⟨parent,q,hParent⟩).elim
  obtain ⟨sel,hSel,hAll⟩ := simultaneous_strict_refinement
    (s := (Finset.univ : Finset (Fin A.size))) (P := Good)
    (fun child _ ψ hψ ↦ hStep child ψ hψ)
    (fun child _ ψ ν hν h ↦ hPreserve child ψ ν hν h)
  exact ⟨sel,hSel,A.packing.strict.comp hSel,fun child ↦ hAll child (Finset.mem_univ child)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_common_all_edge_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_common_all_edge_junction_clock
