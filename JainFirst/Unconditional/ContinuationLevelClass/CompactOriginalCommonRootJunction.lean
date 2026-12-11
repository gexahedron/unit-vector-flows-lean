module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPackingRefinement
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalInteriorRootJunction
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalBoundaryRootJunction
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedRootJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement
import all JainFirst.StripCompactnessRescaling

/-! A common original compact root-junction clock.
The same actual packing and forest supply all three shape branches.
Finite strict refinement preserves any given initial clock and every
already proved original probe estimate. No per-root image premise or
replacement level, payload or maximality witness is introduced. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
  (A : CompactActualForestPacking W)

/-- One further strict clock controls every original root and every
later nearest probe outside its actual full slow-growing cut. The
prescribed initial clock can already carry all parent junctions. -/
theorem CompactActualForestPacking.exists_common_root_junction_clock_after
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest A.packing roots)
    (hNearest : NativeForestNearestRows forest)
    (initial : ℕ → ℕ) (hInitial : StrictMono initial) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (A.packing.subsequence ∘ (initial ∘ sel)) ∧
      ∀ inner : Fin A.size,forest.parent inner = none →
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ rad n*|A.packing.scale inner (initial (sel (τ n)))|) atTop (𝓝 0) →
        Tendsto (fun n ↦ probe n-
          (W.ordered.centre (A.payload.root inner).1
            (A.τ (A.retains.select (initial (sel (τ n))))):ℂ))
          atTop (𝓝 (LInv (A.payload.root inner).2.val)) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,
          match (A.actual.shapes.shape inner).edge with
          | none => rad n*|A.packing.scale inner (initial (sel (τ n)))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (A.packing.center inner (initial (sel (τ n)))).re
                (A.packing.center inner (initial (sel (τ n)))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (A.packing.center inner (initial (sel (τ n)))).re
                |A.packing.scale inner (initial (sel (τ n)))| (rad n)
              else nativeLowerDiscExterior (A.packing.center inner (initial (sel (τ n)))).re
                |A.packing.scale inner (initial (sel (τ n)))| (rad n)) →
        (∀ j,forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) (A.packing.center inner (initial (sel (τ n)))) ≤
            dist (probe n) (A.packing.center j (initial (sel (τ n))))) →
        Tendsto (fun n ↦ stripMap
          (u (A.packing.subsequence (initial (sel (τ n))))).map (L (probe n)))
          atTop (𝓝 (W.filled (A.payload.root inner).1 (A.payload.root inner).2.val)) := by
  classical
  let Good (inner : Fin A.size) (sel : ℕ → ℕ) : Prop :=
    forest.parent inner = none →
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ rad n*|A.packing.scale inner (sel (τ n))|) atTop (𝓝 0) →
        Tendsto (fun n ↦ probe n-
          (W.ordered.centre (A.payload.root inner).1
            (A.τ (A.retains.select (sel (τ n)))):ℂ))
          atTop (𝓝 (LInv (A.payload.root inner).2.val)) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,
          match (A.actual.shapes.shape inner).edge with
          | none => rad n*|A.packing.scale inner (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (A.packing.center inner (sel (τ n))).re
                (A.packing.center inner (sel (τ n))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (A.packing.center inner (sel (τ n))).re
                |A.packing.scale inner (sel (τ n))| (rad n)
              else nativeLowerDiscExterior (A.packing.center inner (sel (τ n))).re
                |A.packing.scale inner (sel (τ n))| (rad n)) →
        (∀ j,forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) (A.packing.center inner (sel (τ n))) ≤
            dist (probe n) (A.packing.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap
          (u (A.packing.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (W.filled (A.payload.root inner).1 (A.payload.root inner).2.val))
  change ∃ sel : ℕ → ℕ,StrictMono sel ∧
    StrictMono (A.packing.subsequence ∘ (initial ∘ sel)) ∧
      ∀ inner,Good inner (initial ∘ sel)
  have hFill (i : Fin (W.length+1)) :
      NativePunctureRemovalOutcome (W.datum i) (fun _ ↦ L₀) (fun _ ↦ L₁) univ
        (W.punctures i) (W.limit i) (W.filled i) := by
    by_cases hi : i = W.ordered.zeroIndex
    · subst i
      simpa only [CompactForestLevelReadback.datum,CompactForestLevelReadback.punctures,
        CompactForestLevelReadback.limit,CompactForestLevelReadback.filled,↓reduceDIte] using
        W.centralRemoval
    · simpa only [CompactForestLevelReadback.datum,CompactForestLevelReadback.punctures,
        CompactForestLevelReadback.limit,CompactForestLevelReadback.filled,hi,dite_false] using
        (W.endPackets ⟨i,hi⟩).2.1
  have hPreserve (inner : Fin A.size) (ψ ν : ℕ → ℕ)
      (hν : StrictMono ν) (h : Good inner ψ) : Good inner (ψ ∘ ν) := by
    intro hRoot τ hτ probe rad hRad hSlow hAt hStrip hOutside hClosest
    exact h hRoot (ν ∘ τ) (hν.comp hτ) probe rad
      hRad hSlow hAt hStrip hOutside hClosest
  have hStep (inner : Fin A.size) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ν : ℕ → ℕ,StrictMono ν ∧ Good inner (ψ ∘ ν) := by
    by_cases hRoot : forest.parent inner = none
    · let j := A.payload.root inner
      let Aψ := A.refineOriginal ψ hψ
      obtain ⟨Fψ,_hRoot,_hBubble,hParents,hRows⟩ :=
        hNearest.exists_original_refinement ψ hψ
      have hRootψ : Fψ.parent inner = none := by
        rw [hParents]
        exact hRoot
      cases hShape : (A.actual.shapes.shape inner).edge with
      | some top =>
        have hLocal := Aψ.local_datum F b rfl j.1 j.2.val
        have hWin := Aψ.native_windows j.1
        obtain ⟨ν,hν,_hOriginal,hLimit⟩ :=
          compact_original_signed_root_junction_of_actual_maximality
            Aψ.gap Aψ.payload Aψ.retains Aψ.maximal Aψ.actual hL hU
            (show (0:ℝ) ≤ 1 by norm_num)
            (F.family.exact_negative b) (F.family.exact_positive b)
            inner top hShape hLocal hWin j.2.property (hFill j.1)
            (Eventually.of_forall fun n ↦ hB (A.packing.subsequence (ψ n)))
            Fψ hRows hRootψ
        refine ⟨ν,hν,?_⟩
        intro _hRoot τ hτ probe rad hRad hSlow hAt hStrip hOutside hClosest
        have hh := hLimit τ hτ probe rad hRad hSlow hAt hStrip
          (by simpa only [hShape,Aψ,CompactActualForestPacking.refineOriginal,
            PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
          (fun k hk ↦ hClosest k (by rw [← hParents]; exact hk))
        change Tendsto
          (fun n ↦ stripMap
            (u (A.packing.subsequence ((ψ ∘ ν) (τ n)))).map (L (probe n)))
          atTop (𝓝 (W.filled j.1 j.2.val)) at hh
        exact hh
      | none =>
        by_cases hInterior : j.2.val ∈ Floer.openStrip
        · obtain ⟨ν,hν,_hOriginal,hLimit⟩ :=
            CompactActualForestPacking.exists_interior_root_junction_clock
              F b W Aψ hB Fψ hRows inner hRootψ hInterior
          refine ⟨ν,hν,?_⟩
          intro _hRoot τ hτ probe rad hRad _hSlow hAt hStrip hOutside hClosest
          have hh := hLimit τ hτ probe rad hRad hAt hStrip
            (by simpa only [hShape,Aψ,CompactActualForestPacking.refineOriginal,
              PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
            (fun k hk ↦ hClosest k (by rw [← hParents]; exact hk))
          change Tendsto
            (fun n ↦ stripMap
              (u (A.packing.subsequence ((ψ ∘ ν) (τ n)))).map (L (probe n)))
            atTop (𝓝 (W.filled j.1 j.2.val)) at hh
          exact hh
        · have hBoundary (top : Bool) (hq : j.2.val.2 = if top then 1 else 0) :
              ∃ ν : ℕ → ℕ,StrictMono ν ∧ Good inner (ψ ∘ ν) := by
            obtain ⟨ν,hν,_hOriginal,hLimit⟩ :=
              CompactActualForestPacking.exists_boundary_sphere_root_junction_clock
                F b W Aψ hL hU hB Fψ hRows inner hRootψ hShape top hq
            refine ⟨ν,hν,?_⟩
            intro _hRoot τ hτ probe rad hRad _hSlow hAt hStrip hOutside hClosest
            have hh := hLimit τ hτ probe rad hRad hAt hStrip
              (by simpa only [hShape,Aψ,CompactActualForestPacking.refineOriginal,
                PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
              (fun k hk ↦ hClosest k (by rw [← hParents]; exact hk))
            change Tendsto
              (fun n ↦ stripMap
                (u (A.packing.subsequence ((ψ ∘ ν) (τ n)))).map (L (probe n)))
              atTop (𝓝 (W.filled j.1 j.2.val)) at hh
            exact hh
          have hqS : j.2.val ∈ Floer.closedStrip :=
            (W.native_windows j.1).punctures_in_strip j.2.property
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
    (s := (Finset.univ : Finset (Fin A.size)))
    (P := fun inner ψ ↦ Good inner (initial ∘ ψ))
    (fun inner _ ψ hψ ↦ hStep inner (initial ∘ ψ) (hInitial.comp hψ))
    (fun inner _ ψ ν hν h ↦ hPreserve inner (initial ∘ ψ) ν hν h)
  exact ⟨sel,hSel,A.packing.strict.comp (hInitial.comp hSel),
    fun inner ↦ hAll inner (Finset.mem_univ inner)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_common_root_junction_clock_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_common_root_junction_clock_after
