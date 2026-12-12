module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCommonParentJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection

/-! Compact original limits outside all direct-child cuts.
The nearest child is selected internally on a bad subsequence from the
entire finite set at the literal parent attachment. The common junction
clock precedes this selection. Contradiction restores the limit on the
caller's original clock, with independent full cut radii for every child. -/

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

/-- On one common original clock, every probe approaching a represented
parent attachment outside all its direct children's full slowly growing
cuts converges to the literal filled parent value. Each child may use
its own radius schedule. No selected nearest child, local mass estimate,
or target-image control is supplied by the caller. -/
theorem CompactActualForestPacking.exists_common_all_child_exterior_junction_clock
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n, (u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest A.packing roots)
    (hNearest : NativeForestNearestRows forest) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (A.packing.subsequence ∘ sel) ∧
      ∀ (parent : Fin A.size) (q : ℂ),
        (∃ child,forest.parent child = some (parent,q)) →
      ∀ (τ : ℕ → ℕ),StrictMono τ →
      ∀ (probe : ℕ → ℂ) (rad : Fin A.size → ℕ → ℝ),
        (∀ child,forest.parent child = some (parent,q) →
          Tendsto (rad child) atTop atTop) →
        (∀ child,forest.parent child = some (parent,q) →
          Tendsto (fun n ↦
            (rad child n*|A.packing.scale child (sel (τ n))|)/
              |A.packing.scale parent (sel (τ n))|) atTop (𝓝 0)) →
        Tendsto (fun n ↦
          (probe n-A.packing.center parent (sel (τ n)))/
            (A.packing.scale parent (sel (τ n)):ℂ)) atTop (𝓝 q) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ child,forest.parent child = some (parent,q) → ∀ᶠ n in atTop,
          match (A.actual.shapes.shape child).edge with
          | none => rad child n*|A.packing.scale child (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (A.packing.center child (sel (τ n))).re
                (A.packing.center child (sel (τ n))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (A.packing.center child (sel (τ n))).re
                |A.packing.scale child (sel (τ n))| (rad child n)
              else nativeLowerDiscExterior (A.packing.center child (sel (τ n))).re
                |A.packing.scale child (sel (τ n))| (rad child n)) →
        Tendsto (fun n ↦ stripMap
          (u (A.packing.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (A.packing.map parent q)) := by
  classical
  obtain ⟨sel,hSel,hOriginal,hCommon⟩ :=
    CompactActualForestPacking.exists_common_all_edge_junction_clock
      F b W A hL hU hB forest hNearest
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro parent q hRepresented τ hτ probe rad hRad hSlow hAt hStrip hOutside
  by_contra hNot
  obtain ⟨U,hU,hBad⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hNot
  obtain ⟨ψ,hψ,hAvoid⟩ := extraction_of_frequently_atTop hBad
  let children : Set (Fin A.size) := {child | forest.parent child = some (parent,q)}
  have hChildren : children.Nonempty := hRepresented
  obtain ⟨child,hChild,ν,hν,hClosest⟩ := exists_strict_nearest_finite_probe
    children children.toFinite hChildren
    (fun j n ↦ A.packing.center j (sel (τ (ψ n)))) (probe ∘ ψ)
  let κ := ψ ∘ ν
  have hκ : StrictMono κ := hψ.comp hν
  have hLimit := hCommon child parent q hChild (τ ∘ κ) (hτ.comp hκ)
    (probe ∘ κ) (rad child ∘ κ)
    ((hRad child hChild).comp hκ.tendsto_atTop)
    ((hSlow child hChild).comp hκ.tendsto_atTop)
    (hAt.comp hκ.tendsto_atTop)
    (hκ.tendsto_atTop.eventually hStrip)
    (hκ.tendsto_atTop.eventually (hOutside child hChild))
    (fun j hj ↦ Eventually.of_forall fun n ↦ hClosest j hj n)
  obtain ⟨n,hn⟩ := (hLimit.eventually_mem hU).exists
  exact hAvoid (ν n) hn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_common_all_child_exterior_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_common_all_child_exterior_junction_clock
